#!/usr/bin/env bash
# Launch a swarm of headless Claude Code agents against the local card graph.
#
#   scripts/swarm.sh N [hours] [--token-cap TOKENS] [--roles SPEC] [--foreground]
#   scripts/swarm.sh stop               # stop the running swarm (agents and their sessions)
#
# Defaults: hours = 168 (7 days), --token-cap 200M. The swarm detaches itself
# (setsid + nohup) and keeps running after the Claude Code session or terminal
# that started it closes; output goes to .cg/swarm.out and the run is described
# in .cg/run.json. --foreground (or CG_FOREGROUND=1) keeps it attached, for tests.
#
# Each agent runs fresh `claude -p` sessions in a loop: shared state lives in the
# card graph, not in the session, which is what kept the FLT run coherent. Agents
# stop by themselves when the frontier is empty, at the deadline, or once the
# run has used TOKENS tokens (checked before each session, so the run can
# overshoot by at most one session per agent). Token usage per agent and per
# problem is recorded in the graph (`./cg tokens`) and shown on the dashboard.
#
# Usage limits: a `-p` run that hits the plan limit prints "You've hit your ...
# limit · resets <time>" and exits without waiting. After every session the loop
# records its tokens, releases the agent's claims (a cut-off session never
# strands a card), and asks `cardgraph.limits` how long to sleep: until the
# printed reset time, or exponential back-off if no time is found or the session
# crashed fast. With the 7-day default the swarm resumes after 5-hour and weekly
# resets. Transient 429/529s are retried inside Claude Code (CLAUDE_CODE_RETRY_WATCHDOG=1).
#
# Roles (--roles or CG_ROLES, e.g. "prover:5,skeptic,reviewer,planner@claude-fable-5-2"): see
# cardgraph/roles.py and the "Role:" sections of agents/SOLVER.md. Default: mostly provers, plus a
# reviewer from 4 agents, a skeptic from 6 and a planner from 8.
#
# Logs: .cg/logs/<agent>.log   Scratch: .cg/agents/<agent>/
# Env knobs: CG_MODEL (--model), CG_SESSION_BUDGET_USD (--max-budget-usd),
#   CG_TOKEN_CAP, CG_DEADLINE_SECONDS (overrides hours), CG_ROOT (project dir),
#   CG_CLAUDE (claude binary), CG_LIMIT_MARGIN_S (extra wait after a reset, default 120).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROJECT="${CG_ROOT:-$ROOT}"
export CG_ROOT="$PROJECT"
cd "$PROJECT"
CG="$ROOT/cg"
CLAUDE="${CG_CLAUDE:-claude}"
PIDS="$PROJECT/.cg/swarm.pids"
RUNINFO="$PROJECT/.cg/run.json"

swarm_alive() {
  [[ -f "$PIDS" ]] || return 1
  while read -r pid; do [[ -n "$pid" && -d "/proc/$pid" ]] && return 0; done < "$PIDS"
  return 1
}

runinfo_set() {  # runinfo_set key json-value
  python3 - "$RUNINFO" "$1" "$2" <<'EOF'
import json, sys, os
path, key, val = sys.argv[1], sys.argv[2], json.loads(sys.argv[3])
d = json.load(open(path)) if os.path.exists(path) else {}
d[key] = val
json.dump(d, open(path, "w"), indent=2)
EOF
}

if [[ "${1:-}" == "stop" ]]; then
  [[ -f "$PIDS" ]] || { echo "no swarm running"; exit 0; }
  while read -r pid; do
    pkill -TERM -P "$pid" 2>/dev/null || true # its running claude session / sleep (before the parent dies)
    kill "$pid" 2>/dev/null || true           # the agent loop, so no new session starts
  done < "$PIDS"
  rm -f "$PIDS"
  [[ -f "$RUNINFO" ]] && runinfo_set ended "$(date +%s)" && runinfo_set end_reason '"stopped"'
  echo "stopped"; exit 0
fi

# ---------------------------------------------------------------- arguments
N=""; HOURS=168; TOKEN_CAP="${CG_TOKEN_CAP:-200M}"; FOREGROUND="${CG_FOREGROUND:-0}"; ROLE_SPEC="${CG_ROLES:-}"
ARGS=("$@")
while (( $# )); do
  case "$1" in
    --token-cap) TOKEN_CAP="${2:?--token-cap needs a value like 200M}"; shift 2 ;;
    --token-cap=*) TOKEN_CAP="${1#*=}"; shift ;;
    --foreground) FOREGROUND=1; shift ;;
    --roles) ROLE_SPEC="${2:?--roles needs a spec like prover:5,skeptic,reviewer,planner}"; shift 2 ;;
    --roles=*) ROLE_SPEC="${1#*=}"; shift ;;
    -h|--help) sed -n '2,30p' "$0"; exit 0 ;;
    *) if [[ -z "$N" ]]; then N="$1"; else HOURS="$1"; fi; shift ;;
  esac
done
[[ "$N" =~ ^[0-9]+$ && "$N" -ge 1 ]] || { echo "usage: scripts/swarm.sh N [hours] [--token-cap TOKENS] [--foreground] | stop"; exit 2; }
TOKEN_CAP_N=$(PYTHONPATH="$ROOT" python3 -c "from cardgraph.usage import parse_tokens; print(parse_tokens('$TOKEN_CAP'))") \
  || { echo "bad --token-cap '$TOKEN_CAP' (use e.g. 200M, 1.5B, 0 for no cap)"; exit 2; }
mapfile -t ROLES < <(PYTHONPATH="$ROOT" python3 -m cardgraph.roles "$N" "$ROLE_SPEC")
(( ${#ROLES[@]} == N )) || { echo "bad --roles '$ROLE_SPEC' (see python3 -m cardgraph.roles)"; exit 2; }
[[ -f cg.json ]] || { echo "run ./cg init first"; exit 1; }
"$CG" status >/dev/null
mkdir -p .cg/logs .cg/agents

if swarm_alive; then
  echo "a swarm is already running (pids in $PIDS); stop it first with: scripts/swarm.sh stop"; exit 1
fi

# --------------------------------------------- detach from the starting session
if [[ "$FOREGROUND" != 1 && -z "${CG_DETACHED:-}" ]]; then
  CG_DETACHED=1 setsid nohup "$0" "${ARGS[@]}" > "$PROJECT/.cg/swarm.out" 2>&1 < /dev/null &
  for _ in $(seq 50); do [[ -s "$PIDS" ]] && break; sleep 0.2; done
  echo "swarm started in the background (survives this session): $N agents, up to ${HOURS}h, token cap $TOKEN_CAP"
  echo "  run info: .cg/run.json   output: .cg/swarm.out   logs: .cg/logs/   stop: scripts/swarm.sh stop"
  exit 0
fi

DEADLINE=$(( $(date +%s) + ${CG_DEADLINE_SECONDS:-$(( HOURS * 3600 ))} ))
RUN_ID="$(date +%Y%m%d-%H%M%S)"
python3 - "$RUNINFO" <<EOF
import json, sys, time
json.dump({"run": "$RUN_ID", "started": time.time(), "deadline": $DEADLINE, "agents": $N,
           "token_cap": $TOKEN_CAP_N, "pid": $$, "ended": None, "end_reason": None,
           "roles": "${ROLES[*]}".split()},
          open(sys.argv[1], "w"), indent=2)
EOF

MODEL_ARGS=()
[[ -n "${CG_MODEL:-}" ]] && MODEL_ARGS+=(--model "$CG_MODEL")
[[ -n "${CG_SESSION_BUDGET_USD:-}" ]] && MODEL_ARGS+=(--max-budget-usd "$CG_SESSION_BUDGET_USD")

stamp() { date -Is; }

sleep_until_deadline_or() {  # sleep min($1, time left)
  local left=$(( DEADLINE - $(date +%s) ))
  (( left > 0 )) || return 0
  sleep $(( $1 < left ? $1 : left ))
}

cap_reached() {
  (( TOKEN_CAP_N > 0 )) || return 1
  "$CG" tokens --run "$RUN_ID" --check "$TOKEN_CAP_N" >/dev/null 2>&1 && return 1
  [[ $? -eq 3 ]]
}

run_agent() {
  local name="$1" scratch="$PROJECT/.cg/agents/$1" log="$PROJECT/.cg/logs/$1.log"
  local role_token="${2:-prover}" role role_model=""
  role="${role_token%%@*}"; [[ "$role_token" == *@* ]] && role_model="${role_token#*@}"
  local out="$scratch/.last_session.out" backoff=0 start end rc decision wait reason
  local esc esc_id esc_prompt esc_note
  local -a model_args
  mkdir -p "$scratch"
  while (( $(date +%s) < DEADLINE )); do
    if cap_reached; then
      echo "[$(stamp)] token cap reached ($TOKEN_CAP for run $RUN_ID); $name exiting" >> "$log"
      "$CG" --agent "$name" post "stopping: run $RUN_ID reached its token cap ($TOKEN_CAP)" >/dev/null 2>&1 || true
      break
    fi
    if "$CG" frontier --claimed --flagged --limit 1 2>/dev/null | grep -q "frontier is empty"; then
      echo "[$(stamp)] frontier empty; $name exiting" >> "$log"; break
    fi
    # A pending model escalation goes first (only granted while usage remains; see escalation.py).
    # Reviewers and skeptics don't take escalations: those are for the agents that build proofs.
    esc=""
    if [[ "$role" == prover || "$role" == planner ]]; then
      esc=$("$CG" --agent "$name" escalation-take --run "$RUN_ID" --cap "$TOKEN_CAP_N" 2>>"$log" || true)
    fi
    esc_id=""; esc_prompt=""; model_args=(${MODEL_ARGS[@]+"${MODEL_ARGS[@]}"})
    [[ -n "$role_model" ]] && model_args=(--model "$role_model")
    if [[ -n "$esc" ]]; then
      esc_id=$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["id"])' "$esc")
      esc_prompt=$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["prompt"])' "$esc")
      model_args=(--model "$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["model"])' "$esc")")
      [[ -n "${CG_SESSION_BUDGET_USD:-}" ]] && model_args+=(--max-budget-usd "$CG_SESSION_BUDGET_USD")
    elif [[ "$role" == reviewer ]]; then
      # Reviewers work on cards nobody has checked yet, claimed or not; wait if there are none.
      if "$CG" frontier --claimed --unreviewed --limit 1 2>/dev/null | grep -q "frontier is empty"; then
        sleep_until_deadline_or 60; continue
      fi
    elif [[ "$role" == skeptic ]]; then
      :   # skeptics may attack any open card, claimed or not
    elif "$CG" frontier --limit 1 2>/dev/null | grep -q "frontier is empty"; then
      # Every open card is claimed by someone else: wait instead of starting idle sessions.
      sleep_until_deadline_or 60; continue
    fi
    echo "[$(stamp)] session start${esc_id:+ (escalation #$esc_id: ${model_args[1]})}" >> "$log"
    # Agents may only run ./cg, so they cannot echo env vars: state identity in the prompt too.
    local role_line=""
    [[ -z "$esc_id" ]] && role_line="Your role in this swarm is $role: follow the section \"Role: $role\" in SOLVER.md. "
    local prompt="${esc_prompt}You are agent \"$name\"; your scratch directory is $scratch. Read $ROOT/agents/SOLVER.md and follow its loop. ${role_line} First check your scratch directory for drafts left by your previous sessions (a session can be cut off by a usage limit) and resume any that still matter. Work until the frontier is empty or your budget is nearly spent, then release your claims and post a summary."
    start=$(date +%s.%N)
    if CG_AGENT="$name" CG_SCRATCH="$scratch" CLAUDE_CODE_RETRY_WATCHDOG=1 "$CLAUDE" -p "$prompt" \
         ${model_args[@]+"${model_args[@]}"} \
         --output-format json \
         --permission-mode acceptEdits \
         --allowedTools "Bash(./cg:*)" "Read" "Write" "Edit" "Grep" "Glob" "WebSearch" "WebFetch" \
         > "$out" 2>&1; then rc=0; else rc=$?; fi
    end=$(date +%s.%N)
    # Record tokens (attributed to the problems this session touched) before releasing claims.
    "$CG" --agent "$name" record-session --run "$RUN_ID" --start "$start" --end "$end" --exit "$rc" \
      --output "$out" >> "$log" 2>&1 || echo "[$(stamp)] could not record session usage" >> "$log"
    echo "[$(stamp)] session end (exit $rc, $(printf '%.0f' "$(echo "$end - $start" | bc)")s)" >> "$log"
    esc_note=""
    if [[ -n "$esc_id" ]]; then
      esc_note=$("$CG" escalation-finish "$esc_id" --output "$out" 2>&1 || true)
      echo "[$(stamp)] $esc_note" >> "$log"
    fi
    "$CG" --agent "$name" release-all >> "$log" 2>&1 || true
    # The escalation model hit its own limit: the request is requeued and this agent
    # just carries on with the default model, without pausing.
    if [[ "$esc_note" == *"model-limit"* ]]; then sleep 5; continue; fi
    decision=$(PYTHONPATH="$ROOT" python3 -m cardgraph.limits "$out" "$rc" \
               "$(printf '%.0f' "$(echo "$end - $start" | bc)")" "$backoff" 2>>"$log" || echo "300 300 limits helper failed")
    wait=${decision%% *}; reason=${decision#* }; backoff=${reason%% *}; reason=${reason#* }
    if (( wait > 0 )); then
      echo "[$(stamp)] pausing ${wait}s: $reason" >> "$log"
      "$CG" --agent "$name" post "pausing ${wait}s: $reason" >/dev/null 2>&1 || true
      sleep_until_deadline_or "$wait"
    else
      [[ "$role" == skeptic ]] && sleep_until_deadline_or 120 || sleep 5   # skeptics pace themselves
    fi
  done
}

finish() {
  local why="finished"
  (( $(date +%s) >= DEADLINE )) && why="deadline"
  cap_reached && why="token cap"
  runinfo_set ended "$(date +%s)"; runinfo_set end_reason "\"$why\""
  rm -f "$PIDS"
}

: > "$PIDS"
for i in $(seq 1 "$N"); do
  run_agent "agent-$i" "${ROLES[$((i-1))]}" &
  echo $! >> "$PIDS"
  sleep 2
done
echo "started $N agents for run $RUN_ID (pids in $PIDS); deadline $(date -d "@$DEADLINE" -Is), token cap $TOKEN_CAP"
wait
finish
echo "run $RUN_ID ended"
