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
# Env knobs: CG_MODEL (--model), CG_SESSION_BUDGET_USD (--max-budget-usd, also for role@model),
# CG_DISCOVERY=1 (provers wait for a card below the root),
#   CG_TOKEN_CAP, CG_DEADLINE_SECONDS (overrides hours), CG_ROOT (project dir),
#   CG_CLAUDE (claude binary), CG_LIMIT_MARGIN_S (extra wait after a reset, default 120),
#   CG_SESSION_MAX_S (wall-clock limit per session, default 10800; never past the run deadline).
#   CG_PLAN_CAP (e.g. 0.9: keep the account's 5-hour plan usage under this share, across all runs;
#   see cardgraph/plangate.py), CG_LEAN_SLOTS (max concurrent Lean processes on the machine).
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
PLAYBOOK_DIR="${CG_PLAYBOOK_DIR:-$ROOT/agents}"   # an isolated project carries its own copy
# Blind runs: CG_NO_WEB=1 removes web tools for every role; CG_DENY_PATHS (colon-separated)
# denies reading/searching those paths (e.g. the main repo and ~/.claude).
SETTINGS_ARGS=()
if [[ -n "${CG_DENY_PATHS:-}" ]]; then
  SETTINGS_ARGS=(--settings "$(python3 - "$CG_DENY_PATHS" <<'PYEOF'
import json, sys
rules = []
for p in filter(None, sys.argv[1].split(":")):
    p = p.rstrip("/")
    for tool in ("Read", "Grep", "Glob", "Edit", "Write"):
        rules += [f"{tool}(/{p}/**)", f"{tool}(/{p})"]
print(json.dumps({"permissions": {"deny": rules}}))
PYEOF
)")
fi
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
  local esc esc_id esc_prompt esc_note brief brief_id brief_prompt steer_text
  local -a model_args tools extra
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
    # Plan-usage gate (CG_PLAN_CAP, e.g. 0.9): don't start a session while the account's 5-hour
    # window is at or over the cap; sleep until it resets. The reading is shared by all runs.
    if [[ -n "${CG_PLAN_CAP:-}" ]]; then
      decision=$(PYTHONPATH="$ROOT" python3 -m cardgraph.plangate wait --cap "$CG_PLAN_CAP" 2>>"$log" || echo "0 plangate failed")
      wait=${decision%% *}
      if (( wait > 0 )); then
        echo "[$(stamp)] pausing ${wait}s: ${decision#* }" >> "$log"
        sleep_until_deadline_or "$wait"; continue
      fi
    fi
    # A pending model escalation goes first (only granted while usage remains; see escalation.py).
    # Reviewers and skeptics don't take escalations: those are for the agents that build proofs.
    esc=""
    if [[ "$role" == prover || "$role" == planner ]]; then
      esc=$("$CG" --agent "$name" escalation-take --run "$RUN_ID" --cap "$TOKEN_CAP_N" 2>>"$log" || true)
    fi
    esc_id=""; esc_prompt=""; model_args=(${MODEL_ARGS[@]+"${MODEL_ARGS[@]}"})
    if [[ -n "$role_model" ]]; then
      model_args=(--model "$role_model")
      [[ -n "${CG_SESSION_BUDGET_USD:-}" ]] && model_args+=(--max-budget-usd "$CG_SESSION_BUDGET_USD")
    fi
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
    elif [[ "$role" == explorer ]]; then
      # explorers work under a brief (their own, else the best open one); none left: wait
      brief=$("$CG" --agent "$name" brief take --json 2>>"$log" || true)
      if [[ -z "$brief" || "$brief" == "no open briefs" ]]; then sleep_until_deadline_or 120; continue; fi
    elif [[ "$role" == referee ]]; then
      if "$CG" --agent "$name" note needs-referee 2>/dev/null | grep -q "nothing awaits"; then
        sleep_until_deadline_or 120; continue
      fi
    elif [[ "$role" == coordinator || "$role" == literature ]]; then
      :   # always has work: planning, re-planning, literature
    elif [[ "$role" == prover && "${CG_DISCOVERY:-0}" == 1 ]] && \
         ! "$CG" frontier --limit 200 2>/dev/null | grep -q "depth=[1-9]"; then
      # Discovery runs: the root is an open problem, so provers wait until the coordinator
      # publishes a card below it (a promoted step or a milestone) instead of idling on the root.
      sleep_until_deadline_or 120; continue
    elif "$CG" frontier --limit 1 2>/dev/null | grep -q "frontier is empty"; then
      # Every open card is claimed by someone else: wait instead of starting idle sessions.
      sleep_until_deadline_or 60; continue
    fi
    brief_id=""; brief_prompt=""
    if [[ "$role" == explorer && -n "$brief" ]]; then
      brief_id=$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["id"])' "$brief")
      brief_prompt="Your brief is #$brief_id (read it with ./cg brief show $brief_id). Tag every note you write with --brief $brief_id. "
    fi
    steer_text=$("$CG" steer list --plain 2>/dev/null || true)
    echo "[$(stamp)] session start${esc_id:+ (escalation #$esc_id: ${model_args[1]})}${brief_id:+ (brief #$brief_id)}" >> "$log"
    # Agents may only run ./cg, so they cannot echo env vars: state identity in the prompt too.
    local role_line="" playbook="$PLAYBOOK_DIR/SOLVER.md and follow its loop"
    if [[ " explorer referee coordinator literature " == *" $role "* ]]; then
      playbook="$PLAYBOOK_DIR/DISCOVERY.md (and $PLAYBOOK_DIR/SOLVER.md for the card-graph rules)"
      role_line="Your role in this swarm is $role: follow the section \"Role: $role\" in DISCOVERY.md. ${brief_prompt}"
    elif [[ -z "$esc_id" ]]; then
      role_line="Your role in this swarm is $role: follow the section \"Role: $role\" in SOLVER.md. "
    fi
    local steer_line=""
    [[ -n "$steer_text" ]] && steer_line="Operator steering (follow it): ${steer_text//$'\n'/ } "
    local prompt="${esc_prompt}${steer_line}You are agent \"$name\"; your scratch directory is $scratch. Read ${playbook}. ${role_line} First check your scratch directory for drafts left by your previous sessions (a session can be cut off by a usage limit) and resume any that still matter. Work until the frontier is empty or your budget is nearly spent, then release your claims and post a summary."
    start=$(date +%s.%N)
    tools=("Bash(./cg:*)" "Read" "Write" "Edit" "Grep" "Glob")
    # Sessions must not wait inside themselves (a coordinator once held one session for 13 h
    # with Monitor): pacing is the loop's job. These tools need no permission, so deny them.
    no_wait=(Monitor ScheduleWakeup CronCreate)
    extra=(--disallowedTools "${no_wait[@]}")
    if [[ "${CG_NO_WEB:-0}" == 1 ]]; then
      extra=(--disallowedTools "${no_wait[@]}" WebSearch WebFetch)
    elif [[ " explorer referee coordinator " != *" $role "* ]]; then
      tools+=("WebSearch" "WebFetch")     # discovery: only the literature role searches the web
    fi
    # Wall-clock limit per session: bounds brief overshoot (budgets are checked between
    # sessions) and keeps every session inside the run deadline.
    max_s=${CG_SESSION_MAX_S:-10800}; left=$(( DEADLINE - $(date +%s) ))
    (( left < max_s )) && max_s=$left; (( max_s < 10 )) && max_s=10
    if CG_AGENT="$name" CG_ROLE="$role" CG_SCRATCH="$scratch" CLAUDE_CODE_RETRY_WATCHDOG=1 \
         timeout --kill-after=60 "$max_s" "$CLAUDE" -p "$prompt" \
         ${model_args[@]+"${model_args[@]}"} \
         ${SETTINGS_ARGS[@]+"${SETTINGS_ARGS[@]}"} \
         --output-format json \
         --permission-mode acceptEdits \
         --allowedTools "${tools[@]}" \
         ${extra[@]+"${extra[@]}"} \
         > "$out" 2>&1; then rc=0; else rc=$?; fi
    end=$(date +%s.%N)
    # Record tokens (attributed to the problems this session touched) before releasing claims.
    "$CG" --agent "$name" record-session --run "$RUN_ID" --start "$start" --end "$end" --exit "$rc" \
      --output "$out" ${brief_id:+--brief "$brief_id"} >> "$log" 2>&1 || echo "[$(stamp)] could not record session usage" >> "$log"
    if (( rc == 124 || rc == 137 || rc == 143 )); then
      # A killed session reports no usage; fill it from its transcript now, so the token cap sees it.
      if (( rc == 143 )); then echo "[$(stamp)] session ended early by the run watcher (run finished or plan cap); backfilling its usage from the transcript" >> "$log"
      else echo "[$(stamp)] session hit the ${max_s}s wall-clock limit; backfilling its usage from the transcript" >> "$log"; fi
      "$CG" import-usage >> "$log" 2>&1 || echo "[$(stamp)] import-usage failed; run cg import-usage by hand" >> "$log"
    fi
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
    # Ended on purpose by the run watcher (every root settled, or the plan cap): no back-off; the
    # loop top exits or waits at the plan gate.
    (( rc == 143 )) && continue
    decision=$(PYTHONPATH="$ROOT" python3 -m cardgraph.limits "$out" "$rc" \
               "$(printf '%.0f' "$(echo "$end - $start" | bc)")" "$backoff" 2>>"$log" || echo "300 300 limits helper failed")
    wait=${decision%% *}; reason=${decision#* }; backoff=${reason%% *}; reason=${reason#* }
    if (( wait > 0 )); then
      echo "[$(stamp)] pausing ${wait}s: $reason" >> "$log"
      "$CG" --agent "$name" post "pausing ${wait}s: $reason" >/dev/null 2>&1 || true
      sleep_until_deadline_or "$wait"
    else
      case "$role" in                         # some roles pace themselves
        skeptic) sleep_until_deadline_or 120 ;;
        coordinator) sleep_until_deadline_or "${CG_COORDINATOR_PACE_S:-600}" ;;
        literature) sleep_until_deadline_or 300 ;;
        *) sleep 5 ;;
      esac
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
# Agents check the frontier only between sessions, so once every root is settled, sessions that
# are still running (explorers on a brief can run for hours) are ended here; the loops then exit.
(
  mapfile -t agents < "$PIDS"
  while :; do
    sleep "${CG_DONE_POLL_S:-60}"
    alive=0; for pid in "${agents[@]}"; do [[ -d "/proc/$pid" ]] && alive=1; done
    (( alive )) || exit 0
    if "$CG" frontier --claimed --flagged --limit 1 2>/dev/null | grep -q "frontier is empty"; then
      echo "[$(stamp)] nothing left to do; ending running sessions" >> "$PROJECT/.cg/swarm.out"
      for pid in "${agents[@]}"; do pkill -TERM -P "$pid" 2>/dev/null || true; done
    elif [[ -n "${CG_PLAN_CAP:-}" ]] && PYTHONPATH="$ROOT" python3 -m cardgraph.plangate over --cap "$CG_PLAN_CAP" 2>/dev/null; then
      # Over the plan cap: end the running claude sessions only (not cg commands); the loops then
      # wait at the gate until the window resets.
      echo "[$(stamp)] plan 5h usage at the cap ($CG_PLAN_CAP); ending running sessions" >> "$PROJECT/.cg/swarm.out"
      for pid in "${agents[@]}"; do pkill -TERM -x timeout -P "$pid" 2>/dev/null || true; done
    fi
  done
) >/dev/null 2>&1 &
watcher=$!
mapfile -t agent_pids < "$PIDS"
wait "${agent_pids[@]}"
pkill -P "$watcher" 2>/dev/null || true; kill "$watcher" 2>/dev/null || true; wait "$watcher" 2>/dev/null || true
finish
echo "run $RUN_ID ended"
