"""`cg` — command-line interface to the local card graph.

Every agent in the swarm talks to the graph only through this CLI. Identity
comes from --agent or $CG_AGENT. Run `cg <command> -h` for details.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path

from . import db, verify
from .assemble import assemble, build_assembled
from .graph import Graph, GraphError
from .lean_project import Config, Mirror


def _jailed(file: str) -> Path:
    """With CG_FILE_JAIL=1 (blind runs), `cg` reads files only inside the project, so an agent
    can't pull outside material (e.g. a paper elsewhere on disk) into the graph via cg itself."""
    path = Path(file).resolve()
    if os.environ.get("CG_FILE_JAIL") == "1":
        root = Path(os.environ.get("CG_ROOT") or Config.load().root).resolve()
        if path != root and root not in path.parents:
            raise GraphError(f"{file}: outside the project directory; this run only reads files inside {root}")
    return path


def _readfile(file: str) -> str:
    return _jailed(file).read_text()


def _read(value: str | None, file: str | None, what: str, required=True) -> str:
    if file:
        return _readfile(file)
    if value is not None:
        return value
    if required:
        raise SystemExit(f"error: give {what} or {what}-file")
    return ""


def _ctx(args):
    cfg = Config.load()
    g = Graph(db.connect(cfg.db_path))
    return cfg, g, Mirror(cfg)


def _agent(args) -> str:
    return args.agent or os.environ.get("CG_AGENT") or "human"


def _card_line(c, extra="") -> str:
    tag = {"Open": "open", "Proved": "PROVED", "Disproved": "DISPROVED",
           "Conflict": "CONFLICT"}[c["status"]]
    dep = " [deprecated]" if c["deprecated_at"] else ""
    nl = c["nl"].strip().splitlines()[0] if c["nl"].strip() else ""
    return f"{c['name']}  [{tag}]{dep}{extra}  — {nl[:110]}"


# ---------------------------------------------------------------- commands
def cmd_init(args):
    root = Path.cwd()
    if (root / "cg.json").exists() and not args.force:
        cfg = Config.load(root)
        print(f"cg.json exists; re-scaffolding mirror in {cfg.mirror}")
    else:
        cfg = Config(root=root, toolchain=args.toolchain,
                     mathlib_rev=None if args.no_mathlib else args.mathlib_rev)
        cfg.save()
        print(f"wrote {root / 'cg.json'}")
    db.connect(cfg.db_path)
    mirror = Mirror(cfg)
    if args.no_lake:
        mirror.scaffold()
        print(f"scaffolded {cfg.mirror} (skipped lake)")
        return 0
    if not mirror.setup():
        print("mirror setup FAILED (see output above)")
        return 1
    print(f"mirror ready at {cfg.mirror}")
    return 0


def _refs_dir(cfg, value: str | None) -> str:
    """Validate a refs directory and return it relative to the project root."""
    if not value:
        return ""
    d = (cfg.root / value).resolve() if not Path(value).is_absolute() else Path(value).resolve()
    if not d.is_dir():
        raise GraphError(f"refs directory {value!r} does not exist")
    try:
        return str(d.relative_to(cfg.root))
    except ValueError:
        raise GraphError(f"refs directory must be inside the project ({cfg.root})")


def cmd_add_card(args):
    cfg, g, mirror = _ctx(args)
    refs = _refs_dir(cfg, args.refs)
    is_root = args.root or bool(args.after)
    try:
        cid = verify.publish_card(
            g, mirror, name=args.name,
            preamble=_read(args.preamble, args.preamble_file, "--preamble", required=False),
            statement=_read(args.statement, args.statement_file, "--statement"),
            nl=_read(args.nl, args.nl_file, "--nl"), source=args.source or "",
            agent=_agent(args), is_root=is_root, priority=args.priority, refs=refs,
            after_root=args.after, milestone_of=args.milestone_of,
            approved=(not is_root) or args.approve,
            witness=_readfile(args.witness_file) if args.witness_file else "",
            trivial_ok=args.allow_trivial)
    except verify.PublishError as e:
        print(f"REJECTED: {e}")
        return 1
    print(f"published card {args.name} (id {cid}); import it as Theorems.Thm_{args.name.replace('.', '_')}")
    for w in getattr(verify, "LAST_PUBLISH_WARNINGS", []):
        print(f"warning: {w}")
    if is_root and not args.approve:
        print(f"root awaiting approval: run `./cg readback {args.name}`, compare its reading of the Lean "
              f"statement with what you meant, then `./cg approve {args.name}` to put it on the frontier")
    if args.after:
        print(f"ladder stage: opens once {args.after} is proved; its history will be written into this card's refs")
    return 0


def cmd_readback(args):
    """Blind read-back of a card's Lean statement, to compare with what you meant (R4)."""
    from . import readback
    cfg, g, mirror = _ctx(args)
    c = g.card(args.card)
    rb = readback.readback(g, c["name"], args.model)
    print(f"--- what you wrote (nl) ---\n{c['nl'].strip()}\n")
    print(f"--- what a reader with only the Lean sees ---\n{rb}\n")
    if c["is_root"] and c["approved_at"] is None:
        print(f"If these agree, run `./cg approve {c['name']}`; if not, deprecate it and publish a fixed card.")
    return 0


def cmd_metrics(args):
    """Per-root metrics: time to proved, tree shape, failures, stalls, escalations, tokens, waste."""
    from . import metrics, usage
    cfg, g, mirror = _ctx(args)
    names = [args.card] if args.card else [r["name"] for r in g.roots(include_inactive=True)]
    dur = lambda s: "-" if s is None else (f"{s / 60:.0f} min" if s < 5400 else f"{s / 3600:.1f} h")
    print(f"{'root':<30} {'status':<7} {'to proved':>9} {'cards':>5} {'depth':>5} {'sketch':>6} "
          f"{'fail v/c':>8} {'stalls':>6} {'esc':>3} {'tokens':>7} {'tok/acc':>7}  wasted")
    for n in names:
        m = metrics.root_metrics(g, n)
        wasted = "-" if m["wasted_proofs"] is None else (", ".join(m["wasted_proofs"]) or "none")
        print(f"{m['root'][:30]:<30} {m['status'][:7]:<7} {dur(m['time_to_proved_s']):>9} {m['cards']:>5} "
              f"{m['depth']:>5} {m['sketches']:>6} {str(m['failed_verifications']) + '/' + str(m['failed_checks']):>8} "
              f"{m['stalls']:>6} {m['escalations']:>3} {usage.fmt(m['tokens']):>7} "
              f"{usage.fmt(m['tokens_per_accepted']) if m['tokens_per_accepted'] else '-':>7}  {wasted}")
    return 0


def cmd_approve(args):
    cfg, g, mirror = _ctx(args)
    c = g.card(args.card)
    if not c["is_root"]:
        raise GraphError(f"{c['name']} is not a root")
    g.approve(c["name"])
    print(f"{c['name']} approved: {g.root_state(g.card(c['name']))}")
    return 0


def cmd_history(args):
    from . import ladder
    cfg, g, mirror = _ctx(args)
    md = ladder.history_markdown(g, args.card)
    if args.out:
        Path(args.out).write_text(md)
        print(f"wrote {args.out}")
    else:
        print(md)
    return 0


def cmd_add_def(args):
    cfg, g, mirror = _ctx(args)
    try:
        did = verify.publish_definition(g, mirror, name=args.name, code=_readfile(args.file),
                                        nl=_read(args.nl, args.nl_file, "--nl"), agent=_agent(args))
    except verify.PublishError as e:
        print(f"REJECTED: {e}")
        return 1
    print(f"published definition {args.name} (id {did}); import it as "
          f"Definitions.Def_{args.name.replace('.', '_')}")
    return 0


def cmd_verify(args):
    cfg, g, mirror = _ctx(args)
    v = verify.verify_submission(
        g, mirror, card_name=args.card, source=_readfile(args.file), agent=_agent(args),
        kind="disprove" if args.disprove else "prove",
        explanation=_read(args.explain, args.explain_file, "--explain", required=False),
        author=args.author, allow_proved=args.allow_proved, skip_milestones=args.skip_milestones)
    print(f"submission {v.submission_id}: {v.status}" if v.submission_id else f"not submitted: {v.status}")
    if v.message:
        print(v.message)
    if v.newly_proved:
        print("newly PROVED: " + ", ".join(v.newly_proved))
        from . import ladder
        for name in v.newly_proved:           # a proved ladder stage opens the next one (R1)
            for f in ladder.write_history(g, cfg, name):
                print(f"ladder: wrote {f.relative_to(cfg.root)}; the next stage is open")
    return 0 if v.status in ("ACCEPTED", "SKETCH_ACCEPTED") else 2


def _draft_card(g, file: str, explicit: str | None):
    """The card a draft is for: --card, or the file name (drafts are named <slug>.lean)."""
    if explicit:
        return g.card(explicit)
    stem = Path(file).stem
    for cand in (stem, *(stem[len(p):] for p in ("Sol_", "S_", "Sub_", "draft_") if stem.startswith(p))):
        c = g.card_by_slug(cand.replace(".", "_"))
        if c:
            return c
    return None


def cmd_check(args):
    cfg, g, mirror = _ctx(args)
    ok, out = verify.check_draft(mirror, str(_jailed(args.file)))
    print(out.strip() or "(no output)")
    print("OK" if ok else "NOT OK")
    card = _draft_card(g, args.file, args.card)
    if card:  # per-card failure memory (R5); a failing check is evidence the card is hard
        g.record_check(card["id"], _agent(args), ok)
    return 0 if ok else 1


def cmd_show(args):
    cfg, g, mirror = _ctx(args)
    c = g.card(args.card)
    ok, flag = g.review_counts(c["id"])
    print(_card_line(c))
    print(f"module: Theorems.Thm_{c['slug']}   created by {c['created_by']}"
          f"   root={bool(c['is_root'])} priority={c['priority']}")
    if c["deprecated_at"]:
        rep = g.card_by_id(c["replaced_by"])["name"] if c["replaced_by"] else "-"
        print(f"DEPRECATED: {c['deprecated_reason']} (replaced by {rep})")
    print(f"source: {c['source'] or '-'}")
    refs = g.refs_for(c["name"])
    if refs:
        print("references: " + "; ".join(f"{d}/ (for {n})" for n, d in refs) + "   (./cg refs CARD lists them)")
    if c["status"] == "Open" and not c["deprecated_at"] and c["id"] not in g.needed_ids():
        print("NOT NEEDED: no open root depends on this card any more; don't work on it")
    if c["is_root"]:
        print(f"root: {g.root_state(c)}")
    if c["guide"]:
        print(f"\n--- guide (read this first) ---\n{c['guide'].strip()}")
    d = g.difficulty(c["id"])
    if any(d.values()):
        from . import escalation
        why = escalation.eligible(g, cfg, c["id"]) if c["status"] == "Open" else None
        print(f"difficulty: {d['failed_verifications']} failed verifications, {d['stalls']} stalled sessions,"
              f" {d['failed_checks']} failed checks" + (f"; eligible for escalation ({why})" if why else ""))
    print(f"\n--- natural language ---\n{c['nl'].strip()}")
    print(f"\n--- Lean (preamble + statement) ---\n{c['preamble'].rstrip()}\n\n{c['statement'].strip()}")
    print(f"\n--- reviews: {ok} ok, {flag} flag ---")
    for r in g.q("SELECT * FROM reviews WHERE card_id=? ORDER BY id", c["id"]):
        print(f"  [{r['verdict']}] {r['agent']}: {r['comment']}")
    sk = g.sketches(c["id"])
    print(f"\n--- accepted proofs/sketches: {len(sk)} ---")
    for s in sk:
        kids = ", ".join(f"{k['name']}[{k['status']}]" for k in s["children"]) or "(direct)"
        print(f"  #{s['submission']['id']} by {s['submission']['agent']}"
              f"{' DEAD' if s['dead'] else ''}: {kids}")
    parents = g.q("SELECT DISTINCT c.name FROM sub_children sc JOIN submissions s ON"
                  " s.id=sc.submission_id JOIN cards c ON c.id=s.card_id WHERE sc.card_id=?"
                  " AND s.status IN ('ACCEPTED','SKETCH_ACCEPTED')", c["id"])
    if parents:
        print("used by: " + ", ".join(p["name"] for p in parents))
    claim = g.q1("SELECT * FROM claims WHERE card_id=? AND expires_at>?", c["id"], time.time())
    if claim:
        print(f"claimed by {claim['agent']} for {int(claim['expires_at'] - time.time())}s")
    subs = g.q("SELECT id, agent, author, kind, status, substr(message,1,160) AS m FROM submissions"
               " WHERE card_id=? ORDER BY id DESC LIMIT ?", c["id"], args.attempts)
    if subs:
        print(f"\n--- last {len(subs)} submissions (cg source <id> for code) ---")
        for s in subs:
            m = s["m"].replace("\n", " ")
            who = f"{s['author']} (submitted by {s['agent']})" if s["author"] else s["agent"]
            print(f"  #{s['id']} {s['kind']} {s['status']} by {who}: {m}")
    return 0


def cmd_source(args):
    cfg, g, mirror = _ctx(args)
    s = g.q1("SELECT * FROM submissions WHERE id=?", args.id)
    if not s:
        raise GraphError(f"no submission {args.id}")
    by = f", written by {s['author']}, submitted by {s['agent']}" if s["author"] else f", by {s['agent']}"
    print(f"-- submission {s['id']} for {g.card_by_id(s['card_id'])['name']}: {s['status']}{by}")
    print(s["source"])
    if s["explanation"]:
        print(f"-- explanation --\n{s['explanation']}")
    if args.message and s["message"]:
        print(f"-- verifier message --\n{s['message']}")
    return 0


def cmd_def(args):
    cfg, g, mirror = _ctx(args)
    d = g.definition(args.name)
    print(f"{d['name']}  (import Definitions.Def_{d['slug']})  by {d['created_by']}")
    print(d["nl"].strip() + "\n\n" + d["code"])
    return 0


def cmd_tree(args):
    cfg, g, mirror = _ctx(args)
    seen: set[int] = set()

    def walk(cid, depth):
        c = g.card_by_id(cid)
        again = cid in seen
        print("  " * depth + _card_line(c, " (↑ shown above)" if again else ""))
        if again or depth >= args.depth:
            return
        seen.add(cid)
        for s in g.sketches(cid):
            if s["dead"]:
                continue
            if len(g.sketches(cid)) > 1:
                print("  " * (depth + 1) + f"· via #{s['submission']['id']}")
            for k in s["children"]:
                walk(k["id"], depth + 1)

    roots = [g.card(args.card)] if args.card else g.roots()
    for r in roots:
        walk(r["id"], 0)
    return 0


def cmd_frontier(args):
    cfg, g, mirror = _ctx(args)
    items = g.frontier(args.root, include_flagged=args.flagged, include_claimed=args.claimed)
    if args.unreviewed:
        items = [i for i in items if i["reviews_ok"] == 0]
    if not items:
        print("frontier is empty" + ("" if g.roots() or args.root else " (no root cards; add one with --root)"))
    for it in items[:args.limit]:
        extra = f"  depth={it['depth']} reviews={it['reviews_ok']}ok/{it['reviews_flag']}flag" \
                f" attempts={it['attempts']}"
        if it["claim"]:
            extra += f" claimed-by={it['claim']['agent']}"
        print(_card_line(it["card"], extra))
    if len(items) > args.limit:
        print(f"... {len(items) - args.limit} more")
    return 0


def cmd_search(args):
    cfg, g, mirror = _ctx(args)
    cards, defs = g.search(" ".join(args.query), limit=args.limit,
                           include_deprecated=args.deprecated)
    for c in cards:
        print("card " + _card_line(c))
    for d in defs:
        print(f"def  {d['name']}  — {d['nl'].strip().splitlines()[0][:110]}")
    if not cards and not defs:
        print("no matches")
    return 0


def cmd_claim(args):
    cfg, g, mirror = _ctx(args)
    g.claim(args.card, _agent(args), args.ttl, force=args.force)
    print(f"claimed {args.card} for {args.ttl}s")
    return 0


def cmd_release(args):
    cfg, g, mirror = _ctx(args)
    stalls = g.release(args.card, _agent(args))
    if args.tried or args.failed or args.next:
        g.post(_agent(args), f"released. tried: {args.tried or '-'} | failed at: {args.failed or '-'}"
                             f" | next idea: {args.next or '-'}", args.card)
    print(f"released {args.card}" + (" (recorded as a stall: no accepted proof while you held it)" if stalls else ""))
    return 0


def cmd_guide(args):
    """Set or show a card's guide: the distilled dead ends and advice for the next attempt."""
    cfg, g, mirror = _ctx(args)
    if args.file or args.text:
        g.set_guide(args.card, _read(args.text, args.file, "--text"))
        g.post(_agent(args), "updated the guide for this card (./cg guide CARD)", args.card)
        print(f"guide for {args.card} updated")
    else:
        print(g.card(args.card)["guide"] or f"{args.card} has no guide yet")
    return 0


def cmd_refs(args):
    """List the curated reference files that apply to a card (its own and its ancestors')."""
    cfg, g, mirror = _ctx(args)
    guide = g.card(args.card)["guide"]
    if guide:
        print(f"guide for {args.card} (read first; ./cg guide {args.card}):\n{guide.strip()}\n")
    found = g.refs_for(args.card)
    if not found:
        print(f"no reference material is attached to {args.card} or any card above it")
        return 0
    for owner, rel in found:
        d = cfg.root / rel
        print(f"{rel}/  (attached to {owner})")
        files = sorted(f for f in d.rglob("*") if f.is_file() and not f.name.startswith("."))
        if not files:
            print("  (empty)")
        for f in files:
            size = f.stat().st_size
            print(f"  {f}  ({size // 1024 or 1} KB)")
    return 0


def cmd_set_refs(args):
    cfg, g, mirror = _ctx(args)
    g.set_refs(args.card, _refs_dir(cfg, args.dir) if args.dir else "")
    print(f"refs for {args.card}: {args.dir or '(none)'}")
    return 0


def cmd_record_session(args):
    """Called by swarm.sh after each session: store its token usage and print its final text."""
    from . import usage
    cfg, g, mirror = _ctx(args)
    out = Path(args.output).read_text(errors="replace") if Path(args.output).exists() else ""
    sid, u, roots = usage.record_session(g, run=args.run, agent=_agent(args), start=args.start,
                                         end=args.end, exit_code=args.exit, output=out)
    if args.brief:
        g.conn.execute("UPDATE sessions SET brief_id=? WHERE id=?", (args.brief, sid))
    print(u.result.strip() or "(no final text)")
    print(f"[session {sid}: {usage.fmt(u.total)} tokens ({usage.fmt(u.output_tokens)} output), "
          f"~${u.cost_usd:.2f}, {u.num_turns} turns; counted toward: {', '.join(roots) or 'no problem'}"
          f"{'' if u.parsed else '; no usage JSON found'}]")
    return 0


def cmd_tokens(args):
    """Token usage per agent and per problem. With --check CAP, exit 3 once the run reaches CAP."""
    from . import usage
    cfg, g, mirror = _ctx(args)
    if args.check is not None:
        cap = usage.parse_tokens(args.check)
        used = usage.run_total(g.conn, args.run)
        print(f"run {args.run}: {usage.fmt(used)} of {usage.fmt(cap) if cap else 'unlimited'} tokens")
        return 3 if cap and used >= cap else 0
    scope = f"run {args.run}" if args.run else "all runs"
    # sessions imported from transcripts carry no cost estimate; don't print a fake $0
    cost = lambda r: f", ~${r['cost']:.2f} (API-price estimate)" if r.get("cost") else ""
    print(f"Tokens by agent ({scope}):")
    for r in usage.by_agent(g.conn, args.run):
        print(f"  {r['agent']:<10} {usage.fmt(r['tokens']):>8}  ({usage.fmt(r['output'])} output,"
              f" {r['sessions']} sessions{cost(r)})")
    print(f"Tokens by model ({scope}):")
    for r in usage.by_model(g.conn, args.run):
        print(f"  {r['model']:<22} {usage.fmt(r['tokens']):>8}  ({r['sessions']} sessions{cost(r)})")
    print(f"Tokens by problem ({scope}):")
    for r in usage.by_root(g.conn, args.run):
        print(f"  {r['root'] or '(not tied to a problem)':<40} {usage.fmt(r['tokens']):>8}{cost(r)}")
    return 0


def cmd_escalate(args):
    from . import escalation
    cfg, g, mirror = _ctx(args)
    eid = escalation.request(g, cfg, card_name=args.card, agent=_agent(args),
                             reason=_read(args.reason, args.reason_file, "--reason"), force=args.force)
    print(f"escalation #{eid} queued: {args.card} is reserved for one {cfg.escalation_model} session. "
          "Release your claim on it (done) and move on to another card.")
    return 0


def cmd_escalations(args):
    from . import escalation
    cfg, g, mirror = _ctx(args)
    rows = g.q("SELECT e.*, c.name AS card FROM escalations e JOIN cards c ON c.id=e.card_id"
               " ORDER BY e.id DESC LIMIT ?", args.limit)
    blocked = escalation.blocked_until(g)
    if blocked > time.time():
        print(f"{cfg.escalation_model} is at its usage limit until {time.strftime('%a %H:%M', time.localtime(blocked))}")
    if not rows:
        print("no escalations yet")
    for e in rows:
        who = f", taken by {e['taken_by']}" if e["taken_by"] else ""
        print(f"#{e['id']} {e['card']} [{e['status']}] {e['model']}, requested by {e['requested_by']}{who}"
              f"{': ' + e['outcome'] if e['outcome'] else ''}\n    reason: {e['reason'][:200]}")
    return 0


def cmd_escalation_take(args):
    """Used by swarm.sh: print the escalation this agent should run now as JSON, or nothing."""
    from . import escalation
    cfg, g, mirror = _ctx(args)
    e = escalation.take(g, cfg, agent=_agent(args), run=args.run, token_cap=args.cap)
    if e:
        e["prompt"] = escalation.prompt_for(e)
        print(json.dumps(e))
    return 0


def cmd_escalation_finish(args):
    from . import escalation
    cfg, g, mirror = _ctx(args)
    out = Path(args.output).read_text(errors="replace") if Path(args.output).exists() else ""
    print(f"escalation #{args.id}: {escalation.finish(g, args.id, out)}")
    return 0


def cmd_import_usage(args):
    """Backfill token usage from Claude Code's local transcripts of swarm sessions."""
    from . import usage
    cfg, g, mirror = _ctx(args)
    d = Path(args.dir) if args.dir else usage.transcript_dir(cfg.root)
    if args.redo and not args.dry_run:
        print(f"removed {usage.remove_imported(g)} previously imported session(s)")
    rows = usage.import_transcripts(g, d, dry_run=args.dry_run)
    if not rows:
        print(f"nothing new to import from {d}")
        return 0
    for t in rows:
        who = t["agent"] + (" (inferred)" if t["agent_inferred"] else "")
        print(f"{t['action']:<8} {t['run']}  {who:<20} {usage.fmt(t['input_tokens'] + t['cache_creation_tokens'] + t['cache_read_tokens'] + t['output_tokens']):>7}"
              f"  {t['model'] or '?':<18} {', '.join(t['roots']) or '(no problem)'}")
    print(f"{'would import' if args.dry_run else 'imported'} {len(rows)} session(s) from {d}")
    return 0


def _role() -> str:
    return os.environ.get("CG_ROLE", "operator" if not os.environ.get("CG_AGENT") else "prover")


def cmd_note(args):
    """Informal notes: the discovery layer (docs/discovery-mode.md)."""
    from . import discovery as D
    cfg, g, mirror = _ctx(args)
    me, q = _agent(args), cfg.referee_quorum
    if args.action == "add":
        nid = D.add_note(g, kind=args.kind, title=args.title, body=_read(args.body, args.file, "--body"),
                         author=me, parents=[int(x) for x in args.parent or []], brief_id=args.brief)
        print(f"note #{nid} added ({args.kind})")
    elif args.action == "edit":
        r = D.edit_note(g, args.id, body=_read(args.body, args.file, "--body"), author=me, title=args.title)
        print(f"note #{args.id} is now revision r{r}; earlier referee reports no longer count")
    elif args.action == "show":
        n = D.note(g, args.id)
        print(f"#{n['id']} [{n['kind']}, {n['status']}, r{n['revision']}] {n['title']}  by {n['author']}"
              + (f"  (brief #{n['brief_id']})" if n["brief_id"] else ""))
        if n["status_reason"]:
            print(f"status: {n['status_reason']}")
        ls = D.links(g, n["id"])
        if ls:
            print("links: " + ", ".join(ls))
        print("\n" + n["body"].strip())
        reps, hidden = D.visible_reports(g, n["id"], me, _role())
        print(f"\n--- referee reports ({len(reps)} shown" + (", others on this revision hidden until you file yours"
              if hidden else "") + ") ---")
        for r in reps:
            print(f"  r{r['revision']} {r['referee']} [{r['verdict']}] on: {r['joint']}\n    {r['body'].strip()[:1500]}")
    elif args.action == "list":
        rows = g.q("SELECT * FROM notes ORDER BY id DESC LIMIT ?", args.limit) if not args.status else \
            g.q("SELECT * FROM notes WHERE status=? ORDER BY id DESC LIMIT ?", args.status, args.limit)
        for n in rows:
            print(f"#{n['id']:<4} {n['kind']:<14} {n['status']:<10} r{n['revision']} {n['author']:<9} {n['title'][:90]}")
        if not rows:
            print("no notes yet")
    elif args.action == "search":
        terms = (args.query or "").split()
        where = " AND ".join("(title LIKE ? OR body LIKE ?)" for _ in terms) or "1"
        for n in g.q(f"SELECT * FROM notes WHERE {where} ORDER BY id DESC LIMIT 40",
                     *[f"%{t}%" for t in terms for _ in range(2)]):
            print(f"#{n['id']:<4} {n['kind']:<14} {n['status']:<10} {n['title'][:100]}")
    elif args.action == "dead-ends":
        rows = D.dead_ends(g)
        print("Dead ends and refuted notes (do not repeat these without a new idea):" if rows else "no dead ends recorded yet")
        for n in rows:
            why = n["status_reason"] or n["body"].strip().splitlines()[0]
            print(f"  #{n['id']} {n['title'][:80]}: {why[:220]}")
    elif args.action == "referee":
        st = D.referee(g, args.id, referee=me, joint=args.joint or "", verdict=args.verdict or "",
                       body=_read(args.body, args.file, "--body"), quorum=q)
        print(f"report filed; note #{args.id} is now {st}")
    elif args.action == "needs-referee":
        rows = D.needs_referee(g, me, q)
        for n in rows:
            print(f"#{n['id']:<4} {n['kind']:<14} r{n['revision']} by {n['author']:<9} {n['title'][:90]}")
        if not rows:
            print("nothing awaits your report")
    elif args.action == "refute":
        D.refute(g, args.id, me, _read(args.body, args.file, "--body"))
        print(f"note #{args.id} refuted (now in the dead-end ledger)")
    elif args.action == "supersede":
        D.supersede(g, args.id, args.by, me)
        print(f"note #{args.id} superseded by #{args.by}")
    elif args.action == "link":
        D.link(g, args.id, args.kind_link, args.target)
        print("linked")
    elif args.action == "promote":
        D.promote(g, args.id, agent=me, risky_card=args.risky_card, quorum=q)
        print(f"note #{args.id} promoted; publish its milestones as cards (--milestone-of the target)")
    return 0


def cmd_brief(args):
    from . import discovery as D
    cfg, g, mirror = _ctx(args)
    me = _agent(args)
    if args.action == "add":
        from . import usage
        bid = D.add_brief(g, title=args.title, direction=args.direction, rationale=args.rationale,
                          control=args.control, kill=args.kill, forecast=args.forecast,
                          token_budget=usage.parse_tokens(args.budget), author=me)
        print(f"brief #{bid} added")
    elif args.action == "list":
        for b in g.q("SELECT * FROM briefs ORDER BY id"):
            print(f"#{b['id']:<3} {b['status']:<9} p={b['forecast']:.2f} spent {D.brief_spent(g, b['id']):>10,} of "
                  f"{b['token_budget']:,}  {b['taken_by'] or '-':<9} {b['title'][:70]}")
    elif args.action == "show":
        b = g.q1("SELECT * FROM briefs WHERE id=?", args.id)
        if not b:
            raise GraphError(f"no brief #{args.id}")
        print(f"brief #{b['id']} [{b['status']}] {b['title']}  (forecast {b['forecast']:.2f}, by {b['author']})\n"
              f"direction: {b['direction']}\nrationale: {b['rationale']}\ncontrol case: {b['control']}\n"
              f"kill when: {b['kill']}\nbudget: {D.brief_spent(g, b['id']):,} of {b['token_budget']:,} tokens"
              + (f"\noutcome: {b['outcome']}" if b["outcome"] else ""))
        for n in g.q("SELECT id, kind, status, title FROM notes WHERE brief_id=? ORDER BY id", b["id"]):
            print(f"  note #{n['id']} {n['kind']} {n['status']}: {n['title'][:80]}")
    elif args.action == "take":
        b = D.take_brief(g, me)
        print(json.dumps(b) if (b and args.json) else (f"brief #{b['id']}: {b['title']}" if b else "no open briefs"))
    elif args.action == "close":
        D.close_brief(g, args.id, args.status, args.outcome or "", me)
        print(f"brief #{args.id} {args.status}")
    return 0


def cmd_steer(args):
    from . import discovery as D
    cfg, g, mirror = _ctx(args)
    if args.action == "add":
        sid = D.steer(g, " ".join(args.text), _agent(args))
        print(f"steer #{sid} active: it is prepended to every agent prompt until removed")
    elif args.action == "remove":
        g.conn.execute("UPDATE steers SET removed_at=? WHERE id=?", (time.time(), int(args.text[0])))
        print("removed")
    else:
        rows = D.active_steers(g)
        if args.plain:
            print("\n".join(f"- {r['body']}" for r in rows))
        else:
            for r in rows:
                print(f"#{r['id']} ({r['author']}): {r['body']}")
            if not rows:
                print("no active steers")
    return 0


def cmd_exp(args):
    """Run a Python script in the experiment sandbox (no network, no project files)."""
    from . import sandbox
    cfg, g, mirror = _ctx(args)
    if args.action == "show":
        e = g.q1("SELECT * FROM experiments WHERE id=?", args.id)
        if not e:
            raise GraphError(f"no experiment #{args.id}")
        print(f"experiment #{e['id']} by {e['agent']} exit {e['exit_code']} in {e['wall_s']:.1f}s"
              + (f" (note #{e['note_id']})" if e["note_id"] else "") + f"\n--- script ---\n{e['script']}\n"
              f"--- stdout ---\n{e['stdout']}" + (f"\n--- stderr ---\n{e['stderr']}" if e["stderr"].strip() else ""))
        return 0
    eid, r = sandbox.run_experiment(g, agent=_agent(args), script=_readfile(args.file), note_id=args.note,
                                    timeout_s=args.timeout or cfg.experiment_timeout_s,
                                    mem_mb=args.mem or cfg.experiment_mem_mb)
    print(f"experiment #{eid}: exit {r['exit_code']} in {r['wall_s']:.1f}s\n{r['stdout']}"
          + (f"\n[stderr]\n{r['stderr'][-3000:]}" if r["stderr"].strip() else ""))
    return 0 if r["exit_code"] == 0 else 1


def cmd_release_all(args):
    cfg, g, mirror = _ctx(args)
    print(f"released {g.release_all(_agent(args))} claim(s)")
    return 0


def cmd_review(args):
    cfg, g, mirror = _ctx(args)
    g.review(args.card, _agent(args), args.verdict, args.comment or "")
    print(f"recorded {args.verdict} on {args.card}")
    return 0


def cmd_post(args):
    cfg, g, mirror = _ctx(args)
    g.post(_agent(args), " ".join(args.message), args.card)
    print("posted")
    return 0


def cmd_feed(args):
    cfg, g, mirror = _ctx(args)
    for p in g.feed(args.since, args.limit, args.card):
        when = time.strftime("%m-%d %H:%M", time.localtime(p["created_at"]))
        about = f" on {p['card']}" if p["card"] else ""
        print(f"#{p['id']} {when} {p['agent']}{about}: {p['body']}")
    return 0


def cmd_deprecate(args):
    cfg, g, mirror = _ctx(args)
    g.deprecate(args.card, args.reason, args.replaced_by)
    g.post(_agent(args), f"deprecated {args.card}: {args.reason}", args.card)
    print(f"deprecated {args.card}")
    return 0


def cmd_root(args):
    cfg, g, mirror = _ctx(args)
    g.set_root(args.card, not args.unset)
    if args.priority is not None:
        g.set_priority(args.card, args.priority)
    print("ok")
    return 0


def cmd_priority(args):
    cfg, g, mirror = _ctx(args)
    g.set_priority(args.card, args.priority)
    print("ok")
    return 0


def cmd_status(args):
    cfg, g, mirror = _ctx(args)
    print(json.dumps(g.stats(), indent=2) if args.json else
          "  ".join(f"{k}={v}" for k, v in g.stats().items()))
    for r in g.roots():
        print(_card_line(r, f"  open-leaves={len(g.frontier(r['name'], True, True))}"))
    return 0


def cmd_assemble(args):
    cfg, g, mirror = _ctx(args)
    out = Path(args.out) if args.out else cfg.state / "assembled" / args.card.replace(".", "_")
    m = assemble(g, cfg, args.card, out)
    print(f"assembled {len(m['cards'])} cards into {out}")
    if args.build:
        from .assemble import assemble_and_build
        ok = assemble_and_build(g, cfg, args.card, out)
        print("END-TO-END CHECK PASSED" if ok else "END-TO-END CHECK FAILED")
        return 0 if ok else 1
    print(f"next: cg assemble {args.card} --build   (or: cd {out} && lake build)")
    return 0


def cmd_dashboard(args):
    from .dashboard import Projects, serve
    dirs = [Path(d) for d in args.project]
    try:
        dirs.insert(0, Config.load().root)     # the current project, when run inside one
    except FileNotFoundError:
        if not dirs and not args.scan:
            raise
    projects = Projects(dirs, [Path(d) for d in args.scan])
    if not projects.all():
        print("no projects found (give --project DIR or --scan DIR)")
        return 1
    serve(projects, args.host, args.port)
    return 0


def cmd_sync_mirror(args):
    """Rewrite every published module into the mirror and rebuild (recovery)."""
    cfg, g, mirror = _ctx(args)
    mirror.scaffold()
    with mirror.lock():
        for d in g.q("SELECT * FROM definitions"):
            mirror.write(mirror.def_path(d["slug"]), d["code"])
        for c in g.q("SELECT * FROM cards"):
            mirror.write(mirror.thm_path(c["slug"]), verify.card_module_text(c["preamble"], c["statement"]))
        for lib in ("CG", "Definitions", "Theorems"):
            ok, out = mirror.runner.build(lib)
            print(f"lake build {lib}: {'ok' if ok else 'FAILED'}")
            if not ok:
                print(out[-4000:])
                return 1
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="cg", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--agent", help="agent name (default $CG_AGENT or 'human')")
    sub = p.add_subparsers(dest="cmd", required=True)

    def add(name, fn, help):
        sp = sub.add_parser(name, help=help, description=help)
        sp.set_defaults(fn=fn)
        return sp

    sp = add("init", cmd_init, "create cg.json, the database and the Lean mirror")
    sp.add_argument("--toolchain", default="leanprover/lean4:v4.33.1")
    sp.add_argument("--mathlib-rev", default="0df444a360eaa60ab8c11dca51a86af692955474")
    sp.add_argument("--no-mathlib", action="store_true", help="core Lean only (tests/toys)")
    sp.add_argument("--no-lake", action="store_true", help="write files only, do not run lake")
    sp.add_argument("--force", action="store_true", help="overwrite cg.json")

    sp = add("add-card", cmd_add_card, "publish a new theorem card (immutable once published)")
    sp.add_argument("--name", required=True, help="Lean name, e.g. FLT.frey_curve_semistable")
    sp.add_argument("--statement"); sp.add_argument("--statement-file")
    sp.add_argument("--preamble"); sp.add_argument("--preamble-file")
    sp.add_argument("--nl", help="natural-language statement (paper quality)"); sp.add_argument("--nl-file")
    sp.add_argument("--source", help="citation with theorem/page number")
    sp.add_argument("--root", action="store_true", help="mark as a root goal (humans)")
    sp.add_argument("--priority", type=int, default=0)
    sp.add_argument("--refs", help="directory of curated reference material (e.g. problems/X/refs)")
    sp.add_argument("--after", metavar="ROOT", help="ladder stage: a root that opens once ROOT is proved")
    sp.add_argument("--milestone-of", metavar="CARD", help="blueprint milestone of CARD (usually the root)")
    sp.add_argument("--approve", action="store_true", help="put a root on the frontier now (skip `cg approve`)")
    sp.add_argument("--witness-file", help="Lean showing the hypotheses are satisfiable (compiled and stored)")
    sp.add_argument("--allow-trivial", action="store_true",
                    help="publish even if standard tactics close the statement (it is then content-free)")

    sp = add("add-def", cmd_add_def, "publish a definition module (immutable once published)")
    sp.add_argument("--name", required=True); sp.add_argument("--file", required=True)
    sp.add_argument("--nl"); sp.add_argument("--nl-file")

    sp = add("verify", cmd_verify, "submit a proof/disproof/sketch of a card for verification")
    sp.add_argument("card"); sp.add_argument("file")
    sp.add_argument("--disprove", action="store_true", help="file proves ¬(∀ ..., statement)")
    sp.add_argument("--explain"); sp.add_argument("--explain-file")
    sp.add_argument("--author", help="agent who wrote this proof, if not you (gives them the credit)")
    sp.add_argument("--skip-milestones", action="store_true",
                    help="humans: allow a proof that ignores the card's blueprint milestones")
    sp.add_argument("--allow-proved", action="store_true",
                    help="submit even though the card is already Proved (e.g. a shorter proof)")

    sp = add("check", cmd_check, "compile a draft against the mirror (only the pass/fail is logged, per card)")
    sp.add_argument("file")
    sp.add_argument("--card", help="card the draft is for (default: inferred from the file name <slug>.lean)")

    sp = add("show", cmd_show, "everything about one card")
    sp.add_argument("card"); sp.add_argument("--attempts", type=int, default=8)

    sp = add("source", cmd_source, "print a submission's Lean source")
    sp.add_argument("id", type=int); sp.add_argument("--message", action="store_true")

    sp = add("def", cmd_def, "print a definition"); sp.add_argument("name")

    sp = add("tree", cmd_tree, "print the decomposition tree under a card (default: roots)")
    sp.add_argument("card", nargs="?"); sp.add_argument("--depth", type=int, default=6)

    sp = add("frontier", cmd_frontier, "open leaves to work on, best first")
    sp.add_argument("--root"); sp.add_argument("--limit", type=int, default=25)
    sp.add_argument("--flagged", action="store_true", help="include flagged cards")
    sp.add_argument("--claimed", action="store_true", help="include cards claimed by others")
    sp.add_argument("--unreviewed", action="store_true", help="only cards nobody has reviewed ok yet")

    sp = add("search", cmd_search, "search cards and definitions")
    sp.add_argument("query", nargs="+"); sp.add_argument("--limit", type=int, default=30)
    sp.add_argument("--deprecated", action="store_true")

    sp = add("claim", cmd_claim, "lease a card so other agents skip it")
    sp.add_argument("card"); sp.add_argument("--ttl", type=int, default=3600)
    sp.add_argument("--force", action="store_true")

    sp = add("release", cmd_release, "drop your lease on a card, ideally saying what you learned")
    sp.add_argument("card")
    sp.add_argument("--tried", help="approach you took"); sp.add_argument("--failed", help="where/why it failed")
    sp.add_argument("--next", help="the next idea worth trying")

    sp = add("guide", cmd_guide, "show, or set with --file/--text, a card's guide (dead ends and what to try)")
    sp.add_argument("card"); sp.add_argument("--file"); sp.add_argument("--text")

    sp = add("refs", cmd_refs, "list the reference files (papers, blueprint) that apply to a card")
    sp.add_argument("card")

    sp = add("set-refs", cmd_set_refs, "attach a reference directory to a card (humans); omit DIR to clear")
    sp.add_argument("card"); sp.add_argument("dir", nargs="?")

    sp = add("record-session", cmd_record_session, "store a swarm session's token usage (used by swarm.sh)")
    sp.add_argument("--run", required=True); sp.add_argument("--start", type=float, required=True)
    sp.add_argument("--end", type=float, required=True); sp.add_argument("--exit", type=int, required=True)
    sp.add_argument("--output", required=True, help="file holding the session's stdout/stderr")
    sp.add_argument("--brief", type=int, help="explorer sessions: the brief the tokens count toward")

    sp = add("tokens", cmd_tokens, "token usage per agent and per problem; --check CAP for the run cap")
    sp.add_argument("--run", help="restrict to one swarm run (default: all runs)")
    sp.add_argument("--check", metavar="CAP", help="exit 3 if --run has used at least CAP tokens (e.g. 200M)")

    sp = add("readback", cmd_readback, "blind read-back of a card's Lean statement by a tool-less model session")
    sp.add_argument("card"); sp.add_argument("--model")

    sp = add("metrics", cmd_metrics, "per-root metrics: time to proved, tree shape, failures, tokens, waste")
    sp.add_argument("card", nargs="?")

    sp = add("approve", cmd_approve, "approve a root after reviewing it (puts it on the frontier)")
    sp.add_argument("card")

    sp = add("history", cmd_history, "a proved root's history (tree, explanations, Lean) as Markdown")
    sp.add_argument("card"); sp.add_argument("--out")

    sp = add("escalate", cmd_escalate,
             "ask for one session on a stronger model for a card you are stuck on (rules in SOLVER.md)")
    sp.add_argument("card"); sp.add_argument("--reason"); sp.add_argument("--reason-file")
    sp.add_argument("--force", action="store_true", help="skip the necessity checks (humans only)")

    sp = add("escalations", cmd_escalations, "list escalation requests and their status")
    sp.add_argument("--limit", type=int, default=20)

    sp = add("escalation-take", cmd_escalation_take, "(swarm.sh) claim the next pending escalation")
    sp.add_argument("--run", required=True); sp.add_argument("--cap", type=int, required=True)

    sp = add("escalation-finish", cmd_escalation_finish, "(swarm.sh) close an escalation after its session")
    sp.add_argument("id", type=int); sp.add_argument("--output", required=True)

    sp = add("import-usage", cmd_import_usage,
             "backfill token usage of past swarm sessions from Claude Code's local transcripts")
    sp.add_argument("--dir", help="transcript directory (default: ~/.claude/projects/<this project>)")
    sp.add_argument("--dry-run", action="store_true")
    sp.add_argument("--redo", action="store_true",
                    help="first delete all previously imported sessions (repairs double counting by older versions)")

    sp = add("note", cmd_note, "informal notes: add/edit/show/list/search/dead-ends/referee/needs-referee/"
                               "refute/supersede/link/promote")
    sp.add_argument("action", choices=["add", "edit", "show", "list", "search", "dead-ends", "referee",
                                       "needs-referee", "refute", "supersede", "link", "promote"])
    sp.add_argument("id", nargs="?", type=int)
    sp.add_argument("--kind", default="idea"); sp.add_argument("--title"); sp.add_argument("--body")
    sp.add_argument("--file"); sp.add_argument("--parent", action="append"); sp.add_argument("--brief", type=int)
    sp.add_argument("--joint"); sp.add_argument("--verdict", choices=["pass", "gap", "fatal"])
    sp.add_argument("--by", type=int); sp.add_argument("--kind-link", dest="kind_link")
    sp.add_argument("--target"); sp.add_argument("--risky-card"); sp.add_argument("--status")
    sp.add_argument("--query"); sp.add_argument("--limit", type=int, default=40)

    sp = add("brief", cmd_brief, "research briefs: add/list/show/take/close")
    sp.add_argument("action", choices=["add", "list", "show", "take", "close"])
    sp.add_argument("id", nargs="?", type=int)
    sp.add_argument("--title"); sp.add_argument("--direction"); sp.add_argument("--rationale")
    sp.add_argument("--control"); sp.add_argument("--kill"); sp.add_argument("--forecast", type=float, default=0.1)
    sp.add_argument("--budget", default="20M"); sp.add_argument("--status", default="retired")
    sp.add_argument("--outcome"); sp.add_argument("--json", action="store_true")

    sp = add("steer", cmd_steer, "operator steering: add TEXT / list / remove ID")
    sp.add_argument("action", choices=["add", "list", "remove"]); sp.add_argument("text", nargs="*")
    sp.add_argument("--plain", action="store_true")

    sp = add("exp", cmd_exp, "sandboxed Python experiments: run FILE [--note ID] / show ID")
    sp.add_argument("action", choices=["run", "show"]); sp.add_argument("file", nargs="?")
    sp.add_argument("--id", type=int); sp.add_argument("--note", type=int)
    sp.add_argument("--timeout", type=int); sp.add_argument("--mem", type=int)

    add("release-all", cmd_release_all, "drop every claim held by this agent")

    sp = add("review", cmd_review, "record whether a card's statement is true and faithful")
    sp.add_argument("card"); sp.add_argument("verdict", choices=["ok", "flag"])
    sp.add_argument("--comment")

    sp = add("post", cmd_post, "post to the shared discussion feed")
    sp.add_argument("message", nargs="+"); sp.add_argument("--card")

    sp = add("feed", cmd_feed, "read the discussion feed")
    sp.add_argument("--since", type=int, default=0); sp.add_argument("--limit", type=int, default=40)
    sp.add_argument("--card")

    sp = add("deprecate", cmd_deprecate, "retire a card (e.g. false or unfaithful)")
    sp.add_argument("card"); sp.add_argument("--reason", required=True)
    sp.add_argument("--replaced-by")

    sp = add("root", cmd_root, "mark/unmark a card as a root goal")
    sp.add_argument("card"); sp.add_argument("--unset", action="store_true")
    sp.add_argument("--priority", type=int)

    sp = add("priority", cmd_priority, "set a card's priority (higher first)")
    sp.add_argument("card"); sp.add_argument("priority", type=int)

    sp = add("status", cmd_status, "counts and root progress")
    sp.add_argument("--json", action="store_true")

    sp = add("assemble", cmd_assemble, "write the proved tree as one lake project (end-to-end check)")
    sp.add_argument("card"); sp.add_argument("--out"); sp.add_argument("--build", action="store_true")

    sp = add("dashboard", cmd_dashboard, "serve a live, read-only view of the proof trees")
    sp.add_argument("--host", default="127.0.0.1", help="127.0.0.1 = this machine only; reach it over the tailnet via `tailscale serve`"); sp.add_argument("--port", type=int, default=9000)
    sp.add_argument("--project", action="append", default=[], metavar="DIR",
                    help="also show the project at DIR (repeatable)")
    sp.add_argument("--scan", action="append", default=[], metavar="DIR",
                    help="also show every project directly under DIR, re-read on each request (repeatable)")

    add("sync-mirror", cmd_sync_mirror, "rewrite and rebuild all published modules in the mirror")
    return p


def main(argv=None) -> int:
    args = build_parser().parse_args(argv)
    try:
        return args.fn(args) or 0
    except (GraphError, FileNotFoundError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
