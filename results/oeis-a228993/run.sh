#!/usr/bin/env bash
# Usage: ./run.sh [rounds, default 3]    e.g., ROUTE=R3 ./run.sh 3 to force a specific route (see ROADMAP2.md)
#        LEAN=1 ./run.sh 2               also run lake build at the end of each round (for Route P2)
# Deps:  python3 + mpmath; Claude Code CLI (`claude`) logged in, or ANTHROPIC_API_KEY in .env.
# .env search order: $HARNESS_ENV > ./.env > ~/workspace/claude-harness/.env (.env is gitignored)
set -euo pipefail
cd "$(dirname "$0")"
ROUNDS="${1:-3}"

for envf in "${HARNESS_ENV:-}" ./.env "$HOME/workspace/claude-harness/.env"; do
  if [[ -n "$envf" && -f "$envf" ]]; then set -a; source "$envf"; set +a; echo "[run.sh] Loaded $envf"; break; fi
done
command -v claude >/dev/null || { echo "[run.sh] claude CLI not found (npm i -g @anthropic-ai/claude-code)"; exit 1; }

echo "[run.sh] Pre-run verify:"; python3 verify.py | tail -1
for ((i=1; i<=ROUNDS; i++)); do
  echo "========== Round $i / $ROUNDS =========="
  out=$(claude -p "$(cat app_spec.txt)

This is Round $i. Read ROADMAP2.md, PROOF.md, and NOTES.md first, then execute one round per the task specification.${ROUTE:+ Assigned route: ROUTE=$ROUTE.}" \
        --permission-mode acceptEdits \
        --allowedTools "Read" "Edit" "Write" "Grep" "Glob" "Bash(python3:*)" "Bash(pip install:*)" "Bash(lake build:*)" "Bash(lake env lean:*)" "Bash(pdflatex:*)" "Bash(xelatex:*)" "WebSearch" "WebFetch" 2>&1 | tee "round_$i.log")
  if ! { python3 verify.py && python3 verify_rigorous.py && python3 chain_rigorous.py && { [ ! -f verify12.py ] || python3 verify12.py; } && { [ ! -f rigorous12.py ] || python3 rigorous12.py; } && { [ "${LEAN:-0}" != 1 ] || (cd ../.. && lake build && lake env lean Axioms.lean); }; } > "verify_$i.log" 2>&1; then
    echo "[run.sh] Verification failed after Round $i; stopping. See verify_$i.log"; exit 2
  fi
  grep -q "HARNESS_STOP" <<<"$out" && { echo "[run.sh] Harness stopped:"; grep HARNESS_STOP <<<"$out"; break; }
done
echo "[run.sh] Post-run verify:"; python3 verify.py | tail -1
grep '^STATUS' PROOF.md
[ ! -f PROOF12.md ] || grep '^STATUS' PROOF12.md || true
grep '^ROUTE2' ROADMAP2.md
