#!/usr/bin/env bash
# 用法: ./run.sh [轮数，默认 3]          例如 ROUTE=R3 ./run.sh 3 可以强制走某条路线（路线见 ROADMAP2.md）
#       LEAN=1 ./run.sh 2           每轮结束时额外跑 lake build（P2 路线用）
# 依赖: python3 + mpmath；Claude Code CLI (`claude`) 已登录，或者在 .env 里提供 ANTHROPIC_API_KEY。
# .env 查找顺序: $HARNESS_ENV > ./.env > ~/workspace/claude-harness/.env （.env 已被 .gitignore 忽略，不会进仓库）
set -euo pipefail
cd "$(dirname "$0")"
ROUNDS="${1:-3}"

for envf in "${HARNESS_ENV:-}" ./.env "$HOME/workspace/claude-harness/.env"; do
  if [[ -n "$envf" && -f "$envf" ]]; then set -a; source "$envf"; set +a; echo "[run.sh] 已加载 $envf"; break; fi
done
command -v claude >/dev/null || { echo "[run.sh] 找不到 claude CLI（npm i -g @anthropic-ai/claude-code）"; exit 1; }

echo "[run.sh] 起跑前 verify:"; python3 verify.py | tail -1
for ((i=1; i<=ROUNDS; i++)); do
  echo "========== Round $i / $ROUNDS =========="
  out=$(claude -p "$(cat app_spec.txt)

这是第 $i 轮。先读 ROADMAP2.md、PROOF.md、NOTES.md，再按任务书做一轮。${ROUTE:+指定路线 ROUTE=$ROUTE。}" \
        --permission-mode acceptEdits \
        --allowedTools "Read" "Edit" "Write" "Grep" "Glob" "Bash(python3:*)" "Bash(pip install:*)" "Bash(lake build:*)" "Bash(lake env lean:*)" "Bash(pdflatex:*)" "Bash(xelatex:*)" "WebSearch" "WebFetch" 2>&1 | tee "round_$i.log")
  if ! { python3 verify.py && python3 verify_rigorous.py && python3 chain_rigorous.py && { [ ! -f verify12.py ] || python3 verify12.py; } && { [ ! -f rigorous12.py ] || python3 rigorous12.py; } && { [ "${LEAN:-0}" != 1 ] || (cd ../.. && lake build && lake env lean Axioms.lean); }; } > "verify_$i.log" 2>&1; then
    echo "[run.sh] Round $i 之后 verify 失败，停止。见 verify_$i.log"; exit 2
  fi
  grep -q "HARNESS_STOP" <<<"$out" && { echo "[run.sh] harness 主动停止:"; grep HARNESS_STOP <<<"$out"; break; }
done
echo "[run.sh] 结束后 verify:"; python3 verify.py | tail -1
grep '^STATUS' PROOF.md
[ ! -f PROOF12.md ] || grep '^STATUS' PROOF12.md || true
grep '^ROUTE2' ROADMAP2.md
