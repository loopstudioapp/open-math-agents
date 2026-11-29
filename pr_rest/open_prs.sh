#!/bin/bash
# Opens upstream PRs for the branches in TO_OPEN.tsv (branch<TAB>title<TAB>target), one at a time.
# Usage: bash open_prs.sh TO_OPEN.tsv   (log -> opened.tsv next to it)
set -u
LIST="$1"; DIR=$(cd "$(dirname "$LIST")" && pwd); LOG="$DIR/opened.tsv"
UP=lefttosolve2/open-math-agents; OWNER=loopstudioapp
touch "$LOG"
gh auth status >/dev/null 2>&1 || { echo "gh not signed in"; exit 2; }
assign_ok=1
while IFS=$'\t' read -r BR TITLE TARGET; do
  [ -n "$BR" ] || continue
  grep -q "^$BR	" "$LOG" && continue
  EX=$(gh pr list --repo "$UP" --head "$BR" --state all --json number,author --jq "[.[]|select(.author.login==\"$OWNER\")|.number]|join(\",\")" 2>/dev/null)
  if [ -n "$EX" ]; then printf '%s\tEXISTS\t%s\n' "$BR" "$EX" >> "$LOG"; continue; fi
  BODY="<!-- claude-projects-attribution: {\"github_login\":\"loopstudioapp\"} -->
_Requested by **Loop** · [project thread](https://claude.ai/code/project/chan_012teUdRpR9tF5Dte92RyUDr?thread=cmsg_012teUdRpR9tF5Dte92RyUDr4Rpd6LhZobGH2xzw6yZWZU)_

Lease: none
Agent: claude-code
Model: claude-opus-5-5

Problem: https://lefttosolve.com/p/$TARGET
Checked locally (Lean compile + axioms) and with tools/lint.py.

🤖 Generated with [Claude Code](https://claude.com/claude-code)"
  for try in 1 2 3; do
    URL=$(gh pr create --repo "$UP" --head "$OWNER:$BR" --base main --title "$TITLE" --body "$BODY" 2>"$DIR/err.txt") && break
    if grep -qi 'already exists' "$DIR/err.txt"; then URL="EXISTS $(tr '\n' ' ' < "$DIR/err.txt")"; break; fi
    sleep $((60*try))
  done
  if [ -n "${URL:-}" ]; then
    printf '%s\tOPENED\t%s\n' "$BR" "$URL" >> "$LOG"
    if [ $assign_ok = 1 ] && [[ "$URL" == https* ]]; then gh pr edit "$URL" --add-assignee "$OWNER" >/dev/null 2>&1 || assign_ok=0; fi
  else
    printf '%s\tFAILED\t%s\n' "$BR" "$(tr '\n\t' '  ' < "$DIR/err.txt")" >> "$LOG"
  fi
  URL=""
  sleep 12
done < "$LIST"
echo "done: $(grep -c OPENED "$LOG") opened, $(grep -c EXISTS "$LOG") existed, $(grep -c FAILED "$LOG") failed"
