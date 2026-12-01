#!/usr/bin/env bash
# usage: build.sh Mod1 Mod2 ...  (builds modules through the global lock, filters noise)
cd /c/lean/mv_r4t
bash /c/lean/palomar-helpers/lean_locked.sh /c/lean/mv_r4t lake build "$@" 2>&1 | grep -v "automatically included\|consider restructuring\|omit .* in theorem\|^Note: This linter\|linter can be disabled\|^  \[\|^  hq$\|^  hF$\|^warning: .*unused\|^⚠" | grep -v "^\s*$" | tee /c/lean/mv_r4t/build.log | head -400
