#!/bin/sh
set -eu
cd "$(dirname "$0")"
packages=${1:-".lake/packages"}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
build=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
LEAN_PATH=$build
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH LEAN_NUM_THREADS=1
"$lean" --version
echo "Checking GHZCrossing.lean"
nice -n 15 "$lean" -j1 -DwarningAsError=true -o "$build/GHZCrossing.olean" GHZCrossing.lean
bin=$("$lean" --print-prefix)/bin
nice -n 15 "$bin/leanexport" GHZCrossing -- \
  GHZCross.copies_entropy GHZCross.entropy_bound \
  GHZCross.best_pair GHZCross.unique_maximum \
  GHZCross.crossing_lemma GHZCross.cmi_eq_zero_iff \
  GHZCross.crossing_loss GHZCross.iStar_at_max \
  GHZCross.fair_prob GHZCross.fair_law \
  GHZCross.crossing_symmetry GHZCross.row_symmetry \
  GHZCross.averaged_xy GHZCross.carry_sections \
  GHZCross.aux_transfer GHZCross.reduction \
  GHZCross.copy_equations GHZCross.encoded_symmetry \
  GHZCross.entropy_recode GHZCross.encoded_rows \
  GHZCross.stationary_linear GHZCross.stationary_from_tail \
  GHZCross.auxiliary_from_tail GHZCross.rectangle_copies \
  GHZCross.corners GHZCross.extra_sections \
  GHZCross.extra_row_transfer GHZCross.rectangle_extensions \
  GHZCross.rectangle_columns GHZCross.rectangle_rows \
  GHZCross.R_symmetries GHZCross.invariant_observation \
  GHZCross.S_switch GHZCross.U_swap \
  GHZCross.V_swap GHZCross.P_swap \
  GHZCross.game_aux_formula GHZCross.game_linear_losses \
  GHZCross.column_nonneg GHZCross.game_with_losses \
  GHZCross.game_entropy GHZCross.S_columns \
  GHZCross.qz_law GHZCross.outer_entropy \
  GHZCross.xy_entropies GHZCross.maximizing_crossing \
  GHZCross.maxima_equal GHZCross.crossing_gain \
  GHZCross.iStar_zero_iff > "$build/ghz.export"
nice -n 15 "$bin/leanchecker" --from-export "$build/ghz.export"
