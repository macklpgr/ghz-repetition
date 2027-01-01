# The GHZ crossing and the two information losses

[GHZCrossing.lean](GHZCrossing.lean) proves the crossing lemma of [the GHZ repetition preprint](https://github.com/macklpgr/ghz-repetition/tree/v1.0.1) for every finite abelian group, including $(\mathbb Z/4\mathbb Z)^m$. It starts with a nonnegative array of real probabilities summing to one. The two prescribed marginals need only be feasible. Existence, uniqueness, equality of the two maximum values and the atomwise identity of the crossed sampling laws all follow in Lean.

The remainder connects the crossing to the encoded copies, the winning rectangle and the two information losses. **The final game inequality is conditional on the remaining entropy rows.** This is a partial formalization of the rate proof.

## What is checked

For a law $\mu$ of $T=(X,Y,Z)$, let $Q=X-Y$, $K=(Q,X-Z)$ and $\Phi(\mu)=2H(T)-H(K)$. On a common key fiber the pair law has mass $\mu(s)\mu(t)/\Pr(K=k(s))$. All other masses are zero, including on zero-mass fibers. The code uses natural logarithms. Multiplying all entropies and information terms by the same positive constant gives the paper's base-two convention.

The proof bounds the entropy of **any** exchangeable same-key coupling by $\Phi$ of its first marginal, using the finite logarithm inequality. Conditional copies attain the bound. Compactness gives a maximizing marginal. If two different pairs attained the maximum, their average would have strictly larger joint entropy and a feasible marginal. This proves uniqueness directly at the pair level.

Crossing preserves pair entropy, exchanges the prescribed $(X,Y)$ laws and fixes the prescribed $(Q,Z)$ law. It follows that the optimum pair in each orientation crosses to the other. For an arbitrary feasible input, the increase in $\Phi$ equals the conditional mutual information $I_*$ of the crossed samples. This proves the loss estimate without assuming that crossing preserves the original rectangle law.

All names below belong to `GHZCross`.

| Manuscript step | Checked declarations |
| --- | --- |
| Conditional product, joint entropy bound, uniqueness | `copies_entropy`, `entropy_bound`, `best_pair`, `unique_maximum` |
| Crossing lemma from one feasible input | `crossing_lemma`, `maximizing_crossing` |
| Exact gain, conditional independence and loss | `crossing_gain`, `iStar_zero_iff`, `crossing_loss`, `iStar_at_max` |
| Joint law with a fair coin, all finite observations | `fair_prob`, `fair_law`, `crossing_symmetry` |
| Stationary substitution $(x,y,z,d)\mapsto(-y,-x,z+d,-d)$ | `encoded_symmetry` |
| Sections in each orientation and averaged marginal equality | `carry_sections`, `averaged_xy` |
| Transfer of $\mathcal A$ with factor 275 | `aux_transfer` |
| Copy entropies of $U,V,S,G,P,R$ | `copy_equations`, `rectangle_copies`, `rectangle_extensions` |
| Four corners and section supports of the substituted triple | `corners`, `extra_sections` |
| Swaps at $S,G,U,V,P$ and all four maps at $R$ | `S_columns`, `S_switch`, `rectangle_rows`, `rectangle_columns`, `U_swap`, `V_swap`, `P_swap`, `R_symmetries` |
| Exact auxiliary row on the rectangle | `qz_law`, `outer_entropy`, `xy_entropies`, `game_aux_formula` |
| Conditional entropy inequality retaining both losses | `game_with_losses`, `game_entropy` |

For example, the last $R$ symmetry changes $e$ to $c-b-e$ by exchanging columns only in the second draw. The code checks the distinction between preserving key equality for a simultaneous change of both draws and fixing the key pointwise for a change of only one draw.

## The remaining hypotheses

This supplement extends the two Lean files described in the v1.0.1 manuscript. The code comments refer to v1.0.0 because the two ledgers and `Linear.lean` are byte-for-byte unchanged between the tags. The row numbers refer to the [stationary](https://github.com/macklpgr/ghz-repetition/blob/v1.0.1/check/stationary.ledger) and [game](https://github.com/macklpgr/ghz-repetition/blob/v1.0.1/check/game.ledger) ledgers, counting from one after each header. Variable numbers follow [Linear.lean](https://github.com/macklpgr/ghz-repetition/blob/v1.0.1/lean/Linear.lean).

- `observations` fixes stationary classes 0 through 12 as concrete averaged entropies. Lean derives the first two rows. `StationaryRows` requires witnesses for the remaining classes satisfying the 41 inequalities of `Tail`, rows 3 through 43. This includes the three-letter inequality at row 18.
- `gameVars` fixes game classes 0 through 8, 94, 107, 108 and 109. The copy identities supply rows 1 through 4. Row 77 is the auxiliary expression and row 78 is $I(b;c)$. Lean identifies these expressions from the sampled laws. The 87 other inequalities, rows 5 through 76 and 79 through 93, appear explicitly in `GameOther`. Witnesses for their remaining class values are required.
- The weighted sums are proved with the listed integer multipliers. With these hypotheses and the two generating permutations and section conditions on the input pair law, `game_with_losses` proves

$$
551569H(a,b)+153109I(b;c)+2200I_*(a+c,a,-a-b-d)\le1003574H(a).
$$

The formalization does not certify the full subgroup-closure and orbit enumeration, derive the residual witnesses, or perform the tagged-product argument taking the entropy inequality back to the repeated-game rate. It does not cover infinite ambient groups.

## Replay

Use Lean 4.37.1 and a built mathlib package tree at revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, including dependencies. Run from this directory.

```sh
./replay.sh /absolute/path/to/.lake/packages
```

Set `LEAN_BIN` to an absolute path if Lean is installed outside the standard elan toolchain directory. The script uses one Lean worker at reduced priority and treats warnings as errors. It exports 49 declarations and rechecks them with the default kernel. It makes no downloads. No other local proof files are needed.

[Recorded check](audit.txt) · [Lean source](GHZCrossing.lean) · [MIT license](LICENSE)

The source SHA-256 is `008aa5473dfd7f153a9b2aff9ca95ab4e7552fe08e327e0b5746dec0ed7144d2`. OpenAI Codex developed the proofs under Mack Grenfell's direction. The row data and multipliers are adapted from Mack Grenfell's GHZ repetition code under the included license. No human mathematical review or peer review is claimed.

[Replay transcript](audit.txt)
