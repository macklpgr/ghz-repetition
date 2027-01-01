import GameCompletion

/-! The consequence of Proposition 5 for a sequence of laws. The
ambient groups may vary with the index. -/
noncomputable section
open Filter
open scoped Topology
namespace GHZCross

private lemma normalized_losses {j h u v : ℝ}
    (bound : 551569*j + 153109*u + 2200*v ≤ 1003574*h)
    (pos : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u/h ≤ 1003574 - 551569*(j/h) ∧ v/h ≤ 1003574 - 551569*(j/h) := by
  constructor <;> field_simp <;> linarith only [bound,hu,hv]

theorem vanishingLosses {G : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, Four (G n)]
    (p : ∀ n, Law (Pair (G n)))
    (hp : ∀ n, Prob (p n)) (hs : ∀ n, Invariant (p n) switchE)
    (ht : ∀ n, Invariant (p n) Prod.swap) (sec : ∀ n, winningSections (p n))
    (pos : ∀ n, 0 < H (lft (p n)))
    (sharp : Tendsto (fun n => H (p n) / H (lft (p n))) atTop (𝓝 (1003574 / 551569))) :
    Tendsto (fun n => columnMI (p n) / H (lft (p n))) atTop (𝓝 0) ∧
    Tendsto (fun n => iStar (auxiliaryInput (p n)) / H (lft (p n))) atTop (𝓝 0) := by
  have gap : Tendsto (fun n => 1003574 - 551569*(H (p n) / H (lft (p n)))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1003574 : ℝ))).sub (sharp.const_mul 551569)
    norm_num at h
    exact h
  have col (n : ℕ) := column_nonneg (hp n)
  have star (n : ℕ) := (crossing_gain (extra_prob (hp n))).2
  have bound (n : ℕ) := normalized_losses (twoLosses (hp n) (hs n) (ht n) (sec n))
    (pos n) (col n) (star n)
  exact ⟨squeeze_zero (fun n => div_nonneg (col n) (pos n).le) (fun n => (bound n).1) gap,
    squeeze_zero (fun n => div_nonneg (star n) (pos n).le) (fun n => (bound n).2) gap⟩

#print axioms vanishingLosses
end GHZCross
