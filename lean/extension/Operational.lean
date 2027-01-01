import RepetitionRate

/-! The operational probability, shared randomness and the supremum formula. -/
noncomputable section
open scoped Classical Topology
open Finset GHZCross Filter
namespace TaggedGame

variable {n : ℕ}

def winChance (s : Strategy n) : ℝ :=
  ∑ _z ∈ won s, (Fintype.card (Pair (Bits n)) : ℝ)⁻¹

lemma trials (n : ℕ) : Fintype.card (Pair (Bits n)) = 4 ^ n := by
  simp only [Pair,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← mul_pow]
  norm_num

lemma probability (s : Strategy n) :
    winChance s = (won s).card / (4 ^ n : ℝ) := by
  rw [winChance,trials,sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]

lemma at_most_one (n : ℕ) : success n ≤ 1 := by
  obtain ⟨s,hs⟩ := maximum n
  have a := card_le_univ (won s)
  rw [trials] at a
  rw [success,hs,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast a

lemma optimum (n : ℕ) : IsGreatest (Set.range (@winChance n)) (success n) := by
  constructor
  · obtain ⟨s,hs⟩ := maximum n
    exact ⟨s,by rw [probability,success,hs]⟩
  · rintro _ ⟨s,rfl⟩
    rw [probability,success]
    exact div_le_div_of_nonneg_right (by exact_mod_cast below s) (by positivity)

/-- A question-independent mixture on the finite set of local strategies. -/
theorem randomized (p : Law (Strategy n)) (hp : Prob p) :
    ∑ s, p s * winChance s ≤ success n := by
  calc
    _ ≤ ∑ s, p s * success n := sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left ((optimum n).2 (Set.mem_range_self s)) (hp.1 s)
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

lemma bounded : BddBelow (Set.range fun n : ℕ => cost n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (success_pos n).le (at_most_one n)))
    (by positivity)

/-- The rate exists and is the supremum over strictly positive block lengths. -/
theorem rate :
    Tendsto root atTop (𝓝 (Real.exp (-subadd.lim))) ∧
    IsLUB (root '' Set.Ioi 0) (Real.exp (-subadd.lim)) := by
  have lim : Tendsto root atTop (𝓝 (Real.exp (-subadd.lim))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp
      (subadd.tendsto_lim bounded).neg).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,root,Real.rpow_def_of_pos (success_pos n),cost,
      neg_mul,neg_neg,div_eq_mul_inv]
  refine ⟨lim,?_,?_⟩
  · rintro _ ⟨n,hn,rfl⟩
    have h := neg_le_neg (subadd.lim_le_div bounded (ne_of_gt (show 0 < n from hn)))
    rw [root,Real.rpow_def_of_pos (success_pos n),Real.exp_le_exp]
    simpa only [cost,div_eq_mul_inv,neg_mul,neg_neg] using h
  · intro u hu
    apply le_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact hu ⟨n,hn,rfl⟩

lemma finite_bound (n : ℕ) (ent : ∀ k, EntropyClaim (Packet n k)) :
    success n ≤ (2 : ℝ) ^ (-99564 * (n:ℝ) / 551569) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.log_le_iff_le_exp (success_pos n)]
  have f := exponent n ent
  unfold cost at f
  linarith only [f]

#print axioms optimum
#print axioms randomized
#print axioms rate
#print axioms finite_bound
end TaggedGame
