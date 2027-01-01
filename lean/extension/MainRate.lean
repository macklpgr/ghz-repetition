import LossLimit
import Operational

/-! The game and rate statements with the certificate hypotheses discharged. -/
noncomputable section
open scoped Classical Topology
open GHZCross Filter
namespace TaggedGame

local instance (n k : ℕ) : Four (Packet n k) where
  kill x := by
    have hz (v : ZMod 4) : (4 : ℕ) • v = 0 := by
      rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    refine Prod.ext ?_ (Prod.ext (hz x.2.1) (hz x.2.2))
    funext t i
    exact hz (x.1 t i)

theorem entropy (n k : ℕ) : EntropyClaim (Packet n k) :=
  fun _ hp hs ht sec => sectionEntropy hp hs ht sec

/-- Theorem 1. The count inequality also holds at block length zero. -/
theorem repetition :
    (∀ n, value n ^ 551569 ≤ 2 ^ (1003574*n)) ∧
    ∃ ρ : ℝ, Tendsto root atTop (𝓝 ρ) ∧ IsLUB (root '' Set.Ioi 0) ρ ∧
      ρ ≤ (2:ℝ) ^ (-(99564:ℝ)/551569) ∧ (2:ℝ) ^ (-(99564:ℝ)/551569) < 0.882390702 := by
  obtain ⟨ρ,lim,h,u⟩ := limit_of_certificates entropy
  exact ⟨fun n => maximum_bound n (entropy n),ρ,lim,
    (tendsto_nhds_unique rate.1 lim) ▸ rate.2,h,u⟩

theorem success_bound (n : ℕ) :
    success n ≤ (2 : ℝ) ^ (-99564 * (n:ℝ) / 551569) :=
  finite_bound n (entropy n)

theorem with_shared_randomness {n : ℕ} (p : Law (Strategy n)) (hp : Prob p) :
    ∑ s, p s * winChance s ≤ (2 : ℝ) ^ (-99564 * (n:ℝ) / 551569) :=
  (randomized p hp).trans (success_bound n)

#print axioms entropy
#print axioms repetition
#print axioms success_bound
#print axioms with_shared_randomness
end TaggedGame
