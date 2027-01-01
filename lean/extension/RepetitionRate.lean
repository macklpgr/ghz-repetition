import TaggedGame
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open scoped Classical Topology
open Finset GHZCross Filter
namespace TaggedGame
variable {n m : ℕ}

lemma maximum (n : ℕ) : ∃ s : Strategy n, value n = (won s).card := by
  obtain ⟨s,_,e⟩ := exists_mem_eq_sup univ (univ_nonempty : (univ : Finset (Strategy n)).Nonempty)
    (fun s => (won s).card)
  exact ⟨s,e⟩

lemma below (s : Strategy n) : (won s).card ≤ value n :=
  le_sup (f:=fun s : Strategy n => (won s).card) (mem_univ s)

lemma positive (n : ℕ) : 0 < value n := by
  let s : Strategy n := fun _ _ _ => false
  apply lt_of_lt_of_le _ (below s)
  exact card_pos.mpr ⟨(fun _ => false,fun _ => false),mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩

def left (x : Bits (m+n)) : Bits m := fun i => x (Fin.castAdd n i)
def right (x : Bits (m+n)) : Bits n := fun i => x (Fin.natAdd m i)
def combine (s : Strategy m) (t : Strategy n) : Strategy (m+n) :=
  fun j x => Fin.append (s j (left x)) (t j (right x))

@[simp] lemma split_left (x : Bits m) (y : Bits n) :
    left (m:=m) (n:=n) (Fin.append x y) = x := funext (Fin.append_left x y)
@[simp] lemma split_right (x : Bits m) (y : Bits n) :
    right (m:=m) (n:=n) (Fin.append x y) = y := funext (Fin.append_right x y)

def glue (p : Pair (Bits m) × Pair (Bits n)) : Pair (Bits (m+n)) :=
  (Fin.append p.1.1 p.2.1,Fin.append p.1.2 p.2.2)

lemma glue_inj : Function.Injective (glue (m:=m) (n:=n)) := by
  let extract (z : Pair (Bits (m+n))) : Pair (Bits m) × Pair (Bits n) :=
    ((left z.1,left z.2),(right z.1,right z.2))
  have h : Function.LeftInverse extract (glue (m:=m) (n:=n)) := by
    intro x
    simp [extract,glue]
  exact h.injective

lemma win_combine (s : Strategy m) (t : Strategy n)
    (u v : Bits m) (x y : Bits n) (h : Wins s u v) (g : Wins t x y) :
    Wins (combine s t) (Fin.append u x) (Fin.append v y) := by
  have a : left (m:=m) (n:=n) (challenge (Fin.append u x) (Fin.append v y)) =
      challenge u v := by funext i; simp [left,challenge]
  have b : right (m:=m) (n:=n) (challenge (Fin.append u x) (Fin.append v y)) =
      challenge x y := by funext i; simp [right,challenge]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [combine, Fin.append_left,split_left,a] using h j
  · simpa only [combine, Fin.append_right,split_right,b] using g j

lemma product (m n : ℕ) : value m * value n ≤ value (m+n) := by
  obtain ⟨s,hs⟩ := maximum m
  obtain ⟨t,ht⟩ := maximum n
  have sub : ((won s) ×ˢ (won t)).image glue ⊆ won (combine s t) := by
    intro p hp
    obtain ⟨⟨⟨u,v⟩,⟨x,y⟩⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_univ _,win_combine s t u v x y (mem_filter.mp a).2
      (mem_filter.mp b).2⟩
  rw [hs,ht,← card_product,← card_image_of_injective _ glue_inj]
  exact (card_le_card sub).trans (below _)

def success (n : ℕ) : ℝ := (value n : ℝ) / 4 ^ n
def cost (n : ℕ) := -Real.log (success n)
def root (n : ℕ) := success n ^ (n : ℝ)⁻¹
def cap : ℝ := (2:ℝ) ^ (-(99564:ℝ)/551569)

theorem success_pos (n : ℕ) : 0 < success n :=
  div_pos (by exact_mod_cast positive n) (by positivity)

lemma subadd : Subadditive cost := by
  intro i j
  unfold cost
  have s := success_pos i
  have t := success_pos j
  rw [← neg_add,← Real.log_mul s.ne' t.ne',neg_le_neg_iff]
  apply Real.log_le_log (mul_pos s t)
  rw [success,success,success,div_mul_div_comm,pow_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast product i j) (by positivity)

lemma small : cap < 0.882390702 := by
  rw [cap,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have h : 0.1251203491 < Real.log 2 * (99564/551569) := by
    linarith only [Real.log_two_gt_d9]
  rw [neg_div,mul_neg,Real.exp_neg,inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  apply lt_trans _ (Real.exp_lt_exp.mpr h)
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1251203491) 7)
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma exponent (n : ℕ) (ent : ∀ k, EntropyClaim (Packet n k)) :
    n * (Real.log 2 * (99564/551569)) ≤ cost n := by
  obtain ⟨s,hs⟩ := maximum n
  have f := log_wins s (hs ▸ positive n) ent
  have p : 0 < (value n : ℝ) := by exact_mod_cast positive n
  rw [cost,success,Real.log_div p.ne' (by positivity),Real.log_pow,hs,
      show Real.log 4 = 2 * Real.log 2 by
        convert Real.log_pow (2:ℝ) 2 using 1; norm_num]
  linarith only [f]

theorem limit_of_certificates (ent : ∀ n k, EntropyClaim (Packet n k)) :
    ∃ ρ : ℝ, Tendsto root atTop (𝓝 ρ) ∧ ρ ≤ cap ∧ cap < 0.882390702 := by
  have hb : BddBelow (Set.range fun n : ℕ => cost n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (le_trans (by have := Real.log_two_gt_d9; positivity)
      (exponent n (ent n))) (by positivity)
  have lim := subadd.tendsto_lim hb
  have bound : Real.log 2 * (99564/551569) ≤ subadd.lim := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
      (by rw [mul_comm];exact exponent n (ent n))
  refine ⟨Real.exp (-subadd.lim),?_,?_,small⟩
  · refine (Real.continuous_exp.continuousAt.tendsto.comp lim.neg).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,root,Real.rpow_def_of_pos (success_pos n),cost,
      neg_mul,neg_neg,div_eq_mul_inv]
  · rw [cap,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),neg_div,mul_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg bound)

def GameRows (G : Type) [Fintype G] [AddCommGroup G] :=
  ∀ p : Law (Pair G), Prob p → Invariant p switchE → Invariant p Prod.swap →
    winningSections p → ∃ w, GameOther (gameVars p w)

theorem from_rows
    (stationary : ∀ n k, StationaryRows (Packet n k))
    (game : ∀ n k, GameRows (Packet n k)) :
    (∀ n, value n ^ 551569 ≤ 2 ^ (1003574*n)) ∧
    ∃ ρ : ℝ, Tendsto root atTop (𝓝 ρ) ∧ ρ ≤ cap ∧ cap < 0.882390702 := by
  have ent (n k : ℕ) : EntropyClaim (Packet n k) := fun p hp hs ht sec =>
    game_entropy hp hs ht sec (stationary n k) (game n k p hp hs ht sec)
  exact ⟨fun n => maximum_bound n (ent n),limit_of_certificates ent⟩

#print axioms from_rows
#print axioms product
#print axioms small
#print axioms limit_of_certificates
end TaggedGame
