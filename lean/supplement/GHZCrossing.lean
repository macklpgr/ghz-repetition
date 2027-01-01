import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Entropy-preserving crossing in repeated GHZ

This development covers the crossing and the optimizing law, the
orientation symmetry, the encoded conditional copies, and the application
of the auxiliary inequality to the sampled rectangle. The final entropy
inequality with both losses takes the remaining stationary and game rows
as explicit hypotheses.

All probability distributions are nonnegative arrays with total mass one.
Natural logarithms rescale the entropy expressions by a common factor.
-/

/-!
Finite probability laws, conditional copies, and the maximum entropy of
a symmetric coupling supported on pairs with equal key. Logs are natural.
-/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {Ω K Γ : Type} [Fintype Ω] [Fintype K]

abbrev Law (Ω : Type) := Ω → ℝ
abbrev Pair (Ω : Type) := Ω × Ω
def Prob (p : Law Ω) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def H (p : Law Ω) := ∑ x, Real.negMulLog (p x)

def push (p : Law Ω) (f : Ω → Γ) : Law Γ :=
  fun y => ∑ x, if f x = y then p x else 0

def first (p : Law (Pair Ω)) : Law Ω := fun x => ∑ y, p (x,y)

def phi (k : Ω → K) (μ : Law Ω) := 2 * H μ - H (push μ k)

/-- Draw the key once and then draw independently inside its fiber.
On a fiber of mass zero this formula assigns zero to every pair. -/
def copies (k : Ω → K) (μ : Law Ω) : Law (Pair Ω) :=
  fun z => if k z.2 = k z.1 then μ z.1 * μ z.2 / push μ k (k z.1) else 0

structure Coupling (k : Ω → K) (p : Law (Pair Ω)) : Prop where
  prob : Prob p
  swap : ∀ x y, p (x,y) = p (y,x)
  supp : ∀ x y, k x ≠ k y → p (x,y) = 0

omit [Fintype K] in
lemma push_ge {μ : Law Ω} (h : Prob μ) (k : Ω → K) (x : Ω) : μ x ≤ push μ k (k x) := by
  let f (z : Ω) := if k z = k x then μ z else 0
  have hn : ∀ z ∈ univ, 0 ≤ f z := by
    intro z _
    unfold f
    split
    · exact h.1 z
    · exact le_rfl
  simpa [f,push] using single_le_sum hn (mem_univ x)

lemma push_expect (μ : Law Ω) (k : Ω → K) (g : K → ℝ) :
    ∑ y, push μ k y * g y = ∑ x, μ x * g (k x) := by
  unfold push
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

lemma first_expect (p : Law (Pair Ω)) (g : Ω → ℝ) :
    ∑ z, p z * g z.1 = ∑ x, first p x * g x := by
  rw [Fintype.sum_prod_type]
  simp only [first,sum_mul]

omit [Fintype K] in
lemma second_expect {p : Law (Pair Ω)} {k : Ω → K} (h : Coupling k p) (g : Ω → ℝ) :
    ∑ z, p z * g z.2 = ∑ x, first p x * g x := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [first,sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h.swap y x]

omit [Fintype K] in
lemma first_prob {k : Ω → K} {p : Law (Pair Ω)} (h : Coupling k p) : Prob (first p) := by
  refine ⟨fun x => sum_nonneg fun y _ => h.prob.1 (x,y), ?_⟩
  simpa only [first,Fintype.sum_prod_type] using h.prob.2

omit [Fintype K] in
lemma copies_first (k : Ω → K) {μ : Law Ω} (h : Prob μ) : first (copies k μ) = μ := by
  funext x
  rcases (h.1 x).eq_or_lt with hz|hp
  · simp [first,copies,← hz]
  have pos := hp.trans_le (push_ge h k x)
  calc
    _ = μ x * push μ k (k x) / push μ k (k x) := by
      unfold first copies push
      rw [mul_sum, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro y _
      by_cases hy : k y = k x <;> simp [hy,div_eq_mul_inv]
    _ = μ x := mul_div_cancel_right₀ _ pos.ne'

omit [Fintype K] in
lemma copies_coupling (k : Ω → K) {μ : Law Ω} (h : Prob μ) : Coupling k (copies k μ) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨x,y⟩
    unfold copies
    split
    · exact div_nonneg (mul_nonneg (h.1 _) (h.1 _)) ((h.1 _).trans (push_ge h k _))
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    change ∑ x, first (copies k μ) x = 1
    rw [copies_first k h]
    exact h.2
  · intro x y
    by_cases hk : k x = k y
    · simp [copies,hk,mul_comm]
    · simp [copies,hk,Ne.symm hk]
  · intro x y hk
    simp [copies,Ne.symm hk]

omit [Fintype K] in
private lemma log_copies {k : Ω → K} {p : Law (Pair Ω)} (h : Coupling k p)
    (x y : Ω) (pos : 0 < p (x,y)) :
    0 < copies k (first p) (x,y) ∧
    Real.log (copies k (first p) (x,y)) =
      Real.log (first p x) + Real.log (first p y) - Real.log (push (first p) k (k x)) := by
  have eq : k y = k x := by
    by_contra hn
    exact pos.ne' (h.supp x y (Ne.symm hn))
  have px : 0 < first p x := pos.trans_le
    (single_le_sum (f := fun z => p (x,z)) (fun z _ => h.prob.1 _) (mem_univ y))
  have py : 0 < first p y := by
    rw [h.swap] at pos
    exact pos.trans_le
      (single_le_sum (f := fun z => p (y,z)) (fun z _ => h.prob.1 _) (mem_univ x))
  have pk := px.trans_le (push_ge (first_prob h) k x)
  simp only [copies,ite_eq_left eq]
  exact ⟨div_pos (mul_pos px py) pk, by
    rw [Real.log_div (mul_pos px py).ne' pk.ne',Real.log_mul px.ne' py.ne']⟩

private lemma cross_entropy {k : Ω → K} {p : Law (Pair Ω)} (h : Coupling k p) :
    ∑ z, -(p z * Real.log (copies k (first p) z)) = phi k (first p) := by
  calc
    _ = ∑ z, (-(p z * Real.log (first p z.1)) - p z * Real.log (first p z.2) +
              p z * Real.log (push (first p) k (k z.1))) := by
      apply sum_congr rfl
      rintro ⟨x,y⟩ _
      rcases (h.prob.1 (x,y)).eq_or_lt with hz|hp
      · simp only [← hz, zero_mul, neg_zero, sub_zero, add_zero]
      rw [(log_copies h x y hp).2]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
        first_expect p (fun x => Real.log (first p x)),
        second_expect h (fun x => Real.log (first p x)),
        first_expect p (fun x => Real.log (push (first p) k (k x))),
        ← push_expect (first p) k (fun y => Real.log (push (first p) k y))]
      simp only [phi,H,Real.negMulLog_eq_neg,sum_neg_distrib]
      ring

/-- The entropy of the conditional sampling law is exactly 2H(T) - H(K). -/
theorem copies_entropy (k : Ω → K) {μ : Law Ω} (h : Prob μ) :
    H (copies k μ) = phi k μ := by
  have e := cross_entropy (copies_coupling k h)
  rw [copies_first k h] at e
  simpa only [H,Real.negMulLog_eq_neg] using e

/-- Finite Gibbs inequality applied to the conditional product of the
marginals. The support implication is proved above, even with zero atoms. -/
theorem entropy_bound {k : Ω → K} {p : Law (Pair Ω)} (h : Coupling k p) :
    H p ≤ phi k (first p) := by
  let q := copies k (first p)
  have hq : Prob q := (copies_coupling k (first_prob h)).prob
  calc
    _ ≤ ∑ z, (-(p z * Real.log (q z)) + (q z - p z)) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      rcases (h.prob.1 (x,y)).eq_or_lt with hz|hp
      · simpa only [← hz,Real.negMulLog_zero,zero_mul,neg_zero,zero_add,sub_zero]
          using hq.1 (x,y)
      have pq : 0 < q (x,y) := (log_copies h x y hp).1
      have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos pq hp)) hp.le
      rw [Real.log_div pq.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at g
      rw [Real.negMulLog_eq_neg]
      linarith only [g]
    _ = phi k (first p) := by
      rw [sum_add_distrib,sum_sub_distrib,hq.2,h.prob.2,sub_self,add_zero]
      exact cross_entropy h

end GHZCross
end

/-! Compactness gives a marginal maximizer. For uniqueness and the equality
case we apply strict concavity of joint entropy on pairs, which avoids
assuming strict concavity of a difference of entropies. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {Ω Γ K : Type} [Fintype Ω] [Fintype K]

def blend (p q : Law Ω) : Law Ω := (1/2:ℝ) • p + (1/2:ℝ) • q
omit [Fintype Ω] in
@[simp] lemma blend_apply (p q : Law Ω) (x : Ω) :
    blend p q x = 1/2*p x + 1/2*q x := rfl

lemma blend_prob {p q : Law Ω} (hp : Prob p) (hq : Prob q) : Prob (blend p q) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hp.1 x))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hq.1 x))
  simp only [blend_apply,sum_add_distrib,← mul_sum,hp.2,hq.2]
  norm_num

lemma compact_prob : IsCompact {p : Law Ω | Prob p} := by
  have eq : {p : Law Ω | Prob p} = Set.Icc (0 : Law Ω) 1 ∩ {p | ∑ x, p x = 1} := by
    ext p
    constructor
    · intro hp
      change Prob p at hp
      refine ⟨⟨hp.1,?_⟩,hp.2⟩
      intro x
      exact (single_le_sum (f := p) (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2
    exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ (fun x _ => continuous_apply x)) continuous_const)

theorem entropy_strict {p q : Law Ω} (hp : Prob p) (hq : Prob q) (ne : p ≠ q) :
    1/2*H p + 1/2*H q < H (blend p q) := by
  unfold H
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_lt_sum
  · intro x _
    exact Real.concaveOn_negMulLog.2 (hp.1 x) (hq.1 x)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  exact ⟨x,mem_univ _,Real.strictConcaveOn_negMulLog.2 (hp.1 x) (hq.1 x) hx
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)⟩

omit [Fintype K] in
lemma blend_coupling {k : Ω → K} {p q : Law (Pair Ω)}
    (hp : Coupling k p) (hq : Coupling k q) : Coupling k (blend p q) := by
  refine ⟨blend_prob hp.prob hq.prob,?_,?_⟩
  · intro x y
    rw [blend_apply,blend_apply,hp.swap x y,hq.swap x y]
  · intro x y hn
    simp [hp.supp x y hn,hq.supp x y hn]

lemma first_blend (p q : Law (Pair Ω)) : first (blend p q) = blend (first p) (first q) := by
  ext x
  simp only [first,blend_apply,sum_add_distrib,mul_sum]

lemma push_blend (p q : Law Ω) (f : Ω → Γ) :
    push (blend p q) f = blend (push p f) (push q f) := by
  funext y
  simp only [push,blend_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = y <;> simp [h]

lemma continuous_push (f : Ω → Γ) : Continuous fun p : Law Ω => push p f := by
  apply continuous_pi
  intro y
  apply continuous_finsetSum
  intro i _
  by_cases h : f i = y
  · simp only [ite_eq_left h]
    exact continuous_apply _
  simp only [ite_eq_right h]
  exact continuous_const

lemma continuous_H : Continuous (H (Ω := Ω)) :=
  continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

lemma continuous_phi (k : Ω → K) : Continuous (phi k) :=
  (continuous_const.mul continuous_H).sub (continuous_H.comp (continuous_push k))

/-- The two prescribed marginals. -/
def Feasible (f g : Ω → Γ) (a b : Law Γ) (μ : Law Ω) : Prop :=
  Prob μ ∧ push μ f = a ∧ push μ g = b

/-- A maximizing distribution, with no uniqueness assumption. -/
def Best (k : Ω → K) (f g : Ω → Γ) (a b : Law Γ) (μ : Law Ω) : Prop :=
  Feasible f g a b μ ∧ ∀ ν, Feasible f g a b ν → phi k ν ≤ phi k μ

variable {f g : Ω → Γ} {a b : Law Γ} {μ ν : Law Ω}

lemma blend_feasible (hm : Feasible f g a b μ) (hn : Feasible f g a b ν) :
    Feasible f g a b (blend μ ν) := by
  refine ⟨blend_prob hm.1 hn.1,?_,?_⟩
  · rw [push_blend,hm.2.1,hn.2.1]
    funext y
    rw [blend_apply]; ring
  · rw [push_blend,hm.2.2,hn.2.2]
    funext y
    rw [blend_apply]; ring

theorem best_exists (k : Ω → K) (hm : Feasible f g a b μ) :
    ∃ ν, Best k f g a b ν := by
  have hc : IsCompact {p | Feasible f g a b p} :=
    compact_prob.inter_right
      ((isClosed_eq (continuous_push f) (continuous_const (y := a))).inter
        (isClosed_eq (continuous_push g) (continuous_const (y := b))))
  obtain ⟨p,hp,h⟩ := hc.exists_isMaxOn ⟨μ,hm⟩ (continuous_phi k).continuousOn
  exact ⟨p,hp,fun _ hv => h hv⟩

/-- The conditional copies of a maximizing marginal uniquely maximize joint
entropy over all exchangeable same-key couplings satisfying the constraints. -/
theorem best_pair {k : Ω → K} (hm : Best k f g a b μ) {p : Law (Pair Ω)}
    (hp : Coupling k p) (hf : Feasible f g a b (first p))
    (hval : phi k μ ≤ H p) : p = copies k μ := by
  by_contra ne
  have hq := copies_coupling k hm.1.1
  have strict := entropy_strict hp.prob hq.prob ne
  rw [copies_entropy k hm.1.1] at strict
  have upper := entropy_bound (blend_coupling hp hq)
  rw [first_blend,copies_first k hm.1.1] at upper
  linarith only [strict,upper,hval,hm.2 _ (blend_feasible hf hm.1)]

theorem best_unique {k : Ω → K} (hm : Best k f g a b μ) (hn : Best k f g a b ν) : ν = μ := by
  have eq := best_pair hm (copies_coupling k hn.1.1)
    (by rw [copies_first k hn.1.1]; exact hn.1)
    (by rw [copies_entropy k hn.1.1]; exact hn.2 _ hm.1)
  have e := congrArg first eq
  rwa [copies_first k hn.1.1,copies_first k hm.1.1] at e

theorem unique_maximum (k : Ω → K) (hm : Feasible f g a b μ) :
    ∃! ν, Best k f g a b ν := by
  obtain ⟨p,hp⟩ := best_exists k hm
  exact ⟨p,hp,fun _ hq => best_unique hp hq⟩

end GHZCross
end

/-!
The GHZ crossing acts on a pair of triples by negating and interchanging
the first two entries of each triple and exchanging the two last entries.
The transformation is defined everywhere, including zero-probability pairs.
-/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

abbrev Triple (G : Type) := G × G × G
variable {G : Type} [AddCommGroup G]

def xy (s : Triple G) : Pair G := (s.1, s.2.1)
def qz (s : Triple G) : Pair G := (s.1 - s.2.1, s.2.2)
def key (s : Triple G) : Pair G := (s.1 - s.2.1, s.1 - s.2.2)
def turn (a : Pair G) : Pair G := (-a.2,-a.1)
def flipLaw (a : Law (Pair G)) : Law (Pair G) := fun z => a (turn z)
def cross (z : Pair (Triple G)) : Pair (Triple G) :=
  ((-z.1.2.1,-z.1.1,z.2.2.2), (-z.2.2.1,-z.2.1,z.1.2.2))

@[simp] lemma turn_turn (z : Pair G) : turn (turn z) = z := by simp [turn]
@[simp] lemma flip_flip (a : Law (Pair G)) : flipLaw (flipLaw a) = a := by
  funext z; simp [flipLaw]
@[simp] lemma cross_cross (z : Pair (Triple G)) : cross (cross z) = z := by simp [cross]

def crossEquiv : Equiv.Perm (Pair (Triple G)) := ⟨cross,cross,cross_cross,cross_cross⟩

lemma cross_key {s t : Triple G} (h : key s = key t) :
    key (cross (s,t)).1 = key (cross (s,t)).2 := by
  rcases s with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [key,cross,Prod.mk.injEq,neg_sub_neg] at *
  refine ⟨h.1,?_⟩
  calc
    -y-c = (x-y) - (x-z) - z - c := by abel
    _ = (a-b) - (a-c) - z - c := by rw [h.1,h.2]
    _ = -b-z := by abel

lemma cross_qz {s t : Triple G} (h : key s = key t) :
    qz (cross (s,t)).1 = qz t := by
  simp only [key,qz,cross,Prod.mk.injEq,neg_sub_neg] at *
  exact ⟨h.1,trivial⟩

def crossed (p : Law (Pair (Triple G))) : Law (Pair (Triple G)) := fun z => p (cross z)

@[simp] lemma crossed_crossed (p : Law (Pair (Triple G))) : crossed (crossed p) = p := by
  funext z
  simp only [crossed,cross_cross]

variable [Fintype G] {p : Law (Pair (Triple G))} {Γ : Type}

lemma crossed_entropy (p : Law (Pair (Triple G))) : H (crossed p) = H p :=
  Equiv.sum_comp crossEquiv (fun z => Real.negMulLog (p z))

lemma crossed_coupling (hp : Coupling key p) : Coupling key (crossed p) := by
  refine ⟨⟨fun z => hp.prob.1 (cross z),(Equiv.sum_comp crossEquiv p).trans hp.prob.2⟩,?_,?_⟩
  · intro s t
    exact hp.swap (cross (s,t)).1 (cross (s,t)).2
  intro s t hn
  apply hp.supp (cross (s,t)).1 (cross (s,t)).2
  intro h
  have contra := cross_key h
  rw [Prod.mk.eta,cross_cross] at contra
  exact hn contra

lemma crossed_push (p : Law (Pair (Triple G))) (F : Pair (Triple G) → Γ) :
    push (crossed p) F = push p (fun z => F (cross z)) := by
  funext y
  have e := Equiv.sum_comp crossEquiv (fun z => if F (cross z) = y then p z else 0)
  simpa only [push,crossEquiv,Equiv.coe_fn_mk,cross_cross,crossed] using e

section Marginals

variable {Ω K : Type} [Fintype Ω]

lemma push_first (w : Law (Pair Ω)) (f : Ω → Γ) :
    push (first w) f = push w (fun z => f z.1) := by
  funext y
  simpa only [push,mul_ite,mul_one,mul_zero] using
    (first_expect w (fun x => if f x = y then 1 else 0)).symm

lemma push_second {w : Law (Pair Ω)} {k : Ω → K} (h : Coupling k w) (f : Ω → Γ) :
    push (first w) f = push w (fun z => f z.2) := by
  funext y
  simpa only [push,mul_ite,mul_one,mul_zero] using
    (second_expect h (fun x => if f x = y then 1 else 0)).symm

end Marginals

/-- The first prescribed marginal is negated and reversed. -/
theorem crossed_xy (p : Law (Pair (Triple G))) :
    push (first (crossed p)) xy = flipLaw (push (first p) xy) := by
  rw [push_first,push_first,crossed_push]
  funext y
  apply sum_congr rfl
  intro z _
  have h : xy (cross z).1 = y ↔ xy z.1 = turn y := by
    change turn (xy z.1) = y ↔ _
    constructor
    · intro e; rw [← e,turn_turn]
    · intro e; rw [e,turn_turn]
  split <;> split <;> first | rfl | tauto

/-- The second prescribed marginal is unchanged. The two Q values agree
on every atom of positive probability. -/
theorem crossed_qz (hp : Coupling key p) :
    push (first (crossed p)) qz = push (first p) qz := by
  rw [push_first,push_second hp,crossed_push]
  funext y
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  by_cases hk : key s = key t
  · simp only [cross_qz hk]
    split <;> rfl
  · simp [hp.supp s t hk]

variable {μ ν : Law (Triple G)} {a b : Law (Pair G)}

def crossedSample (μ : Law (Triple G)) := crossed (copies key μ)
def opposite (μ : Law (Triple G)) := first (crossedSample μ)

theorem opposite_feasible (hm : Feasible xy qz a b μ) :
    Feasible xy qz (flipLaw a) b (opposite μ) := by
  have c := copies_coupling key hm.1
  refine ⟨first_prob (crossed_coupling c),?_,?_⟩
  · unfold opposite crossedSample
    rw [crossed_xy,copies_first key hm.1,hm.2.1]
  · unfold opposite crossedSample
    rw [crossed_qz c,copies_first key hm.1,hm.2.2]

lemma crossedSample_entropy (hm : Prob μ) : H (crossedSample μ) = phi key μ :=
  (crossed_entropy _).trans (copies_entropy key hm)

theorem opposite_improves (hm : Prob μ) : phi key μ ≤ phi key (opposite μ) := by
  rw [← crossedSample_entropy hm]
  exact entropy_bound (crossed_coupling (copies_coupling key hm))

theorem maxima_side (hm : Best key xy qz a b μ) (hn : Feasible xy qz (flipLaw a) b ν) :
    phi key ν ≤ phi key μ := by
  have h := opposite_feasible hn
  rw [flip_flip] at h
  exact (opposite_improves hn.1).trans (hm.2 _ h)

theorem maxima_equal (hm : Best key xy qz a b μ) (hn : Best key xy qz (flipLaw a) b ν) :
    phi key μ = phi key ν :=
  le_antisymm ((opposite_improves hm.1.1).trans (hn.2 _ (opposite_feasible hm.1)))
    (maxima_side hm hn.1)

/-- The crossed pair law at the first optimum is exactly the conditional
product law of the second optimum. This equality is atom by atom. -/
theorem maximizing_crossing (hm : Best key xy qz a b μ) (hn : Best key xy qz (flipLaw a) b ν) :
    crossedSample μ = copies key ν := by
  apply best_pair hn (crossed_coupling (copies_coupling key hm.1.1)) (opposite_feasible hm.1)
  exact ((crossedSample_entropy hm.1.1).trans (maxima_equal hm hn)).ge

/-- Full finite-group crossing lemma, starting with a feasible law only. -/
theorem crossing_lemma (h : Feasible xy qz a b μ) :
    ∃ m n, Best key xy qz a b m ∧ Best key xy qz (flipLaw a) b n ∧
      (∀ m', Best key xy qz a b m' → m' = m) ∧
      (∀ n', Best key xy qz (flipLaw a) b n' → n' = n) ∧
      phi key m = phi key n ∧ crossedSample m = copies key n ∧
      crossedSample n = copies key m := by
  obtain ⟨m,hm,um⟩ := unique_maximum key h
  obtain ⟨n,hn,un⟩ := unique_maximum key (opposite_feasible h)
  have e := maximizing_crossing hm hn
  refine ⟨m,n,hm,hn,um,un,maxima_equal hm hn,e,?_⟩
  unfold crossedSample at *
  rw [← e,crossed_crossed]

end GHZCross
end

/-! Conditional mutual information, the exact crossing gain and the loss
relative to a maximizing Law. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

section SameKey

variable {Ω K : Type} [Fintype Ω] [Fintype K] {k : Ω → K} {p : Law (Pair Ω)}

def second (p : Law (Pair Ω)) : Law Ω := fun y => ∑ x, p (x,y)

/-- On a coupling sharing the deterministic key k, this is I(X;Y|k).
Adding the common key to either marginal or the pair changes no entropy. -/
def sharedCMI (k : Ω → K) (p : Law (Pair Ω)) : ℝ :=
  H (first p) + H (second p) - H (push (first p) k) - H p

lemma cmi_identity (h : Coupling k p) : sharedCMI k p = phi k (first p) - H p := by
  have e : second p = first p := by
    funext y
    exact sum_congr rfl fun x _ => h.swap x y
  unfold sharedCMI phi
  rw [e]
  ring

theorem cmi_nonneg (h : Coupling k p) : 0 ≤ sharedCMI k p := by
  rw [cmi_identity h]
  exact sub_nonneg.mpr (entropy_bound h)

theorem cmi_eq_zero_iff (h : Coupling k p) :
    sharedCMI k p = 0 ↔ p = copies k (first p) := by
  have hp := first_prob h
  rw [cmi_identity h,sub_eq_zero]
  constructor
  · intro equality
    by_contra ne
    have hc := copies_coupling k hp
    have strict := entropy_strict h.prob hc.prob ne
    rw [copies_entropy k hp] at strict
    have upper := entropy_bound (blend_coupling h hc)
    rw [first_blend,copies_first k hp,show blend (first p) (first p) = first p by
      funext x; rw [blend_apply]; ring] at upper
    linarith only [strict,upper,equality]
  intro eq
  exact (copies_entropy k hp).symm.trans (congrArg H eq.symm)

end SameKey

variable {G : Type} [AddCommGroup G] [Fintype G]
  {μ m n : Law (Triple G)} {a b : Law (Pair G)}

def iStar (μ : Law (Triple G)) := sharedCMI key (crossedSample μ)

theorem crossing_gain (hp : Prob μ) :
    iStar μ = phi key (opposite μ) - phi key μ ∧ 0 ≤ iStar μ := by
  have c := crossed_coupling (copies_coupling key hp)
  refine ⟨?_,cmi_nonneg c⟩
  rw [← crossedSample_entropy hp]
  exact cmi_identity c

theorem iStar_zero_iff (hp : Prob μ) :
    iStar μ = 0 ↔ crossedSample μ = copies key (opposite μ) :=
  cmi_eq_zero_iff (crossed_coupling (copies_coupling key hp))

theorem crossing_loss (h : Feasible xy qz a b μ) (hm : Best key xy qz a b m) :
    iStar μ ≤ phi key m - phi key μ := by
  rw [(crossing_gain h.1).1]
  linarith only [maxima_side hm (opposite_feasible h)]

theorem iStar_at_max (hm : Best key xy qz a b m) : iStar m = 0 := by
  have h := crossing_loss hm.1 hm
  rw [sub_self] at h
  exact le_antisymm h (crossing_gain hm.1.1).2

end GHZCross
end

/-! Fair-coin orientation and the exact transformation on the four
coordinates used by the stationary certificate. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {G : Type} [AddCommGroup G]
abbrev Quad (G : Type) := G × G × G × G

def encode (z : Pair (Triple G)) : Quad G :=
  (z.1.1,z.1.2.1,z.1.2.2,z.2.1 - z.1.1)

def move (u : Quad G) : Quad G := (-u.2.1,-u.1,u.2.2.1 + u.2.2.2,-u.2.2.2)

lemma encoded_cross {s t : Triple G} (h : key s = key t) :
    encode (cross (s,t)) = move (encode (s,t)) := by
  rcases s with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [key,Prod.mk.injEq] at h
  have hc : c = z + (a-x) := by
    calc
      c = a - (a-c) := by abel
      _ = a - (x-z) := by rw [h.2]
      _ = _ := by abel
  have hb : -b - -y = -(a-x) := by
    calc
      -b - -y = (a-b) + y - a := by abel
      _ = (x-y) + y - a := by rw [h.1]
      _ = _ := by abel
  simp only [encode,cross,move,hc,hb]

variable [Fintype G] {Γ : Type}
  {m n : Law (Triple G)} {a b : Law (Pair G)}

/-- Joint masses of (orientation, conditional sample pair). -/
def fair (m n : Law (Triple G)) : Law (Bool × Pair (Triple G)) :=
  fun z => if z.1 then copies key n z.2 / 2 else copies key m z.2 / 2

lemma fair_prob (hm : Prob m) (hn : Prob n) : Prob (fair m n) := by
  have p := (copies_coupling key hm).prob
  have q := (copies_coupling key hn).prob
  constructor
  · rintro ⟨j,z⟩
    cases j
    · exact div_nonneg (p.1 z) (by norm_num)
    · exact div_nonneg (q.1 z) (by norm_num)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [fair,div_eq_mul_inv,← sum_mul,p.2,q.2]
  norm_num

/-- Atomwise form of (CU,J) having the law of (U,1-J). -/
theorem fair_law (hm : Best key xy qz a b m) (hn : Best key xy qz (flipLaw a) b n)
    (j : Bool) (z : Pair (Triple G)) :
    fair m n (j,cross z) = fair m n (!j,z) := by
  have e := maximizing_crossing hm hn
  cases j
  · exact congrArg (fun p => p z / 2) e
  have ce := congrArg (fun p => p (cross z) / 2) e.symm
  simpa only [fair,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    crossedSample,crossed,cross_cross] using ce

/-- Entropy conditioned on the fair orientation. -/
def orientedH [Fintype Γ] (m n : Law (Triple G)) (F : Pair (Triple G) → Γ) :=
  (H (push (copies key m) F) + H (push (copies key n) F)) / 2

theorem crossing_symmetry [Fintype Γ] (hm : Best key xy qz a b m)
    (hn : Best key xy qz (flipLaw a) b n) (F : Pair (Triple G) → Γ) :
    orientedH m n (fun z => F (cross z)) = orientedH m n F := by
  have e := maximizing_crossing hm hn
  have e' : crossedSample n = copies key m := by
    unfold crossedSample at *
    rw [← e,crossed_crossed]
  unfold orientedH
  rw [← crossed_push, ← crossed_push]
  unfold crossedSample at e e'
  rw [e,e',add_comm]

lemma encoding_equiv (hp : Prob m) (F : Quad G → Γ) :
    push (copies key m) (fun z => F (encode (cross z))) =
    push (copies key m) (fun z => F (move (encode z))) := by
  funext y
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  by_cases hk : key s = key t
  · simp only [encoded_cross hk]
  · simp [(copies_coupling key hp).supp s t hk]

/-- Every stationary-certificate observation is invariant in averaged
entropy under (x,y,z,d) ↦ (-y,-x,z+d,-d). -/
theorem row_symmetry [Fintype Γ] (hm : Best key xy qz a b m)
    (hn : Best key xy qz (flipLaw a) b n) (F : Quad G → Γ) :
    orientedH m n (fun z => F (move (encode z))) = orientedH m n (fun z => F (encode z)) := by
  have e := crossing_symmetry hm hn (fun z => F (encode z))
  unfold orientedH at *
  rw [encoding_equiv hm.1.1 F,encoding_equiv hn.1.1 F] at e
  exact e

end GHZCross
end

/-! Transporting section hypotheses and the auxiliary inequality from
the optimizing laws back to every original law. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {G : Type} [AddCommGroup G]

def negate (p : Law G) : Law G := fun x => p (-x)
def IsSection (p : Law G) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → x+x = y+y → x = y

lemma section_negate {p : Law G} (h : IsSection p) : IsSection (negate p) := by
  intro x y hx hy he
  apply neg_injective
  exact h _ _ hx hy (by rw [← neg_add,← neg_add,he])

variable [Fintype G]

def lft (a : Law (Pair G)) := push a Prod.fst
def rgt (a : Law (Pair G)) := push a Prod.snd

lemma lft_flip (a : Law (Pair G)) : lft (flipLaw a) = negate (rgt a) := by
  funext x
  let e : Equiv.Perm (Pair G) := ⟨turn,turn,turn_turn,turn_turn⟩
  have he := Equiv.sum_comp e (fun z => if z.2 = -x then a z else 0)
  rw [← show (∑ z, if (z:Pair G).2 = -x then a z else 0) = negate (rgt a) x by rfl]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro z _
  change (if z.1 = x then a (turn z) else 0) = (if -z.1 = -x then a (turn z) else 0)
  simp

lemma rgt_flip (a : Law (Pair G)) : rgt (flipLaw a) = negate (lft a) := by
  have e := congrArg negate (lft_flip (flipLaw a))
  rw [flip_flip] at e
  funext x
  have h := congrFun e x
  simpa only [negate,neg_neg] using h.symm

lemma H_negate (p : Law G) : H (negate p) = H p :=
  Equiv.sum_comp (Equiv.neg G) (fun x => Real.negMulLog (p x))

lemma H_flip (a : Law (Pair G)) : H (flipLaw a) = H a :=
  Equiv.sum_comp (⟨turn,turn,turn_turn,turn_turn⟩ : Equiv.Perm (Pair G))
    (fun z => Real.negMulLog (a z))

/-- Here a is the law of (X,Y) and b is the law of (Q,Z). The section
properties are imposed separately on the four individual supports. -/
def Sections (a b : Law (Pair G)) :=
  IsSection (lft a) ∧ IsSection (rgt a) ∧ IsSection (lft b) ∧ IsSection (rgt b)

lemma sections_flip {a b : Law (Pair G)} (h : Sections a b) : Sections (flipLaw a) b := by
  unfold Sections
  rw [lft_flip,rgt_flip]
  exact ⟨section_negate h.2.1,section_negate h.1,h.2.2⟩

/-- All the displayed terms of the auxiliary expression except -275 Φ. -/
def fixedPart (a b : Law (Pair G)) : ℝ :=
  281*(H (lft a) + H (rgt a)) + 72*H (lft b) - 38*H a +
  272*H (rgt b) + 92*H (push b (fun t => t.1 - t.2)) -
  73*H (push b (fun t => t.1+t.1+(t.2+t.2))) +
  67*H b - 67*H (push b (fun t => t.1 + t.2))

def aux (μ : Law (Triple G)) :=
  fixedPart (push μ xy) (push μ qz) - 275*phi key μ

def admissible (μ : Law (Triple G)) := Sections (push μ xy) (push μ qz)

lemma fixed_flip (a b : Law (Pair G)) : fixedPart (flipLaw a) b = fixedPart a b := by
  unfold fixedPart
  rw [lft_flip,rgt_flip,H_flip,H_negate,H_negate,add_comm (H (rgt a))]

variable {μ m n : Law (Triple G)} {a b : Law (Pair G)}

lemma at_fixed (hm : Feasible xy qz a b m) :
    aux m = fixedPart a b - 275*phi key m := by
  unfold aux
  rw [hm.2.1,hm.2.2]

theorem averaged_xy (hm : Feasible xy qz a b m) (hn : Feasible xy qz (flipLaw a) b n) :
    (H (lft (push m xy)) + H (lft (push n xy)))/2 =
    (H (rgt (push m xy)) + H (rgt (push n xy)))/2 := by
  rw [hm.2.1,hn.2.1,lft_flip,rgt_flip,H_negate,H_negate,add_comm (H (lft a))]

theorem carry_sections (h : Feasible xy qz a b μ) (ha : admissible μ)
    (hm : Feasible xy qz a b m) (hn : Feasible xy qz (flipLaw a) b n) :
    admissible m ∧ admissible n := by
  unfold admissible at *
  rw [h.2.1,h.2.2] at ha
  rw [hm.2.1,hm.2.2,hn.2.1,hn.2.2]
  exact ⟨ha,sections_flip ha⟩

theorem aux_equal (hm : Best key xy qz a b m) (hn : Best key xy qz (flipLaw a) b n) :
    aux m = aux n := by
  rw [at_fixed hm.1,at_fixed hn.1,fixed_flip,maxima_equal hm hn]

/-- Transfer to any input at a cost of exactly 275 times the objective
loss, which in turn dominates 275 times the crossed conditional MI. -/
theorem aux_transfer (h : Feasible xy qz a b μ) (hm : Best key xy qz a b m) :
    aux μ = aux m + 275*(phi key m - phi key μ) ∧
    aux m + 275*iStar μ ≤ aux μ := by
  rw [at_fixed h,at_fixed hm.1]
  constructor
  · ring
  linarith only [crossing_loss h hm]

/-- Reduction of the auxiliary inequality to the stationary certificate.
Only the nonnegativity at a stationary pair remains a hypothesis. -/
theorem reduction (stationary : ∀ (a b : Law (Pair G)) (m n : Law (Triple G)),
    Best key xy qz a b m → Best key xy qz (flipLaw a) b n →
    admissible m → admissible n → crossedSample m = copies key n →
    crossedSample n = copies key m → 0 ≤ (aux m + aux n)/2)
    (hp : Prob μ) (ha : admissible μ) : 275*iStar μ ≤ aux μ := by
  have h : Feasible xy qz (push μ xy) (push μ qz) μ := ⟨hp,rfl,rfl⟩
  obtain ⟨m,n,hm,hn,_,_,_,e,e'⟩ := crossing_lemma h
  obtain ⟨am,an⟩ := carry_sections h ha hm.1 hn.1
  have ht := stationary _ _ m n hm hn am an e e'
  linarith only [ht,aux_equal hm hn,(aux_transfer h hm).2]

end GHZCross
end

/-! Entropies of the two encoded conditional-copy rows, including the
recovery of both sampled tuples from each positive output atom. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

section Encoding
variable {Ω Γ K : Type} [Fintype Ω] [Fintype Γ] [Fintype K]

lemma push_prob {p : Law Ω} (h : Prob p) (e : Ω → Γ) : Prob (push p e) := by
  constructor
  · intro y
    apply sum_nonneg
    intro x _
    split
    · exact h.1 x
    · exact le_rfl
  simpa only [mul_one,h.2] using push_expect p e (fun _ => 1)

/-- Discard zero atoms before testing recoverability. -/
theorem entropy_recode (p : Law Ω) (e : Ω → Γ) (d : Γ → Ω)
    (inv : ∀ x, p x ≠ 0 → d (e x) = x) : H (push p e) = H p := by
  have mass : ∀ i, p i ≠ 0 → push p e (e i) = p i := by
    intro i hi
    unfold push
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      by_cases hj : p j = 0
      · simp [hj]
      have h : e j ≠ e i := by
        intro he
        exact hji ((inv j hj).symm.trans ((congrArg d he).trans (inv i hi)))
      simp [h]
    · simp
  simp only [H,Real.negMulLog_eq_neg,sum_neg_distrib]
  rw [push_expect p e (fun y => Real.log (push p e y))]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  rw [mass i hi]

theorem copy_row {μ : Law Ω} (hp : Prob μ) (k : Ω → K)
    (e : Pair Ω → Γ) (d : Γ → Pair Ω)
    (inv : ∀ x y, k x = k y → d (e (x,y)) = (x,y)) :
    H (push (copies k μ) e) + H (push μ k) - 2*H μ = 0 := by
  have eq := entropy_recode (copies k μ) e d (by
    rintro ⟨x,y⟩ h
    apply inv
    by_contra hn
    exact h ((copies_coupling k hp).supp x y hn))
  rw [eq,copies_entropy k hp,phi]
  ring

end Encoding

variable {G : Type} [AddCommGroup G]
abbrev Five (G : Type) := G × G × G × G × G

def sharedU (s : Triple G) : Pair G := (s.2.1 - s.1, s.2.2 - s.1)
def sharedV (s : Quad G) : Triple G := (s.2.1,s.2.2.1-s.1,s.1+s.2.2.2)
def decode (s : Quad G) : Pair (Triple G) :=
  ((s.1,s.2.1,s.2.2.1),(s.1+s.2.2.2,s.2.1+s.2.2.2,s.2.2.1+s.2.2.2))
def encodeV (z : Pair (Quad G)) : Five G :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2.1 - z.1.1)
def decodeV (s : Five G) : Pair (Quad G) :=
  ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),
   (s.1+s.2.2.2.2,s.2.1,s.2.2.1+s.2.2.2.2,s.2.2.2.1-s.2.2.2.2))

lemma recover_U (s t : Triple G) (h : sharedU s = sharedU t) :
    decode (encode (s,t)) = (s,t) := by
  rcases s with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [sharedU,Prod.mk.injEq] at h
  have hb : y+(a-x) = b := by
    calc
      _ = y-x+a := by abel
      _ = b := by rw [h.1]; abel
  have hc : z+(a-x) = c := by
    calc
      _ = z-x+a := by abel
      _ = c := by rw [h.2]; abel
  simp [decode,encode,hb,hc]

lemma recover_V (s t : Quad G) (h : sharedV s = sharedV t) :
    decodeV (encodeV (s,t)) = (s,t) := by
  rcases s with ⟨x,y,z,d⟩
  rcases t with ⟨a,b,c,e⟩
  simp only [sharedV,Prod.mk.injEq] at h
  have hc : z+(a-x) = c := by
    calc
      _ = z-x+a := by abel
      _ = c := by rw [h.2.1]; abel
  have he : d-(a-x) = e := by
    calc
      _ = x+d-a := by abel
      _ = e := by rw [h.2.2]; abel
  simp [decodeV,encodeV,h.1,hc,he]

lemma sharedU_eq (s : Triple G) : sharedU s = -key s := by
  simp [key,sharedU]

variable [Fintype G]

def U (μ : Law (Triple G)) : Law (Quad G) := push (copies sharedU μ) encode
def V (μ : Law (Triple G)) : Law (Five G) := push (copies sharedV (U μ)) encodeV

lemma copies_shared (μ : Law (Triple G)) : copies sharedU μ = copies key μ := by
  funext z
  have hv : push μ sharedU (sharedU z.1) = push μ key (key z.1) := by
    apply sum_congr rfl
    intro x _
    by_cases h : key x = key z.1 <;> simp [sharedU_eq,h]
  by_cases h : key z.2 = key z.1
  · have hs : sharedU z.2 = sharedU z.1 := by rw [sharedU_eq,sharedU_eq,h]
    simp only [copies,ite_eq_left hs,ite_eq_left h,hv]
  have hs : sharedU z.2 ≠ sharedU z.1 := by simpa [sharedU_eq] using h
  simp [copies,h,hs]

theorem encoded_rows {μ : Law (Triple G)} (hp : Prob μ) :
    H (U μ) + H (push μ sharedU) - 2*H μ = 0 ∧
    H (V μ) + H (push (U μ) sharedV) - 2*H (U μ) = 0 := by
  have hu : Prob (U μ) := push_prob (copies_coupling sharedU hp).prob encode
  exact ⟨copy_row hp sharedU encode decode recover_U,
    copy_row hu sharedV encodeV decodeV recover_V⟩

theorem key_sign (μ : Law (Triple G)) : H (push μ sharedU) = H (push μ key) := by
  have e : push μ sharedU = negate (push μ key) := by
    funext y
    apply sum_congr rfl
    intro x _
    have te : sharedU x = y ↔ key x = -y := by
      rw [sharedU_eq,neg_eq_iff_eq_neg]
    split <;> split <;> first | rfl | tauto
  rw [e,H_negate]

/-- These are the two entropy equalities at the top of the stationary
certificate, with the key expressed in the manuscript orientation. -/
theorem copy_equations {μ : Law (Triple G)} (hp : Prob μ) :
    0 = H (U μ) - 2*H μ + H (push μ key) ∧
    0 = H (V μ) - 2*H (U μ) + H (push (U μ) sharedV) := by
  obtain ⟨hu,hv⟩ := encoded_rows hp
  rw [key_sign] at hu
  constructor <;> linarith only [hu,hv]

lemma push_comp {Ω Γ Δ : Type} [Fintype Ω] [Fintype Γ] (p : Law Ω)
    (f : Ω → Γ) (g : Γ → Δ) : push (push p f) g = push p (fun x => g (f x)) := by
  funext y
  simpa only [push,mul_ite,mul_one,mul_zero] using
    push_expect p f (fun w => if g w = y then 1 else 0)

theorem encoded_symmetry {Γ : Type} [Fintype Γ] {m n : Law (Triple G)} {a b : Law (Pair G)}
    (hm : Best key xy qz a b m) (hn : Best key xy qz (flipLaw a) b n) (F : Quad G → Γ) :
    (H (push (U m) (fun u => F (move u))) + H (push (U n) (fun u => F (move u)))) / 2 =
    (H (push (U m) F) + H (push (U n) F)) / 2 := by
  simp only [U,push_comp,copies_shared]
  exact row_symmetry hm hn F

end GHZCross
end

/-! The 43 stationary rows use the numbering and coefficients of Mack
Grenfell's ghz-repetition v1.0.0, lean/Linear.lean and check/stationary.ledger
(MIT license). The first two come from the probability calculations above.
The remaining 41 are explicit hypotheses, including the three-letter row. -/
noncomputable section
namespace GHZCross

def Tail (h : ℕ → ℝ) : Prop :=
  0 ≤ h 2 + h 13 - h 14 ∧
  0 ≤ h 2 + h 3 - h 15 ∧
  0 ≤ h 3 + h 16 - h 17 ∧
  0 ≤ h 18 + h 19 - h 2 - h 20 ∧
  0 ≤ h 18 + h 21 - h 2 - h 22 ∧
  0 ≤ h 14 + h 23 - h 24 - h 22 ∧
  0 ≤ h 17 + h 0 - h 4 - h 25 ∧
  0 ≤ h 22 + h 25 - h 26 - h 11 ∧
  0 ≤ h 22 + h 27 - h 28 - h 11 ∧
  0 ≤ h 29 + h 30 - h 13 - h 31 ∧
  0 ≤ h 32 + h 15 - h 16 - h 33 ∧
  0 ≤ h 26 + h 20 - h 21 - h 22 ∧
  0 ≤ h 31 + h 25 - h 30 - h 11 ∧
  0 ≤ h 33 + h 28 - h 32 - h 27 ∧
  0 ≤ h 2 + h 5 - h 29 ∧
  0 ≤ 48 * h 2 + 18 * h 5 - 5 * h 24 - 5 * h 4 + 6 * h 34 + 6 * h 3 - 50 * h 0 + 12 * h 6 + 28 * h 1 ∧
  0 ≤ h 35 - h 36 ∧
  0 ≤ h 2 + h 5 - h 19 ∧
  0 ≤ 2 * h 2 - h 37 ∧
  0 ≤ h 7 + h 5 - h 38 ∧
  0 ≤ h 2 + h 39 - h 40 ∧
  0 ≤ h 41 + h 5 - h 38 ∧
  0 ≤ h 4 + h 42 - h 3 - h 0 ∧
  0 ≤ h 8 + h 43 - h 9 - h 0 ∧
  0 ≤ h 6 + h 44 - h 7 - h 45 ∧
  0 ≤ h 6 + h 38 - h 7 - h 46 ∧
  0 ≤ 2 * h 24 - h 34 - h 23 ∧
  0 ≤ h 40 + h 47 - h 39 - h 43 ∧
  0 ≤ 2 * h 19 - h 47 - h 23 ∧
  0 ≤ h 42 + h 48 - h 3 - h 49 ∧
  0 ≤ h 0 + h 36 - h 50 - h 10 ∧
  0 ≤ h 45 + h 51 - h 44 - h 12 ∧
  0 ≤ h 50 + h 1 - h 42 - h 0 ∧
  0 ≤ h 1 + h 49 - h 42 - h 52 ∧
  0 ≤ 2 * h 37 - h 53 - h 54 ∧
  0 ≤ h 37 + h 46 - h 55 - h 12 ∧
  0 ≤ h 38 + h 53 - h 41 - h 51 ∧
  0 ≤ 2 * h 55 - h 41 - h 56 ∧
  0 ≤ h 54 + h 23 - h 18 - h 10 ∧
  0 ≤ h 49 + h 56 - h 48 - h 57 ∧
  0 ≤ h 52 + h 57 - h 49 - h 35

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem stationary_linear (h : ℕ → ℝ)
    (r1 : 0 = h 10 - 2 * h 0 + h 1)
    (r2 : 0 = h 11 - 2 * h 10 + h 12)
    (rest : Tail h) :
    0 ≤ - 550 * h 0 + 275 * h 1 + 562 * h 2 + 72 * h 3 - 38 * h 4 + 272 * h 5 + 92 * h 6 - 73 * h 7 + 67 * h 8 - 67 * h 9 := by
  obtain ⟨r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43⟩ := rest
  linear_combination
    233 * r1 + 80 * r2 + 7 * r3 + 40 * r4 + 40 * r5
    + 33 * r6 + 33 * r7 + 7 * r8 + 40 * r9 + 33 * r10
    + 40 * r11 + 7 * r12 + 40 * r13 + 33 * r14 + 7 * r15
    + 40 * r16 + 7 * r17 + 1 * r18 + 7 * r19 + 167 * r20
    + 146 * r21 + 7 * r22 + 67 * r23 + 73 * r24 + 7 * r25
    + 67 * r26 + 66 * r27 + 14 * r28 + 6 * r29 + 67 * r30
    + 67 * r31 + 7 * r32 + 7 * r33 + 66 * r34 + 7 * r35
    + 7 * r36 + 66 * r37 + 14 * r38 + 66 * r39 + 7 * r40
    + 66 * r41 + 7 * r42 + 7 * r43

variable {G : Type} [AddCommGroup G] [Fintype G]

def meanH {Ω : Type} [Fintype Ω] (m n : Law (Triple G))
    (f : Law (Triple G) → Law Ω) := (H (f m) + H (f n)) / 2

/-- The first thirteen canonical entropy classes, in v1.0.0 order.
The remaining class values are left as a real-valued witness. -/
def observations (m n : Law (Triple G)) (rest : ℕ → ℝ) : ℕ → ℝ
  | 0 => meanH m n id
  | 1 => meanH m n (fun p => push p key)
  | 2 => meanH m n (fun p => lft (push p xy))
  | 3 => meanH m n (fun p => lft (push p qz))
  | 4 => meanH m n (fun p => push p xy)
  | 5 => meanH m n (fun p => rgt (push p qz))
  | 6 => meanH m n (fun p => push (push p qz) (fun t => t.1 - t.2))
  | 7 => meanH m n (fun p => push (push p qz) (fun t => t.1+t.1+(t.2+t.2)))
  | 8 => meanH m n (fun p => push p qz)
  | 9 => meanH m n (fun p => push (push p qz) (fun t => t.1 + t.2))
  | 10 => meanH m n U
  | 11 => meanH m n V
  | 12 => meanH m n (fun p => push (U p) sharedV)
  | i => rest i

variable {μ m n : Law (Triple G)} {a b : Law (Pair G)}

set_option maxHeartbeats 1500000 in
theorem stationary_from_tail (hm : Feasible xy qz a b m) (hn : Feasible xy qz (flipLaw a) b n)
    (rest : ℕ → ℝ) (rows : Tail (observations m n rest)) : 0 ≤ (aux m + aux n)/2 := by
  obtain ⟨hu,hv⟩ := copy_equations hm.1
  obtain ⟨hu',hv'⟩ := copy_equations hn.1
  have final := stationary_linear (observations m n rest)
    (by simp only [observations,meanH,id_eq]; linarith only [hu,hu'])
    (by simp only [observations,meanH]; linarith only [hv,hv']) rows
  simp only [observations,meanH,id_eq] at final
  unfold aux fixedPart phi
  linarith only [final,averaged_xy hm hn]

/-- End-to-end transfer with only rows 3 through 43 of the stationary
certificate required. The law at which the final result holds need not
satisfy any stationarity hypothesis. -/
theorem auxiliary_from_tail
    (tail : ∀ (a b : Law (Pair G)) (m n : Law (Triple G)),
      Best key xy qz a b m → Best key xy qz (flipLaw a) b n →
      admissible m → admissible n → crossedSample m = copies key n →
      crossedSample n = copies key m → ∃ w, Tail (observations m n w))
    (hp : Prob μ) (ha : admissible μ) : 275*iStar μ ≤ aux μ := by
  apply reduction _ hp ha
  intro a b m n hm hn am an e e'
  obtain ⟨w,hw⟩ := tail a b m n hm hn am an e e'
  exact stationary_from_tail hm.1 hn.1 w hw

end GHZCross
end

/-! The Section 5 application. Start with the law E of a pair of letters,
sample S and the rectangle G as in the table, and derive all four corner
laws before applying the auxiliary theorem to the chosen triple. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

section Projection
variable {Ω Γ K Δ : Type} [Fintype Ω] [Fintype Γ]

lemma copy_projection {μ : Law Ω} (hp : Prob μ) (k : Ω → K) (e : Pair Ω → Γ)
    (f : Γ → Δ) (g : Ω → Δ) (i : Bool)
    (matchOn : ∀ s t, k s = k t → f (e (s,t)) = g (if i then t else s)) :
    push (push (copies k μ) e) f = push μ g := by
  let p := copies k μ
  have hc := copies_coupling k hp
  have eq : push p (fun z => g (if i then z.2 else z.1)) = push μ g := by
    cases i
    · exact (push_first p g).symm.trans (congrArg (fun q => push q g) (copies_first k hp))
    · exact (push_second hc g).symm.trans (congrArg (fun q => push q g) (copies_first k hp))
  rw [push_comp]
  refine Eq.trans ?_ eq
  funext y
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  by_cases hk : k s = k t
  · simp only [p,matchOn s t hk]
  · simp [p,hc.supp s t hk]

lemma push_id (p : Law Ω) : push p id = p := by
  funext y
  simp [push]

end Projection

variable {G : Type} [AddCommGroup G]

def encodeS (z : Pair (Pair G)) : Triple G := (z.1.1,z.1.2,z.2.2)
def decodeS (s : Triple G) : Pair (Pair G) := ((s.1,s.2.1),(s.1,s.2.2))
def columns (s : Triple G) : Pair G := s.2
def encodeG (z : Pair (Triple G)) : Quad G := encode z
def decodeG (u : Quad G) : Pair (Triple G) :=
  ((u.1,u.2.1,u.2.2.1),(u.1+u.2.2.2,u.2.1,u.2.2.1))

omit [AddCommGroup G] in
lemma recover_S (s t : Pair G) (h : s.1 = t.1) : decodeS (encodeS (s,t)) = (s,t) := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨x,c⟩
  simp only at h
  simp [decodeS,encodeS,h]

lemma recover_G (s t : Triple G) (h : columns s = columns t) :
    decodeG (encodeG (s,t)) = (s,t) := by
  rcases s with ⟨a,b,c⟩
  rcases t with ⟨x,y,z⟩
  simp only [columns,Prod.mk.injEq] at h
  simp [decodeG,encodeG,encode,h.1,h.2]

variable [Fintype G]

def S (p : Law (Pair G)) := push (copies Prod.fst p) encodeS
def rectangle (p : Law (Pair G)) := push (copies columns (S p)) encodeG

variable {p : Law (Pair G)}

omit [AddCommGroup G] in
lemma S_prob (hp : Prob p) : Prob (S p) := push_prob (copies_coupling Prod.fst hp).prob encodeS
lemma rectangle_prob (hp : Prob p) : Prob (rectangle p) :=
  push_prob (copies_coupling columns (S_prob hp)).prob encodeG

theorem rectangle_copies (hp : Prob p) :
    H (S p) + H (lft p) - 2*H p = 0 ∧
    H (rectangle p) + H (push (S p) columns) - 2*H (S p) = 0 :=
  ⟨copy_row hp Prod.fst encodeS decodeS recover_S,
   copy_row (S_prob hp) columns encodeG decodeG recover_G⟩

/-- Each corner of the sampled rectangle has exactly the original law E. -/
theorem corners (hp : Prob p) :
    push (rectangle p) (fun u => (u.1,u.2.1)) = p ∧
    push (rectangle p) (fun u => (u.1,u.2.2.1)) = p ∧
    push (rectangle p) (fun u => (u.1+u.2.2.2,u.2.1)) = p ∧
    push (rectangle p) (fun u => (u.1+u.2.2.2,u.2.2.1)) = p := by
  have coord (i : Bool) : push (S p) (fun s => if i then (decodeS s).2 else (decodeS s).1) = p :=
    (copy_projection hp Prod.fst encodeS _ id i (by
      intro s t h
      rw [recover_S s t h]
      rfl)).trans (push_id p)
  have row (j : Bool) : push (rectangle p)
      (fun u => if j then (decodeG u).2 else (decodeG u).1) = S p :=
    (copy_projection (S_prob hp) columns encodeG _ id j (by
      intro s t h
      rw [recover_G s t h]
      rfl)).trans (push_id _)
  have all (j i : Bool) : push (rectangle p) (fun u =>
      let s := if j then (decodeG u).2 else (decodeG u).1
      if i then (decodeS s).2 else (decodeS s).1) = p := by
    have e := congrArg (fun q => push q (fun s => if i then (decodeS s).2 else (decodeS s).1))
      (row j)
    exact (push_comp _ _ _).symm.trans (e.trans (coord i))
  exact ⟨all false false, all false true, all true false, all true true⟩

def third (z : Pair G) : G := -z.1-z.2
def winningSections (p : Law (Pair G)) :=
  IsSection (lft p) ∧ IsSection (rgt p) ∧ IsSection (push p third)

def extra (u : Quad G) : Triple G := (u.1+u.2.2.1,u.1,-u.1-u.2.1-u.2.2.2)
def auxiliaryInput (p : Law (Pair G)) := push (rectangle p) extra

lemma extra_prob (hp : Prob p) : Prob (auxiliaryInput p) := push_prob (rectangle_prob hp) extra

/-- The extra row has section-supported X,Y,Q,Z, each established
separately. No exchangeability or common section is needed here. -/
theorem extra_sections (hp : Prob p) (hs : winningSections p) : admissible (auxiliaryInput p) := by
  obtain ⟨ab,ac,db,_⟩ := corners hp
  have xs : IsSection (push (rectangle p) (fun u => u.1 + u.2.2.1)) := by
    have h := section_negate hs.2.2
    have e : push (rectangle p) (fun u => u.1 + u.2.2.1) = negate (push p third) := by
      conv_rhs => rw [← ac,push_comp]
      funext y
      apply sum_congr rfl
      intro u _
      have t : third (u.1,u.2.2.1) = -(u.1+u.2.2.1) := by unfold third; abel
      by_cases hh : u.1+u.2.2.1 = y <;> simp only [t,neg_inj,hh,ite_true,ite_false]
    rwa [e]
  have ys := hs.1
  unfold lft at ys
  rw [← ab,push_comp] at ys
  have qs := hs.2.1
  unfold rgt at qs
  rw [← ac,push_comp] at qs
  have zs := hs.2.2
  rw [← db,push_comp] at zs
  have z : (fun u : Quad G => third (u.1+u.2.2.2,u.2.1)) =
      (fun u => -u.1-u.2.1-u.2.2.2) := by
    funext u; simp only [third,neg_add]; abel
  rw [z] at zs
  simp only [admissible,Sections,lft,rgt,auxiliaryInput,push_comp,extra,xy,qz,add_sub_cancel_left]
  exact ⟨xs,ys,qs,zs⟩

theorem extra_row_transfer
    (tail : ∀ (a b : Law (Pair G)) (m n : Law (Triple G)),
      Best key xy qz a b m → Best key xy qz (flipLaw a) b n →
      admissible m → admissible n → crossedSample m = copies key n →
      crossedSample n = copies key m → ∃ w, Tail (observations m n w))
    (hp : Prob p) (hs : winningSections p) :
    4400*iStar (auxiliaryInput p) ≤ 16*aux (auxiliaryInput p) := by
  linarith only [auxiliary_from_tail tail (extra_prob hp) (extra_sections hp hs)]

end GHZCross
end

/-! The two separate extensions of the sampled rectangle. -/
noncomputable section
namespace GHZCross
variable {G : Type} [AddCommGroup G]

def sharedP (u : Quad G) : Triple G := (u.2.1,u.1+u.2.2.1,u.1+u.2.2.2)
def sharedR (u : Quad G) : Triple G := (u.1,u.2.2.2,u.2.1+u.2.2.1)

def decodeP (s : Five G) : Pair (Quad G) :=
  ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),
   (s.1+s.2.2.2.2,s.2.1,s.2.2.1-s.2.2.2.2,s.2.2.2.1-s.2.2.2.2))

def encodeR (z : Pair (Quad G)) : Five G :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2.2.1-z.1.2.1)
def decodeR (s : Five G) : Pair (Quad G) :=
  ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),
   (s.1,s.2.1+s.2.2.2.2,s.2.2.1-s.2.2.2.2,s.2.2.2.1))

lemma recover_P (s t : Quad G) (h : sharedP s = sharedP t) :
    decodeP (encodeV (s,t)) = (s,t) := by
  rcases s with ⟨a,b,c,d⟩
  rcases t with ⟨u,v,w,x⟩
  simp only [sharedP,Prod.mk.injEq] at h
  have hw : c-(u-a) = w := by
    calc
      _ = a+c-u := by abel
      _ = w := by rw [h.2.1]; abel
  have hx : d-(u-a) = x := by
    calc
      _ = a+d-u := by abel
      _ = x := by rw [h.2.2]; abel
  simp [decodeP,encodeV,h.1,hw,hx]

lemma recover_R (s t : Quad G) (h : sharedR s = sharedR t) :
    decodeR (encodeR (s,t)) = (s,t) := by
  rcases s with ⟨a,b,c,d⟩
  rcases t with ⟨u,v,w,x⟩
  simp only [sharedR,Prod.mk.injEq] at h
  have hw : c-(v-b) = w := by
    calc
      _ = b+c-v := by abel
      _ = w := by rw [h.2.2]; abel
  simp [decodeR,encodeR,h.1,h.2.1,hw]

variable [Fintype G]

def P (p : Law (Pair G)) := push (copies sharedP (rectangle p)) encodeV
def R (p : Law (Pair G)) := push (copies sharedR (rectangle p)) encodeR

theorem rectangle_extensions {p : Law (Pair G)} (hp : Prob p) :
    H (P p) + H (push (rectangle p) sharedP) - 2*H (rectangle p) = 0 ∧
    H (R p) + H (push (rectangle p) sharedR) - 2*H (rectangle p) = 0 :=
  ⟨copy_row (rectangle_prob hp) sharedP encodeV decodeP recover_P,
   copy_row (rectangle_prob hp) sharedR encodeR decodeR recover_R⟩

end GHZCross
end

/-! Symmetries of the rectangle sampling laws. An involution of the parent
may act simultaneously on both copies when it merely preserves equality
of keys. To act on the second copy alone it must fix the key pointwise. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

def Invariant {Ω : Type} (p : Law Ω) (T : Ω → Ω) := ∀ x, p (T x) = p x

section Invariance
variable {Ω Γ K : Type} [Fintype Ω] {k : Ω → K} {p : Law Ω}

lemma invariant_push {F : Ω → Ω} {T : Γ → Γ} (e : Ω → Γ)
    (inv : Function.Involutive F) (invT : Function.Involutive T)
    (hi : Invariant p F) (compat : ∀ x, p x ≠ 0 → e (F x) = T (e x)) :
    Invariant (push p e) T := by
  intro y
  let E : Equiv.Perm Ω := ⟨F,F,inv,inv⟩
  have a := Equiv.sum_comp E (fun x => if e x = T y then p x else 0)
  refine a.symm.trans ?_
  apply sum_congr rfl
  intro i _
  change (if e (F i) = T y then p (F i) else 0) = _
  rw [hi]
  by_cases h : p i = 0
  · simp [h]
  rw [compat i h]
  by_cases hy : e i = y
  · simp [hy]
  simp [hy,invT.injective.ne hy]

lemma both_copies {F : Ω → Ω} (inv : Function.Involutive F) (hi : Invariant p F)
    (hk : ∀ s t, k (F s) = k (F t) ↔ k s = k t) :
    Invariant (copies k p) (fun z => (F z.1,F z.2)) := by
  rintro ⟨s,t⟩
  let E : Equiv.Perm Ω := ⟨F,F,inv,inv⟩
  have keymass : push p k (k (F s)) = push p k (k s) := by
    refine (Equiv.sum_comp E (fun x => if k x = k (F s) then p x else 0)).symm.trans ?_
    apply sum_congr rfl
    intro x _
    change (if k (F x) = k (F s) then p (F x) else 0) = _
    by_cases h : k x = k s <;> simp [hk,hi x,h]
  by_cases h : k t = k s <;> simp [copies,hk,h,keymass,hi s,hi t]

lemma second_copy {F : Ω → Ω} (hi : Invariant p F) (hk : ∀ s, k (F s) = k s) :
    Invariant (copies k p) (fun z => (z.1,F z.2)) := by
  rintro ⟨s,t⟩
  simp only [copies,hk,hi t]

omit [Fintype Ω] in
lemma both_involution {F : Ω → Ω} (inv : Function.Involutive F) :
    Function.Involutive (fun z : Pair Ω => (F z.1,F z.2)) := by
  rintro ⟨s,t⟩
  exact Prod.ext (inv s) (inv t)

lemma exchange {T : Γ → Γ} (hp : Prob p) (k : Ω → K) (e : Pair Ω → Γ)
    (invT : Function.Involutive T)
    (compat : ∀ s t, k s = k t → e (t,s) = T (e (s,t))) :
    Invariant (push (copies k p) e) T := by
  have hc := copies_coupling k hp
  refine invariant_push e (F := Prod.swap) (fun _ => rfl) invT
    (fun z => hc.swap z.2 z.1) ?_
  rintro ⟨s,t⟩ h
  exact compat s t (by by_contra hn; exact h (hc.supp s t hn))

end Invariance

variable {G : Type} [AddCommGroup G]

def colS (s : Triple G) : Triple G := (s.1,s.2.2,s.2.1)
def colG (s : Quad G) : Quad G := (s.1,s.2.2.1,s.2.1,s.2.2.2)
def rowG (s : Quad G) : Quad G := (s.1+s.2.2.2,s.2.1,s.2.2.1,-s.2.2.2)

lemma rowG_inv : Function.Involutive (rowG (G := G)) := by
  rintro ⟨a,b,c,d⟩
  simp [rowG]

variable [Fintype G] {p : Law (Pair G)}

omit [AddCommGroup G] in
lemma S_columns (hp : Prob p) : Invariant (S p) colS :=
  exchange hp Prod.fst encodeS (fun _ => rfl) (by
    intro s t h
    simp [encodeS,colS,h])

lemma rectangle_columns (hp : Prob p) : Invariant (rectangle p) colG := by
  have h := both_copies (k := columns) (fun _ => rfl) (S_columns hp) (by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩
    simp [columns,colS,and_comm])
  exact invariant_push encodeG (both_involution (F := colS) (fun _ => rfl))
    (fun _ => rfl) h (fun _ _ => rfl)

lemma rectangle_rows (hp : Prob p) : Invariant (rectangle p) rowG := by
  apply exchange (S_prob hp) columns encodeG rowG_inv
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp only [columns,Prod.mk.injEq] at h
  simp [encodeG,encode,rowG,h.1,h.2,neg_sub]

def Rdraw (s : Five G) : Five G :=
  (s.1,s.2.1+s.2.2.2.2,s.2.2.1-s.2.2.2.2,s.2.2.2.1,-s.2.2.2.2)
def Rcol (s : Five G) : Five G :=
  (s.1,s.2.2.1,s.2.1,s.2.2.2.1,-s.2.2.2.2)
def Rrow (s : Five G) : Five G :=
  (s.1+s.2.2.2.1,s.2.1,s.2.2.1,-s.2.2.2.1,s.2.2.2.2)
def Rlast (s : Five G) : Five G :=
  (s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.1-s.2.1-s.2.2.2.2)

/-- The four R transformations in Section 5. The final transformation
exchanges the columns in the second draw alone. -/
theorem R_symmetries (hp : Prob p) :
    Invariant (R p) Rdraw ∧ Invariant (R p) Rcol ∧
    Invariant (R p) Rrow ∧ Invariant (R p) Rlast := by
  have hc := copies_coupling sharedR (rectangle_prob hp)
  have fixed (u : Quad G) : sharedR (colG u) = sharedR u := by
    simp [sharedR,colG,add_comm]
  have col := rectangle_columns hp
  have inv : Function.Involutive (colG (G := G)) := fun _ => rfl
  have sumEq (a b c d u v w x : G) (h : sharedR (a,b,c,d) = sharedR (u,v,w,x)) :
      w-c = -(v-b) := by
    simp only [sharedR,Prod.mk.injEq] at h
    calc
      w-c = v+w-v-c := by abel
      _ = b+c-v-c := by rw [h.2.2]
      _ = _ := by abel
  refine ⟨?_,?_,?_,?_⟩
  · apply exchange (rectangle_prob hp) sharedR encodeR
    · rintro ⟨a,b,c,d,e⟩
      simp [Rdraw]
    rintro ⟨a,b,c,d⟩ ⟨u,v,w,x⟩ h
    have e := sumEq a b c d u v w x h
    have z : w = c-(v-b) := by
      calc
        w = (w-c)+c := by abel
        _ = _ := by rw [e]; abel
    simp only [sharedR,Prod.mk.injEq] at h
    simp [Rdraw,encodeR,z,h.1,h.2.1,neg_sub]
  · have h := both_copies (k := sharedR) inv col (by intro s t; rw [fixed,fixed])
    refine invariant_push encodeR (both_involution inv) ?_ h ?_
    · rintro ⟨a,b,c,d,e⟩
      simp [Rcol]
    rintro ⟨⟨a,b,c,d⟩,⟨u,v,w,x⟩⟩ hz
    have hk : sharedR (a,b,c,d) = sharedR (u,v,w,x) := by
      by_contra hn
      exact hz (hc.supp _ _ hn)
    simp only [encodeR,colG,Rcol,sumEq a b c d u v w x hk]
  · have h := both_copies (k := sharedR) rowG_inv (rectangle_rows hp) (by
      rintro ⟨a,b,c,d⟩ ⟨u,v,w,x⟩
      simp only [rowG,sharedR,Prod.mk.injEq,neg_inj]
      constructor
      · rintro ⟨e,f,g⟩
        rw [f] at e
        exact ⟨add_right_cancel e,f,g⟩
      rintro ⟨e,f,g⟩
      exact ⟨by rw [e,f],f,g⟩)
    refine invariant_push encodeR (both_involution rowG_inv) ?_ h (fun _ _ => rfl)
    rintro ⟨a,b,c,d,e⟩
    simp [Rrow]
  · have h := second_copy col fixed
    refine invariant_push encodeR (F := fun z => (z.1,colG z.2)) (fun _ => rfl) ?_ h ?_
    · rintro ⟨a,b,c,d,e⟩
      simp [Rlast]
    rintro ⟨⟨a,b,c,d⟩,⟨u,v,w,x⟩⟩ hz
    have hk : sharedR (a,b,c,d) = sharedR (u,v,w,x) := by
      by_contra hn
      exact hz (hc.supp _ _ hn)
    have e := sumEq a b c d u v w x hk
    have z : w-b = c-b-(v-b) := by
      calc
        w-b = (w-c)+c-b := by abel
        _ = _ := by rw [e]; abel
    simp only [encodeR,colG,Rlast,z]

end GHZCross
end

/-! Exchange of the draws in the remaining encoded copy laws. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

lemma invariant_observation {Ω Γ : Type} [Fintype Ω] {p : Law Ω} {T : Ω → Ω}
    (inv : Function.Involutive T) (hi : Invariant p T) (F : Ω → Γ) :
    push p (fun x => F (T x)) = push p F := by
  let e : Equiv.Perm Ω := ⟨T,T,inv,inv⟩
  funext y
  have he := Equiv.sum_comp e (fun x => if F x = y then p x else 0)
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  change _ = (if F (T i) = y then p (T i) else 0)
  rw [hi]

variable {G : Type} [AddCommGroup G]
def swapU (u : Quad G) : Quad G :=
  (u.1+u.2.2.2,u.2.1+u.2.2.2,u.2.2.1+u.2.2.2,-u.2.2.2)
def swapV (z : Five G) : Five G :=
  (z.1+z.2.2.2.2,z.2.1,z.2.2.1+z.2.2.2.2,z.2.2.2.1-z.2.2.2.2,-z.2.2.2.2)
def swapP (z : Five G) : Five G :=
  (z.1+z.2.2.2.2,z.2.1,z.2.2.1-z.2.2.2.2,z.2.2.2.1-z.2.2.2.2,-z.2.2.2.2)
def switchE (z : Pair G) : Pair G := (z.1,-z.1-z.2)
def switchS (z : Triple G) : Triple G := (z.1,-z.1-z.2.1,z.2.2)

variable [Fintype G]

theorem S_switch {p : Law (Pair G)} (hs : Invariant p switchE) :
    Invariant (S p) switchS := by
  have h : Invariant (copies Prod.fst p) (fun z => (switchE z.1,z.2)) := by
    rintro ⟨s,t⟩
    simp only [copies,hs s,show (switchE s).1 = s.1 by rfl]
  refine invariant_push encodeS (F := fun z => (switchE z.1,z.2)) ?_ ?_ h (fun _ _ => rfl)
  · rintro ⟨⟨a,b⟩,s⟩
    simp [switchE]
  rintro ⟨a,b,c⟩
  simp [switchS]

theorem U_swap {μ : Law (Triple G)} (hp : Prob μ) : Invariant (U μ) swapU := by
  apply exchange hp sharedU encode
  · rintro ⟨x,y,z,d⟩
    simp [swapU]
  intro s t h
  have e := recover_U s t h
  have c := congrArg Prod.snd e
  change ((s.1+(t.1-s.1)),s.2.1+(t.1-s.1),s.2.2+(t.1-s.1)) = t at c
  rw [← c]
  simp [encode,swapU,neg_sub]

theorem V_swap {μ : Law (Triple G)} (hp : Prob μ) : Invariant (V μ) swapV := by
  have h : Prob (U μ) := push_prob (copies_coupling sharedU hp).prob encode
  apply exchange h sharedV encodeV
  · rintro ⟨x,y,z,d,e⟩
    simp [swapV]
  intro s t hk
  have e := congrArg Prod.snd (recover_V s t hk)
  change (s.1+(t.1-s.1),s.2.1,s.2.2.1+(t.1-s.1),s.2.2.2-(t.1-s.1)) = t at e
  rw [← e]
  simp [encodeV,swapV,neg_sub]

theorem P_swap {p : Law (Pair G)} (hp : Prob p) : Invariant (P p) swapP := by
  apply exchange (rectangle_prob hp) sharedP encodeV
  · rintro ⟨a,b,c,d,e⟩
    simp [swapP]
  intro s t hk
  have e := congrArg Prod.snd (recover_P s t hk)
  change (s.1+(t.1-s.1),s.2.1,s.2.2.1-(t.1-s.1),s.2.2.2-(t.1-s.1)) = t at e
  rw [← e]
  simp [encodeV,swapP,neg_sub]

end GHZCross
end

/-! Recover the entropy classes in the A row. -/
noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {G : Type} [AddCommGroup G] [Fintype G] {p : Law (Pair G)}

omit [AddCommGroup G] in
lemma column_marginals (hp : Prob p) :
    lft (push (S p) columns) = rgt p ∧ rgt (push (S p) columns) = rgt p := by
  unfold lft rgt
  rw [push_comp,push_comp]
  exact ⟨copy_projection hp Prod.fst encodeS _ Prod.snd false (by intros; rfl),
    copy_projection hp Prod.fst encodeS _ Prod.snd true (by intros; rfl)⟩

lemma xy_law (hp : Prob p) :
    push (auxiliaryInput p) xy = push p (fun z => (z.1+z.2,z.1)) := by
  unfold auxiliaryInput
  rw [push_comp]
  conv_rhs => rw [← (corners hp).2.1,push_comp]
  rfl

lemma qz_law (hp : Prob p) (hs : Invariant p switchE) :
    push (auxiliaryInput p) qz = push (S p) columns := by
  let f (s : Triple G) : Pair G := (s.2.2,-s.1-s.2.1)
  have hc : push (S p) f = push (S p) columns := by
    have inv : Function.Involutive (switchS (G := G)) := by
      rintro ⟨a,b,c⟩; simp [switchS]
    exact (invariant_observation inv (S_switch hs) (fun s => (s.2.2,s.2.1))).trans
      (invariant_observation (fun _ => rfl) (S_columns hp) columns)
  let g (u : Quad G) := qz (extra u)
  have he : (fun u => g (rowG u)) = (fun u => f (decodeG u).1) := by
    funext u
    simp only [g,f,rowG,extra,qz,decodeG,add_sub_cancel_left,Prod.mk.injEq,neg_add]
    constructor
    · trivial
    abel
  unfold auxiliaryInput
  rw [push_comp,← invariant_observation rowG_inv (rectangle_rows hp) g,he]
  exact (copy_projection (S_prob hp) columns encodeG _ f false (by intros; rfl)).trans hc

lemma outer_entropy (hp : Prob p) :
    H (auxiliaryInput p) = H (push (rectangle p) sharedP) := by
  let f (s : Triple G) : Triple G := (s.2.2+s.1,s.2.2,-s.2.1)
  let d (s : Triple G) : Triple G := (s.1-s.2.1,-s.2.2,s.2.1)
  have inv (s : Triple G) (_ : push (rectangle p) sharedP s ≠ 0) : d (f s) = s := by
    simp [d,f]
  have code := entropy_recode (push (rectangle p) sharedP) f d inv
  rw [push_comp] at code
  have move1 := invariant_observation (fun _ => rfl) (rectangle_columns hp)
    (fun u => f (sharedP u))
  have move2 := invariant_observation rowG_inv (rectangle_rows hp)
    (fun u => f (sharedP (colG u)))
  have eq : (fun u => f (sharedP (colG (rowG u)))) = extra := by
    funext u
    simp only [f,sharedP,colG,rowG,extra,Prod.mk.injEq,neg_add]
    exact ⟨by abel,by abel,by abel⟩
  rw [eq] at move2
  exact (congrArg H (move2.trans move1)).trans code

theorem xy_entropies (hp : Prob p) (hs : Invariant p switchE) :
    H (push (auxiliaryInput p) xy) = H p ∧
    H (lft (push (auxiliaryInput p) xy)) = H (rgt p) ∧
    H (rgt (push (auxiliaryInput p) xy)) = H (lft p) := by
  rw [xy_law hp]
  refine ⟨entropy_recode _ _ (fun z => (z.2,z.1-z.2)) (by
    rintro ⟨a,b⟩ _
    simp),?_,?_⟩
  · have inv : Function.Involutive (switchE (G := G)) := by
      rintro ⟨a,b⟩; simp [switchE]
    have he := invariant_observation inv hs (fun z => -z.2)
    have eq : (fun z : Pair G => -(switchE z).2) = fun z => z.1+z.2 := by
      funext z; simp [switchE,add_comm]
    rw [eq] at he
    unfold lft rgt
    rw [push_comp]
    exact (congrArg H he).trans (by
      rw [← push_comp p Prod.snd (fun x => -x)]
      exact entropy_recode _ _ Neg.neg (fun x _ => neg_neg x))
  · unfold rgt lft
    rw [push_comp]

omit [AddCommGroup G] in
lemma entropy_sides (hs : Invariant p Prod.swap) : H (rgt p) = H (lft p) :=
  congrArg H (invariant_observation (fun _ => rfl) hs Prod.fst)

theorem game_aux_formula (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap) :
    aux (auxiliaryInput p) =
      -550*H (push (rectangle p) sharedP) + 275*H (push (auxiliaryInput p) key) +
      906*H (lft p) - 38*H p +
      92*H (push (push (S p) columns) (fun t => t.1-t.2)) -
      73*H (push (push (S p) columns) (fun t => t.1+t.1+(t.2+t.2))) +
      67*H (push (S p) columns) -
      67*H (push (push (S p) columns) (fun t => t.1+t.2)) := by
  obtain ⟨h0,h1,h2⟩ := xy_entropies hp hs
  obtain ⟨hl,hr⟩ := column_marginals hp
  unfold aux fixedPart phi
  rw [h0,h1,h2,qz_law hp hs,hl,hr,outer_entropy hp,entropy_sides ht]
  ring

end GHZCross
end

/-! Game rows numbered as in Mack Grenfell's ghz-repetition v1.0.0,
lean/Linear.lean and check/game.ledger (MIT). The copy, auxiliary and
mutual information rows have concrete interpretations. The remaining
87 inequalities are explicit hypotheses. -/
noncomputable section
namespace GHZCross

def GameOther (h : ℕ → ℝ) : Prop :=
  0 ≤ h 9 - h 10 ∧
  0 ≤ h 11 - h 12 ∧
  0 ≤ h 7 - h 11 ∧
  0 ≤ h 7 - h 13 ∧
  0 ≤ 2 * h 1 - h 14 ∧
  0 ≤ 2 * h 1 - h 15 ∧
  0 ≤ 2 * h 1 - h 16 ∧
  0 ≤ 2 * h 1 - h 17 ∧
  0 ≤ h 18 + h 1 - h 14 ∧
  0 ≤ h 19 + h 1 - h 15 ∧
  0 ≤ h 20 + h 1 - h 17 ∧
  0 ≤ h 0 + h 21 - h 1 - h 22 ∧
  0 ≤ h 23 + h 24 - h 25 - h 26 ∧
  0 ≤ h 27 + h 28 - h 29 - h 30 ∧
  0 ≤ h 31 + h 32 - h 33 - h 34 ∧
  0 ≤ h 35 + h 18 - h 36 ∧
  0 ≤ h 37 + h 38 - h 39 - h 7 ∧
  0 ≤ h 40 + h 41 - h 42 ∧
  0 ≤ h 43 + h 44 - h 45 - h 46 ∧
  0 ≤ h 43 + h 47 - h 1 - h 46 ∧
  0 ≤ 2 * h 48 - h 20 - h 49 ∧
  0 ≤ 2 * h 50 - h 51 - h 52 ∧
  0 ≤ h 50 + h 53 - h 54 - h 55 ∧
  0 ≤ 2 * h 56 - h 57 - h 7 ∧
  0 ≤ h 45 + h 36 - h 35 - h 44 ∧
  0 ≤ h 58 + h 26 - h 59 - h 5 ∧
  0 ≤ 2 * h 60 - h 27 - h 61 ∧
  0 ≤ h 62 + h 25 - h 63 - h 24 ∧
  0 ≤ h 64 + h 11 - h 38 - h 7 ∧
  0 ≤ 2 * h 64 - h 65 - h 7 ∧
  0 ≤ h 66 + h 67 - h 0 - h 68 ∧
  0 ≤ 2 * h 69 - h 70 - h 64 ∧
  0 ≤ h 69 + h 71 - h 72 - h 64 ∧
  0 ≤ h 63 + h 73 - h 19 - h 62 ∧
  0 ≤ h 74 + h 75 - h 76 - h 77 ∧
  0 ≤ 2 * h 78 - h 79 - h 7 ∧
  0 ≤ h 80 + h 65 - h 4 - h 81 ∧
  0 ≤ 2 * h 39 - h 82 - h 38 ∧
  0 ≤ h 83 + h 77 - h 75 - h 9 ∧
  0 ≤ h 83 + h 84 - h 85 - h 9 ∧
  0 ≤ 2 * h 86 - h 87 - h 37 ∧
  0 ≤ h 3 + h 88 - h 89 - h 7 ∧
  0 ≤ h 89 + h 81 - h 80 - h 88 ∧
  0 ≤ h 10 + h 13 - h 84 - h 7 ∧
  0 ≤ 2 * h 46 - h 90 - h 68 ∧
  0 ≤ h 91 + h 12 - h 92 - h 11 ∧
  0 ≤ 2 * h 93 - h 94 - h 95 ∧
  0 ≤ 2 * h 14 - h 96 - h 67 ∧
  0 ≤ 2 * h 72 - h 93 - h 71 ∧
  0 ≤ 2 * h 15 - h 73 - h 31 ∧
  0 ≤ h 68 + h 34 - h 32 - h 5 ∧
  0 ≤ h 22 + h 90 - h 47 - h 23 ∧
  0 ≤ h 76 + h 97 - h 98 - h 74 ∧
  0 ≤ h 99 + h 100 - h 101 - h 102 ∧
  0 ≤ h 47 + h 96 - h 18 - h 90 ∧
  0 ≤ h 52 + h 9 - h 78 - h 7 ∧
  0 ≤ h 52 + h 55 - h 56 - h 7 ∧
  0 ≤ h 29 + h 41 - h 103 ∧
  0 ≤ h 95 + h 70 - h 93 - h 71 ∧
  0 ≤ h 103 + h 104 - h 41 - h 60 ∧
  0 ≤ h 51 + h 30 - h 27 - h 69 ∧
  0 ≤ h 16 + h 82 - h 104 - h 64 ∧
  0 ≤ 2 * h 16 - h 104 - h 50 ∧
  0 ≤ h 54 + h 105 - h 28 - h 83 ∧
  0 ≤ h 17 + h 49 - h 48 - h 53 ∧
  0 ≤ 2 * h 17 - h 48 - h 83 ∧
  0 ≤ h 42 + h 104 - h 41 - h 86 ∧
  0 ≤ h 59 + h 102 - h 100 - h 58 ∧
  0 ≤ h 61 + h 92 - h 106 - h 91 ∧
  0 ≤ h 101 + h 33 - h 21 - h 99 ∧
  0 ≤ h 98 + h 27 - h 29 - h 97 ∧
  0 ≤ h 106 + h 85 - h 105 - h 52 ∧
  0 ≤ 2 * h 1 - h 57 ∧
  0 ≤ h 1 + h 108 - h 4 ∧
  0 ≤ h 108 + h 1 - h 110 ∧
  0 ≤ h 40 + h 1 - h 110 ∧
  0 ≤ h 4 + h 111 - h 109 - h 6 ∧
  0 ≤ 2 * h 109 - h 108 - h 112 ∧
  0 ≤ h 94 + h 110 - h 108 - h 113 ∧
  0 ≤ 2 * h 112 - h 109 - h 8 ∧
  0 ≤ 2 * h 57 - h 114 - h 66 ∧
  0 ≤ h 115 + h 114 - h 40 - h 116 ∧
  0 ≤ h 110 + h 114 - h 40 - h 111 ∧
  0 ≤ h 114 + h 87 - h 40 - h 107 ∧
  0 ≤ 2 * h 66 - h 43 - h 3 ∧
  0 ≤ h 79 + h 116 - h 115 - h 66 ∧
  0 ≤ h 107 + h 113 - h 87 - h 6

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 18000 in
theorem game_linear_losses (h : ℕ → ℝ)
    (r1 : 0 = h 2 - 2 * h 0 + h 1)
    (r2 : 0 = h 3 - 2 * h 2 + h 4)
    (r3 : 0 = h 5 - 2 * h 3 + h 6)
    (r4 : 0 = h 7 - 2 * h 3 + h 8)
    (rest : GameOther h) :
    306218 * (2 * h 1 - h 4) + 1103138 * h 0 +
    16 * (- 550 * h 6 + 275 * h 107 + 906 * h 1 - 38 * h 0 + 92 * h 94 - 73 * h 108 + 67 * h 4 - 67 * h 109) ≤ 2007148 * h 1 := by
  obtain ⟨r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93⟩ := rest
  linear_combination
    559578 * r1 + 279789 * r2 + 95356 * r3 + 29150 * r4 + 6600 * r5
    + 6600 * r6 + 2200 * r7 + 6600 * r8 + 47678 * r9 + 47678 * r10
    + 41800 * r11 + 13200 * r12 + 14426 * r13 + 47678 * r14 + 6600 * r15
    + 47678 * r16 + 47678 * r17 + 6600 * r18 + 47678 * r19 + 16626 * r20
    + 4400 * r21 + 8800 * r22 + 16626 * r23 + 16626 * r24 + 6600 * r25
    + 6600 * r26 + 6600 * r27 + 3300 * r28 + 16626 * r29 + 47678 * r30
    + 6600 * r31 + 47678 * r32 + 2200 * r33 + 2475 * r34 + 31052 * r35
    + 1650 * r36 + 3300 * r37 + 47678 * r38 + 6600 * r39 + 3300 * r40
    + 2475 * r41 + 2200 * r42 + 6600 * r43 + 6600 * r44 + 4400 * r45
    + 2475 * r46 + 2475 * r47 + 6600 * r48 + 16626 * r49 + 6600 * r50
    + 1650 * r51 + 31052 * r52 + 1650 * r53 + 47678 * r54 + 47678 * r55
    + 47678 * r56 + 6600 * r57 + 47678 * r58 + 31052 * r59 + 6600 * r60
    + 6600 * r61 + 13200 * r62 + 1650 * r63 + 13200 * r64 + 6600 * r65
    + 2200 * r66 + 19800 * r67 + 6600 * r68 + 6600 * r69 + 6600 * r70
    + 8800 * r71 + 47678 * r72 + 6600 * r73 + 47678 * r74 + 6600 * r75
    + 6600 * r76 + 185212 * r79 + 58546 * r80 + 1100 * r81 + 85456 * r82
    + 86378 * r83 + 58300 * r84 + 178 * r85 + 29150 * r86 + 94256 * r87
    + 3300 * r88 + 86378 * r89 + 4578 * r90 + 33252 * r91 + 3300 * r92
    + 178 * r93

variable {G : Type} [AddCommGroup G] [Fintype G]

def gameVars (p : Law (Pair G)) (rest : ℕ → ℝ) : ℕ → ℝ
  | 0 => H p
  | 1 => H (lft p)
  | 2 => H (S p)
  | 3 => H (rectangle p)
  | 4 => H (push (S p) columns)
  | 5 => H (P p)
  | 6 => H (push (rectangle p) sharedP)
  | 7 => H (R p)
  | 8 => H (push (rectangle p) sharedR)
  | 94 => H (push (push (S p) columns) (fun t => t.1 - t.2))
  | 107 => H (push (auxiliaryInput p) key)
  | 108 => H (push (push (S p) columns) (fun t => t.1+t.1+(t.2+t.2)))
  | 109 => H (push (push (S p) columns) (fun t => t.1+t.2))
  | i => rest i

def columnMI (p : Law (Pair G)) :=
  H (lft (push (S p) columns)) + H (rgt (push (S p) columns)) - H (push (S p) columns)

variable {p : Law (Pair G)}

omit [AddCommGroup G] in
lemma column_nonneg (hp : Prob p) : 0 ≤ columnMI p := by
  let k (_ : G) := ()
  let q := push (S p) columns
  have inv : Invariant q Prod.swap :=
    invariant_push columns (F := colS) (fun _ => rfl) (fun _ => rfl) (S_columns hp) (fun _ _ => rfl)
  have hc : Coupling k q := ⟨push_prob (S_prob hp) columns,fun x y => inv (y,x),
    fun _ _ h => False.elim (h rfl)⟩
  have h := cmi_nonneg hc
  have he : H (push (first q) k) = 0 := by
    have mass : push (first q) k () = 1 := by simpa [k,push] using (first_prob hc).2
    simp [H,mass]
  have e : lft q = first q := (push_first q id).symm.trans (push_id _)
  have e' : rgt q = first q := (push_second hc id).symm.trans (push_id _)
  have es : second q = first q := by
    funext y
    exact Finset.sum_congr rfl fun x _ => hc.swap x y
  unfold sharedCMI at h
  rw [he,sub_zero,es] at h
  change 0 ≤ H (lft q) + H (rgt q) - H q
  rwa [e,e']

def StationaryRows (G : Type) [AddCommGroup G] [Fintype G] :=
  ∀ (a b : Law (Pair G)) (m n : Law (Triple G)),
    Best key xy qz a b m → Best key xy qz (flipLaw a) b n →
    admissible m → admissible n → crossedSample m = copies key n →
    crossedSample n = copies key m → ∃ w, Tail (observations m n w)

/- Conditional form of the proposition with both information losses.
The two remaining sets of entropy-row hypotheses are exhibited above. -/
set_option maxHeartbeats 2000000 in
theorem game_with_losses (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) (stat : StationaryRows G)
    (game : ∃ w, GameOther (gameVars p w)) :
    551569*H p + 153109*columnMI p + 2200*iStar (auxiliaryInput p) ≤ 1003574*H (lft p) := by
  obtain ⟨w,hw⟩ := game
  obtain ⟨cs,cg⟩ := rectangle_copies hp
  obtain ⟨cp,cr⟩ := rectangle_extensions hp
  have e := game_linear_losses (gameVars p w)
    (by simp only [gameVars]; linarith only [cs])
    (by simp only [gameVars]; linarith only [cg])
    (by simp only [gameVars]; linarith only [cp])
    (by simp only [gameVars]; linarith only [cr]) hw
  simp only [gameVars] at e
  have a := extra_row_transfer stat hp sec
  rw [game_aux_formula hp hs ht] at a
  obtain ⟨l,r⟩ := column_marginals hp
  unfold columnMI
  rw [l,r,entropy_sides ht]
  linarith only [a,e]

theorem game_entropy (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) (stat : StationaryRows G)
    (game : ∃ w, GameOther (gameVars p w)) :
    551569*H p ≤ 1003574*H (lft p) := by
  linarith only [game_with_losses hp hs ht sec stat game, column_nonneg hp,
    (crossing_gain (extra_prob hp)).2]

end GHZCross
end

namespace GHZCross
#print axioms copies_entropy
#print axioms entropy_bound
#print axioms best_pair
#print axioms unique_maximum
#print axioms crossing_lemma
#print axioms cmi_eq_zero_iff
#print axioms crossing_loss
#print axioms iStar_at_max
#print axioms fair_prob
#print axioms fair_law
#print axioms crossing_symmetry
#print axioms row_symmetry
#print axioms averaged_xy
#print axioms carry_sections
#print axioms aux_transfer
#print axioms reduction
#print axioms copy_equations
#print axioms encoded_symmetry
#print axioms entropy_recode
#print axioms encoded_rows
#print axioms stationary_linear
#print axioms stationary_from_tail
#print axioms auxiliary_from_tail
#print axioms rectangle_copies
#print axioms corners
#print axioms extra_sections
#print axioms extra_row_transfer
#print axioms rectangle_extensions
#print axioms rectangle_columns
#print axioms rectangle_rows
#print axioms R_symmetries
#print axioms invariant_observation
#print axioms S_switch
#print axioms U_swap
#print axioms V_swap
#print axioms P_swap
#print axioms game_aux_formula
#print axioms game_linear_losses
#print axioms column_nonneg
#print axioms game_with_losses
#print axioms game_entropy
#print axioms S_columns
#print axioms qz_law
#print axioms outer_entropy
#print axioms xy_entropies
#print axioms maximizing_crossing
#print axioms maxima_equal
#print axioms crossing_gain
#print axioms iStar_zero_iff
end GHZCross
