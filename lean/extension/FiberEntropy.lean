import GHZCrossing

/-! Entropy on finite observations. Dependencies and equivalences need
only hold on positive atoms. The comparison law for submodularity is
the image of two conditionally independent draws over a common factor. -/

noncomputable section
open scoped Classical
open Finset
namespace GHZCross

variable {Ω A B C D : Type} [Fintype Ω] {p : Law Ω}

def Determines (p : Law Ω) (f : Ω → A) (g : Ω → B) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → f x = f y → g x = g y

lemma fiber_le (hp : Prob p) {f : Ω → A} {g : Ω → B} (h : Determines p f g)
    {x : Ω} (hx : 0 < p x) : push p f (f x) ≤ push p g (g x) := by
  apply sum_le_sum
  intro y _
  rcases (hp.1 y).eq_or_lt with hy|hy
  · simp [← hy]
  by_cases e : f y = f x
  · simp [e,h y x hy hx e]
  simp only [ite_eq_right e]
  split
  · exact hy.le
  · exact le_rfl

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma H_fibers (p : Law Ω) (f : Ω → A) :
    H (push p f) = -∑ x, p x * Real.log (push p f (f x)) := by
  simp only [H, Real.negMulLog_eq_neg, sum_neg_distrib]
  rw [push_expect p f (fun y => Real.log (push p f y))]

lemma H_mono (hp : Prob p) {f : Ω → A} {g : Ω → B} (h : Determines p f g) :
    H (push p g) ≤ H (push p f) := by
  rw [H_fibers,H_fibers,neg_le_neg_iff]
  apply sum_le_sum
  intro x _
  rcases (hp.1 x).eq_or_lt with hx|hx
  · simp only [← hx,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (hx.trans_le (push_ge hp f x)) (fiber_le hp h hx)) hx.le

lemma H_congr (hp : Prob p) {f : Ω → A} {g : Ω → B}
    (h : ∀ x y, 0 < p x → 0 < p y → (f x = f y ↔ g x = g y)) :
    H (push p f) = H (push p g) :=
  le_antisymm (H_mono hp fun x y hx hy => (h x y hx hy).mpr)
    (H_mono hp fun x y hx hy => (h x y hx hy).mp)

lemma gibbs {q : Law Ω} (hp : Prob p) (hq : Prob q)
    (supp : ∀ x, 0 < p x → 0 < q x) :
    H p ≤ -∑ x, p x * Real.log (q x) := by
  calc
    _ ≤ ∑ x, (-(p x * Real.log (q x)) + (q x - p x)) := by
      apply sum_le_sum
      intro x _
      rcases (hp.1 x).eq_or_lt with hz|hx
      · simpa only [← hz,Real.negMulLog_zero,zero_mul,neg_zero,zero_add,sub_zero]
          using hq.1 x
      have hq' := supp x hx
      have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hx)) hx.le
      rw [Real.log_div hq'.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at g
      rw [Real.negMulLog_eq_neg]
      linarith only [g]
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,hq.2,hp.2,sub_self,add_zero,sum_neg_distrib]

omit [Fintype A] [Fintype B] [Fintype C] in
lemma copy_image_mass (hp : Prob p) {f : Ω → A} {g : Ω → B} {k : Ω → C}
    (hf : Determines p f k) (hg : Determines p g k) {x : Ω} (hx : 0 < p x) :
    push (copies k p) (fun z => (f z.1,g z.2)) (f x,g x) =
      push p f (f x) * push p g (g x) / push p k (k x) := by
  unfold push
  rw [Fintype.sum_prod_type,div_eq_mul_inv,sum_mul,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro z _
  rcases (hp.1 y).eq_or_lt with hy|hy
  · simp [copies,← hy]
  rcases (hp.1 z).eq_or_lt with hz|hz
  · simp [copies,← hz]
  by_cases e : f y = f x
  · by_cases d : g z = g x
    · simp [copies,e,d,hf y x hy hx e,hg z x hz hx d,push,div_eq_mul_inv]
    · simp [d]
  simp [e]

lemma H_common (hp : Prob p) {f : Ω → A} {g : Ω → B} {k : Ω → C}
    (hf : Determines p f k) (hg : Determines p g k) :
    H (push p (fun x => (f x,g x))) ≤ H (push p f) + H (push p g) - H (push p k) := by
  let pair := fun x => (f x,g x)
  let q := push (copies k p) (fun z => (f z.1,g z.2))
  have pos (x : Ω) (hx : 0 < p x) : 0 < q (pair x) := by
    unfold q pair
    rw [copy_image_mass hp hf hg hx]
    exact div_pos (mul_pos (hx.trans_le (push_ge hp f x)) (hx.trans_le (push_ge hp g x)))
      (hx.trans_le (push_ge hp k x))
  have supp : ∀ z, 0 < push p pair z → 0 < q z := by
    intro z hz
    by_contra h
    apply hz.not_ge
    apply sum_nonpos
    intro x _
    split
    next e =>
      rcases (hp.1 x).eq_or_lt with hx|hx
      · exact hx.ge
      exact False.elim (h (e ▸ pos x hx))
    exact le_rfl
  refine (gibbs (push_prob hp pair) (push_prob (copies_coupling k hp).prob _) supp).trans_eq ?_
  rw [push_expect p pair (fun y => Real.log (q y)),H_fibers,H_fibers,H_fibers]
  rw [← neg_add, neg_sub_neg, ← neg_sub, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rcases (hp.1 x).eq_or_lt with hx|hx
  · simp only [← hx,zero_mul,add_zero,sub_zero]
  have a := hx.trans_le (push_ge hp f x)
  have b := hx.trans_le (push_ge hp g x)
  have c := hx.trans_le (push_ge hp k x)
  unfold q pair
  rw [copy_image_mass hp hf hg hx,Real.log_div (mul_pos a b).ne' c.ne',
    Real.log_mul a.ne' b.ne',mul_sub,mul_add]

lemma H_row (hp : Prob p) {f : Ω → A} {g : Ω → B} {k : Ω → C} {j : Ω → D}
    (hf : Determines p f k) (hg : Determines p g k)
    (hj : Determines p (fun x => (f x,g x)) j) :
    0 ≤ H (push p f) + H (push p g) - H (push p k) - H (push p j) :=
  sub_nonneg.mpr ((H_mono hp hj).trans (H_common hp hf hg))

end GHZCross
