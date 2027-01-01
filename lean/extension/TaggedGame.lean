import GHZCrossing
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! From the certificate inequality to the repeated binary game.
Use the uniform law of *all* zero-sum triples on the joint tagged section.
Counting the ordered triples coming from wins suffices for a lower bound. -/
noncomputable section
open scoped Classical
open Finset GHZCross
namespace TaggedGame

variable {X : Type} [Fintype X]
def uniform (s : Finset X) : Law X := fun x => if x ∈ s then (s.card : ℝ)⁻¹ else 0

lemma uniform_prob {s : Finset X} (hs : s.Nonempty) : Prob (uniform s) := by
  have pos : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  refine ⟨fun x => ?_,?_⟩
  · unfold uniform
    split <;> positivity
  · simp [uniform,pos.ne']

lemma uniform_H {s : Finset X} (hs : s.Nonempty) :
    H (uniform s) = Real.log s.card := by
  have pos : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  unfold H
  rw [← sum_subset (subset_univ s) (fun x _ hx => by simp [uniform,hx])]
  calc
    _ = ∑ _x ∈ s, (s.card : ℝ)⁻¹ * Real.log s.card := by
      apply sum_congr rfl
      intro x hx
      simp [uniform,hx,Real.negMulLog_eq_neg]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

lemma log_bound {s : Finset X} (hs : s.Nonempty) {p : Law X} (hp : Prob p)
    (supp : ∀ x, 0 < p x → x ∈ s) : H p ≤ Real.log s.card := by
  have pos : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hq := uniform_prob hs
  calc
    _ ≤ ∑ x, (p x * Real.log s.card + (uniform s x - p x)) := by
      apply sum_le_sum
      intro x _
      rcases (hp.1 x).eq_or_lt with hz|hx
      · simpa only [← hz,Real.negMulLog_zero,zero_mul,zero_add,sub_zero] using hq.1 x
      have v : 0 < (s.card : ℝ)⁻¹ := inv_pos.mpr pos
      have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos v hx)) hx.le
      rw [Real.log_div v.ne' hx.ne',Real.log_inv,mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at g
      rw [uniform,ite_eq_left (supp x hx),Real.negMulLog_eq_neg]
      linarith only [g]
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hp.2,hq.2]; ring

variable {G : Type} [Fintype G] [AddCommGroup G]

def pairs (s : Finset G) : Finset (Pair G) :=
  univ.filter fun z => z.1 ∈ s ∧ z.2 ∈ s ∧ third z ∈ s

@[simp] lemma inside (s : Finset G) (z : Pair G) :
    z ∈ pairs s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ third z ∈ s := by simp [pairs]

lemma switch (s : Finset G) : Invariant (uniform (pairs s)) switchE := by
  rintro ⟨x,y⟩
  have h : -x - (-x-y) = y := by abel
  simp [uniform,switchE,third,h,and_comm]

lemma flip (s : Finset G) : Invariant (uniform (pairs s)) Prod.swap := by
  rintro ⟨x,y⟩
  have h : -x-y = -y-x := by abel
  simp [uniform,third,h,and_left_comm]

lemma support (s : Finset G) (f : Pair G → G)
    (hf : ∀ z ∈ pairs s, f z ∈ s) :
    ∀ x, 0 < push (uniform (pairs s)) f x → x ∈ s := by
  intro x hx
  by_contra h
  have e : push (uniform (pairs s)) f x = 0 := by
    apply sum_eq_zero
    intro z _
    by_cases hz : z ∈ pairs s
    · have d : f z ≠ x := fun eq => h (eq ▸ hf z hz)
      simp [d]
    simp [uniform,hz]
  exact hx.ne' e

def EntropyClaim (G : Type) [Fintype G] [AddCommGroup G] : Prop :=
  ∀ p : Law (Pair G), Prob p → Invariant p switchE → Invariant p Prod.swap →
    winningSections p → 551569 * H p ≤ 1003574 * H (lft p)

lemma card_bound (h : EntropyClaim G) (s : Finset G) (hs : s.Nonempty)
    (inj : ∀ x ∈ s, ∀ y ∈ s, x+x = y+y → x = y) (hh : (pairs s).Nonempty) :
    551569 * Real.log (pairs s).card ≤ 1003574 * Real.log s.card := by
  have prob := uniform_prob hh
  have fst := support s Prod.fst (fun z hz => ((inside s z).mp hz).1)
  have sec (f : Pair G → G) (hf : ∀ z ∈ pairs s, f z ∈ s) :
      IsSection (push (uniform (pairs s)) f) := by
    intro x y hx hy
    exact inj x (support s f hf x hx) y (support s f hf y hy)
  have ans := h _ prob (switch s) (flip s)
    ⟨sec _ (fun z hz => ((inside s z).mp hz).1),
     sec _ (fun z hz => ((inside s z).mp hz).2.1),
     sec _ (fun z hz => ((inside s z).mp hz).2.2)⟩
  rw [uniform_H hh] at ans
  exact ans.trans (mul_le_mul_of_nonneg_left (log_bound hs (push_prob prob Prod.fst) fst)
    (by norm_num))

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Strategy (n : ℕ) := Fin 3 → Bits n → Bits n
variable {n k : ℕ}

def challenge (u v : Bits n) : Bits n := fun i => u i ^^ v i

def Wins (s : Strategy n) (u v : Bits n) : Prop :=
  ∀ i, ((s 0 u i ^^ s 1 v i) ^^ s 2 (challenge u v) i) = (u i || v i)

def won (s : Strategy n) := univ.filter fun z : Pair (Bits n) => Wins s z.1 z.2

abbrev C := ZMod 4
def mark : Fin 3 → C × C
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (3,3)

def digit (q a : Bool) : C := (if q then 1 else 0) + (if a then 2 else 0)

lemma win_bit (x y u v w : Bool) (h : ((u ^^ v) ^^ w) = (x || y)) :
    digit x u + digit y v + digit (x ^^ y) w = 0 := by
  revert x y u v w
  decide

lemma recover_bit (x y u v : Bool) (h : digit x u + digit x u = digit y v + digit y v) :
    x = y := by revert x y u v; decide

lemma recover_mark (i j : Fin 3) (h : mark i + mark i = mark j + mark j) :
    i = j := by revert i j; decide

abbrev Packet (n k : ℕ) := (Fin k → Fin n → C) × (C × C)
abbrev Code (n k : ℕ) := Fin 3 × (Fin k → Bits n)
def pack (s : Strategy n) (z : Code n k) : Packet n k :=
  (fun t i => digit (z.2 t i) (s z.1 (z.2 t) i), mark z.1)

theorem recover (s : Strategy n) (z w : Code n k)
    (h : pack s z + pack s z = pack s w + pack s w) : z = w := by
  refine Prod.ext (recover_mark _ _ (congrArg Prod.snd h)) ?_
  funext t i
  exact recover_bit _ _ (s z.1 (z.2 t) i) (s w.1 (w.2 t) i)
    (congrArg (fun p : Packet n k => p.1 t i) h)

def alphabet (s : Strategy n) (k : ℕ) : Finset (Packet n k) := univ.image (pack s)

lemma alphabet_card (s : Strategy n) (k : ℕ) :
    (alphabet s k).card = 3 * (2 ^ n) ^ k := by
  have inj : Function.Injective (pack (k:=k) s) :=
    fun x y e => recover s x y (by rw [e])
  simp [alphabet,card_image_of_injective _ inj,Code,Bits]

lemma alpha_inj (s : Strategy n) (k : ℕ) :
    ∀ x ∈ alphabet s k, ∀ y ∈ alphabet s k, x+x = y+y → x = y := by
  intro x hx y hy h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  rw [recover s a b h]

def send (s : Strategy n) (w : Fin k → ↥(won s)) : Pair (Packet n k) :=
  (pack s (0,fun t => (w t).1.1),pack s (1,fun t => (w t).1.2))

lemma send_mem (s : Strategy n) (w : Fin k → ↥(won s)) :
    send s w ∈ pairs (alphabet s k) := by
  let c : Code n k := (2,fun t => challenge (w t).1.1 (w t).1.2)
  have e : (send s w).1 + (send s w).2 + pack s c = 0 := by
    apply Prod.ext
    · funext t i
      have h : Wins s (w t).1.1 (w t).1.2 := (mem_filter.mp (w t).2).2
      exact win_bit _ _ _ _ _ (h i)
    · change mark 0 + mark 1 + mark 2 = 0
      decide
  have f : pack s c = third (send s w) := by
    rw [eq_neg_of_add_eq_zero_right e,third]; abel
  rw [inside]
  exact ⟨mem_image_of_mem _ (mem_univ (0,fun t => (w t).1.1)),
    mem_image_of_mem _ (mem_univ (1,fun t => (w t).1.2)),mem_image.mpr ⟨c,mem_univ _,f⟩⟩

lemma send_inj (s : Strategy n) : Function.Injective (send (k:=k) s) := by
  intro x y h
  have a := recover s (k:=k) (0,fun t => (x t).1.1) (0,fun t => (y t).1.1)
    (congrArg (fun z => z.1 + z.1) h)
  have b := recover s (k:=k) (1,fun t => (x t).1.2) (1,fun t => (y t).1.2)
    (congrArg (fun z => z.2 + z.2) h)
  funext t
  exact Subtype.ext (Prod.ext (congrFun (congrArg Prod.snd a) t) (congrFun (congrArg Prod.snd b) t))

lemma many (s : Strategy n) (k : ℕ) :
    (won s).card ^ k ≤ (pairs (alphabet s k)).card := by
  have h := card_le_card (show univ.image (send (k:=k) s) ⊆ pairs (alphabet s k) by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact send_mem s w)
  simpa only [card_image_of_injective _ (send_inj s),card_univ,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_fin] using h

/-- The only analytical input is the certificate inequality on finite
arrays, at every blocking length. -/
theorem log_wins (s : Strategy n) (hw : 0 < (won s).card)
    (entropy : ∀ k, EntropyClaim (Packet n k)) :
    551569 * Real.log (won s).card ≤ 1003574 * n * Real.log 2 := by
  have pos : 0 < ((won s).card : ℝ) := by exact_mod_cast hw
  have estimate (k : ℕ) :
      (k : ℝ) * (551569 * Real.log (won s).card - 1003574 * n * Real.log 2) ≤
      1003574 * Real.log 3 := by
    have hh := card_pos.mp ((pow_pos hw k).trans_le (many s k))
    have ha : (alphabet s k).Nonempty := card_pos.mp (by rw [alphabet_card]; positivity)
    have h := card_bound (entropy k) _ ha (alpha_inj s k) hh
    have m : ((won s).card : ℝ)^k ≤ (pairs (alphabet s k)).card := by
      exact_mod_cast many s k
    have low := Real.log_le_log (pow_pos pos k) m
    rw [alphabet_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
    rw [Real.log_pow] at low
    norm_num at h
    linarith only [h,low]
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (1003574 * Real.log 3 /
    (551569 * Real.log (won s).card - 1003574 * n * Real.log 2))
  exact (not_lt.mpr (estimate k)) ((div_lt_iff₀ (sub_pos.mpr bad)).mp hk)

theorem wins_bound (s : Strategy n) (entropy : ∀ k, EntropyClaim (Packet n k)) :
    (won s).card ^ 551569 ≤ 2 ^ (1003574*n) := by
  rcases Nat.eq_zero_or_pos (won s).card with e|hw
  · rw [e,zero_pow (by decide : 551569 ≠ 0)]
    exact Nat.zero_le _
  have pos : 0 < ((won s).card : ℝ) := by exact_mod_cast hw
  have cmp : ((won s).card : ℝ)^551569 ≤ (2:ℝ)^(1003574*n) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Nat.cast_mul]
    simpa only [Nat.cast_ofNat] using log_wins s hw entropy
  exact_mod_cast cmp

def value (n : ℕ) := univ.sup fun s : Strategy n => (won s).card

theorem maximum_bound (n : ℕ) (entropy : ∀ k, EntropyClaim (Packet n k)) :
    (value n) ^ 551569 ≤ 2 ^ (1003574*n) := by
  obtain ⟨s,_,e⟩ := exists_mem_eq_sup univ (univ_nonempty : (univ : Finset (Strategy n)).Nonempty)
    (fun s => (won s).card)
  rw [value,e]
  exact wins_bound s entropy

#print axioms maximum_bound

end TaggedGame
