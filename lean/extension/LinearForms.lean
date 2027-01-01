import FiberEntropy

/-! Linear observations, with five slots and trailing zeroes. Arithmetic
on the row indices is executable with the kernel's natural number rules.
The ambient group only needs to be killed by four. -/

noncomputable section
namespace GHZCross

class Four (G : Type) [AddCommGroup G] : Prop where
  kill (x : G) : (4 : ℕ) • x = 0

namespace Cert

abbrev Row := Five ℕ
abbrev Mat := Five Row

def plus (u v : Row) : Row :=
  ((u.1+v.1)%4, (u.2.1+v.2.1)%4, (u.2.2.1+v.2.2.1)%4,
   (u.2.2.2.1+v.2.2.2.1)%4, (u.2.2.2.2+v.2.2.2.2)%4)

def times (n : ℕ) (u : Row) : Row :=
  (n*u.1%4, n*u.2.1%4, n*u.2.2.1%4, n*u.2.2.2.1%4, n*u.2.2.2.2%4)

def subRow (m : Mat) (r : Row) : Row :=
  plus (plus (plus (plus (times r.1 m.1) (times r.2.1 m.2.1))
    (times r.2.2.1 m.2.2.1)) (times r.2.2.2.1 m.2.2.2.1))
    (times r.2.2.2.2 m.2.2.2.2)

variable {G : Type} [AddCommGroup G]

def dot (r : Row) (x : Five G) :=
  r.1 • x.1 + r.2.1 • x.2.1 + r.2.2.1 • x.2.2.1 +
    r.2.2.2.1 • x.2.2.2.1 + r.2.2.2.2 • x.2.2.2.2

def act (m : Mat) (x : Five G) : Five G :=
  (dot m.1 x, dot m.2.1 x, dot m.2.2.1 x, dot m.2.2.2.1 x, dot m.2.2.2.2 x)

variable [Four G]

lemma reduce_four (x : G) (n : ℕ) : (n%4) • x = n • x := by
  conv_rhs => rw [← Nat.mod_add_div n 4, add_smul, Nat.mul_comm 4, mul_smul,
    Four.kill, smul_zero, add_zero]

lemma three (x : G) : (3 : ℕ) • x = -x := by
  apply eq_neg_of_add_eq_zero_left
  exact (succ_nsmul x 3).symm.trans (Four.kill x)

lemma dot_plus (r s : Row) (x : Five G) : dot (plus r s) x = dot r x + dot s x := by
  simp only [plus,dot,reduce_four,add_smul]
  abel

lemma dot_times (n : ℕ) (r : Row) (x : Five G) : dot (times n r) x = n • dot r x := by
  simp only [times,dot,reduce_four,mul_smul,smul_add]

lemma dot_sub (m : Mat) (r : Row) (x : Five G) :
    dot (subRow m r) x = dot r (act m x) := by
  simp only [subRow,dot_plus,dot_times]
  rfl

def Out (G : Type) : List Row → Type
  | [] => Unit
  | _ :: rs => G × Out G rs

instance outFinite (G : Type) [Fintype G] : (rs : List Row) → Fintype (Out G rs)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: rs =>
    letI := outFinite G rs
    inferInstanceAs (Fintype (G × Out G rs))

def view : (rs : List Row) → Five G → Out G rs
  | [], _ => ()
  | r :: rs, x => (dot r x, view rs x)

def All (p : Row → Prop) : List Row → Prop
  | [] => True
  | r :: rs => p r ∧ All p rs

omit [Four G] in
lemma view_eq (rs : List Row) (x y : Five G) :
    view rs x = view rs y ↔ All (fun r => dot r x = dot r y) rs := by
  induction rs with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons r rs ih =>
    change (dot r x,view rs x) = (dot r y,view rs y) ↔ _ ∧ _
    rw [Prod.mk.injEq,ih]

lemma view_act (m : Mat) (rs : List Row) (x y : Five G) :
    view (rs.map (subRow m)) x = view (rs.map (subRow m)) y ↔
      view rs (act m x) = view rs (act m y) := by
  induction rs with
  | nil => exact Iff.rfl
  | cons r rs ih =>
    change (dot (subRow m r) x,view (rs.map (subRow m)) x) =
        (dot (subRow m r) y,view (rs.map (subRow m)) y) ↔
      (dot r (act m x),view rs (act m x)) = (dot r (act m y),view rs (act m y))
    rw [Prod.mk.injEq,Prod.mk.injEq,dot_sub,dot_sub,ih]

/-- Abstract proof language. Closure under addition, negation and
section recovery suffices. No completeness of the span search is used. -/
structure Rules (k : Row → Prop) : Prop where
  add {r s : Row} : k r → k s → k (plus r s)
  neg {r : Row} : k r → k (times 3 r)
  dbl {r : Row} : k r → k (plus r r)

def Derive (sec left right out : List Row) : Prop :=
  ∀ (k : Row → Prop), Rules k → All (fun r => k (plus r r) → k r) sec →
    All k left → All k right → All k out

variable {Ω : Type} [Fintype Ω] [Fintype G]

/-- Two laws, with their entropies averaged after observation. -/
structure Model (Ω G : Type) [Fintype Ω] where
  p : Bool → Law Ω
  prob : ∀ b, Prob (p b)
  coords : Ω → Five G

def obs (L : Model Ω G) (rs : List Row) (x : Ω) := view rs (L.coords x)

def avg (f : Bool → ℝ) := (f false + f true) / 2

def value (L : Model Ω G) (rs : List Row) :=
  avg fun b => H (push (L.p b) (obs L rs))

def Safe (L : Model Ω G) (r : Row) :=
  ∀ b, IsSection (push (L.p b) (fun x => dot r (L.coords x)))

variable {L : Model Ω G} {sec a b c j : List Row}

omit [Fintype G] in
lemma recover (hs : All (Safe L) sec) (h : Derive sec a b c) (i : Bool)
    (x y : Ω) (hx : 0 < L.p i x) (hy : 0 < L.p i y)
    (ha : obs L a x = obs L a y) (hb : obs L b x = obs L b y) :
    obs L c x = obs L c y := by
  let k := fun r => dot r (L.coords x) = dot r (L.coords y)
  have hadd {r s} (hr : k r) (ht : k s) : k (plus r s) := by
    unfold k at *
    rw [dot_plus,dot_plus,hr,ht]
  have rule : Rules k := ⟨hadd,by
    intro r e
    unfold k at *
    rw [dot_times,dot_times,e],fun e => hadd e e⟩
  have sections : All (fun r => k (plus r r) → k r) sec := by
    clear h
    induction sec with
    | nil => trivial
    | cons r rs ih =>
      refine ⟨?_,ih hs.2⟩
      intro e
      apply hs.1 i _ _ (hx.trans_le (push_ge (L.prob i) _ x))
        (hy.trans_le (push_ge (L.prob i) _ y))
      unfold k at e
      rwa [dot_plus,dot_plus] at e
  exact (view_eq _ _ _).mpr (h k rule sections ((view_eq _ _ _).mp ha) ((view_eq _ _ _).mp hb))

lemma ordinary (hs : All (Safe L) sec) (ha : Derive sec a [] c) (hb : Derive sec b [] c)
    (hj : Derive sec a b j) :
    0 ≤ value L a + value L b - value L c - value L j := by
  have row (i : Bool) : 0 ≤ H (push (L.p i) (obs L a)) + H (push (L.p i) (obs L b)) -
      H (push (L.p i) (obs L c)) - H (push (L.p i) (obs L j)) :=
    H_row (L.prob i) (fun x y hx hy e => recover hs ha i x y hx hy e rfl)
      (fun x y hx hy e => recover hs hb i x y hx hy e rfl)
      (fun x y hx hy e => recover hs hj i x y hx hy (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  unfold value avg
  linarith only [row false,row true]

lemma monotone_row (hs : All (Safe L) sec) (ha : Derive sec a [] b) :
    0 ≤ value L a - value L b := by
  have row (i : Bool) : H (push (L.p i) (obs L b)) ≤ H (push (L.p i) (obs L a)) :=
    H_mono (L.prob i) (fun x y hx hy e => recover hs ha i x y hx hy e rfl)
  unfold value avg
  linarith only [row false,row true]

omit [Four G] in
lemma empty (L : Model Ω G) : value L [] = 0 := by
  have zero (i : Bool) : H (push (L.p i) (obs L [])) = 0 := by
    change H (push (L.p i) (fun _ => ())) = 0
    have he : push (L.p i) (fun _ => ()) () = 1 := by simpa [push] using (L.prob i).2
    simp [H,he]
  simp only [value,avg,zero,add_zero,zero_div]

end Cert
end GHZCross
