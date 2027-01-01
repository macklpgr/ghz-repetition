import LinearForms

noncomputable section
namespace GHZCross.Cert

variable {G Ω Δ : Type} [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype Δ]
  {L : Model Ω G} {M : Model Δ G} {m : Mat}

/-- The observation on the left is pulled back through a substitution.
This handles both symmetries and projections onto a parent law. -/
def Link (L : Model Ω G) (M : Model Δ G) (m : Mat) :=
  ∀ rs, value L (rs.map (subRow m)) = value M rs

lemma recode {A : Type} [Fintype A] (L : Model Ω G) (rs : List Row) (f : Ω → A)
    (h : ∀ x y, All (fun r => dot r (L.coords x) = dot r (L.coords y)) rs ↔ f x = f y) :
    value L rs = avg (fun b => H (push (L.p b) f)) := by
  apply congrArg avg
  funext b
  exact H_congr (L.prob b) fun x y _ _ => (view_eq _ _ _).trans (h x y)

omit [Fintype G] in
lemma sec_of {r : Row} {f : Ω → G} (hs : ∀ i, IsSection (push (L.p i) f))
    (eq : ∀ x, dot r (L.coords x) = f x) : Safe L r := by
  unfold Safe
  rw [show (fun x => dot r (L.coords x)) = f from funext eq]
  exact hs

omit [Fintype G] in
lemma sec_neg {p : Law Ω} {f : Ω → G} (hs : IsSection (push p f)) :
    IsSection (push p (fun x => -f x)) := by
  have e : push p (fun x => -f x) = negate (push p f) := by
    funext y
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : -f x = y
    · subst y
      simp
    · have h' : f x ≠ -y := fun e => h (by rw [e,neg_neg])
      simp [h,h']
  rw [e]
  exact section_negate hs

variable [Four G]

lemma link_by (T : Ω → Δ)
    (coord : ∀ x, act m (L.coords x) = M.coords (T x))
    (eq : ∀ {A : Type} [Fintype A] (f : Δ → A),
      avg (fun i => H (push (L.p i) (fun x => f (T x)))) =
      avg (fun i => H (push (M.p i) f))) : Link L M m := by
  intro rs
  refine Eq.trans ?_ (eq (obs M rs))
  apply congrArg avg
  funext i
  apply H_congr (L.prob i)
  intro x y _ _
  unfold obs
  rw [view_act,coord,coord]

lemma link_law (T : Ω → Δ)
    (coord : ∀ x, act m (L.coords x) = M.coords (T x))
    (eq : ∀ i, push (L.p i) T = M.p i) : Link L M m := by
  apply link_by T coord
  intro A _ f
  apply congrArg avg
  funext i
  rw [← push_comp,eq]

lemma link_inv (T : Ω → Ω)
    (coord : ∀ x, act m (L.coords x) = L.coords (T x))
    (inv : Function.Involutive T) (eq : ∀ i, Invariant (L.p i) T) : Link L L m :=
  link_law T coord fun i =>
    (invariant_observation inv (eq i) id).trans (push_id _)

omit [Fintype G] in
lemma pull_safe {r : Row} (T : Ω → Δ)
    (coord : ∀ x, act m (L.coords x) = M.coords (T x))
    (eq : ∀ i, push (L.p i) T = M.p i) (h : Safe M r) :
    Safe L (subRow m r) := by
  intro i
  simp only [dot_sub,coord]
  rw [← push_comp (L.p i) T (fun x => dot r (M.coords x)),eq]
  exact h i

variable {s a b c j : List Row} {u v w z : ℝ}

lemma transport (hs : All (Safe L) s) (a b c j : List Row)
    (ea : value L a = u) (eb : value L b = v) (ec : value L c = w) (ej : value L j = z)
    (ha : Derive s a [] c) (hb : Derive s b [] c) (hj : Derive s a b j) :
    0 ≤ u + v - w - z := by
  rw [← ea,← eb,← ec,← ej]
  exact ordinary hs ha hb hj

lemma transportLe (hs : All (Safe L) s) (a b : List Row)
    (ea : value L a = u) (eb : value L b = v) (ha : Derive s a [] b) : 0 ≤ u - v := by
  rw [← ea,← eb]
  exact monotone_row hs ha

lemma noCommon (h : 0 ≤ u + v - 0 - z) : 0 ≤ u + v - z := by rwa [sub_zero] at h
lemma equalSides (h : 0 ≤ u + u - w - z) : 0 ≤ 2 * u - w - z := by rwa [two_mul]
lemma sameSides (h : 0 ≤ u + u - 0 - z) : 0 ≤ 2 * u - z := by
  rw [two_mul]
  exact noCommon h

end GHZCross.Cert
