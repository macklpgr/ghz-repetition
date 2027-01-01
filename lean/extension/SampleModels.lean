import ObservationMaps

/-! The two successive conditional copies used in both auxiliary inequalities. -/
noncomputable section
namespace GHZCross.Cert
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G]

def padTwo (x : Pair G) : Five G := (x.1,x.2,0,0,0)
def padThree (x : Triple G) : Five G := (x.1,x.2.1,x.2.2,0,0)
def padFour (x : Quad G) : Five G := (x.1,x.2.1,x.2.2.1,x.2.2.2,0)

def dropThree (x : Triple G) : Pair G := (x.1,x.2.1)
def dropFour (x : Quad G) : Triple G := (x.1,x.2.1,x.2.2.1)
def dropFive (x : Five G) : Quad G := (x.1,x.2.1,x.2.2.1,x.2.2.2.1)

variable [Fintype G]

structure Inputs (G : Type) [Fintype G] where
  p : Bool → Law (Triple G)
  hp : ∀ i, Prob (p i)

def modelT (d : Inputs G) : Model (Triple G) G := ⟨d.p,d.hp,padThree⟩
def modelU (d : Inputs G) : Model (Quad G) G :=
  ⟨fun i => U (d.p i),fun i => push_prob (copies_coupling sharedU (d.hp i)).prob encode,padFour⟩
def modelV (d : Inputs G) : Model (Five G) G :=
  ⟨fun i => V (d.p i),fun i => push_prob (copies_coupling sharedV ((modelU d).prob i)).prob encodeV,id⟩

variable (d : Inputs G)

lemma projectU (i : Bool) : push ((modelU d).p i) dropFour = (modelT d).p i :=
  (copy_projection (d.hp i) sharedU encode dropFour id false (fun _ _ _ => rfl)).trans (push_id _)

lemma projectV (i : Bool) : push ((modelV d).p i) dropFive = (modelU d).p i :=
  (copy_projection ((modelU d).prob i) sharedV encodeV dropFive id false (fun _ _ _ => rfl)).trans
    (push_id _)

omit [Fintype G] in
lemma invU : Function.Involutive (swapU (G := G)) := by
  rintro ⟨a,b,c,e⟩
  simp [swapU]

omit [Fintype G] in
lemma invV : Function.Involutive (swapV (G := G)) := by
  rintro ⟨a,b,c,e,f⟩
  simp [swapV]

lemma exchU (i : Bool) : push ((modelU d).p i) swapU = (modelU d).p i :=
  (invariant_observation invU (U_swap (d.hp i)) id).trans (push_id _)

lemma exchV (i : Bool) : push ((modelV d).p i) swapV = (modelV d).p i :=
  (invariant_observation invV (V_swap (d.hp i)) id).trans (push_id _)

lemma invol_push {Ω : Type} [Fintype Ω] {F : Ω → Ω} (inv : Function.Involutive F) (p : Law Ω) :
    push p F = fun x => p (F x) := by
  funext x
  have e (y : Ω) : F y = x ↔ y = F x := by
    constructor
    · rintro rfl
      exact (inv y).symm
    · rintro rfl
      exact inv x
  simp [push,e]

lemma swap_columns (p : Law (Triple G)) :
    push (U p) colG = U (push p colS) := by
  let F := fun z : Pair (Triple G) => (colS z.1,colS z.2)
  have inv : Function.Involutive (colS (G := G)) := fun _ => rfl
  have keyeq (x y : Triple G) :
      sharedU (colS x) = sharedU (colS y) ↔ sharedU x = sharedU y := by
    simp [sharedU,colS,and_comm]
  have sc : push (copies sharedU p) F = copies sharedU (push p colS) := by
    rw [invol_push (both_involution inv),invol_push inv]
    funext z
    have mass : push (fun x => p (colS x)) sharedU (sharedU z.1) =
        push p sharedU (sharedU (colS z.1)) := by
      rw [← invol_push inv p,push_comp]
      apply sum_congr rfl
      intro x _
      have h : sharedU (colS x) = sharedU z.1 ↔ sharedU x = sharedU (colS z.1) :=
        keyeq x (colS z.1)
      by_cases e : sharedU x = sharedU (colS z.1)
      · simp [e,h.mpr e]
      · simp [e,mt h.mp e]
    simp only [copies,mass,keyeq]
  unfold U
  rw [← sc,push_comp,push_comp]
  rfl

def orderInput {p : Law (Triple G)} (hp : Prob p) : Inputs G :=
  ⟨fun i => if i then push p colS else p,by
    intro i
    cases i
    · exact hp
    · exact push_prob hp colS⟩

lemma swapMean {Ω A : Type} [Fintype Ω] [Fintype A] {F : Ω → Ω}
    (inv : Function.Involutive F) (p : Bool → Law Ω) (h : push (p false) F = p true)
    (f : Ω → A) :
    avg (fun i => H (push (p i) (fun x => f (F x)))) =
    avg (fun i => H (push (p i) f)) := by
  have rev : push (p true) F = p false := by
    rw [← h,push_comp]
    exact (congrArg (push (p false)) (funext inv)).trans (push_id _)
  simp only [avg]
  rw [← push_comp (p false) F f,← push_comp (p true) F f,h,rev,add_comm]

end GHZCross.Cert

namespace GHZCross.Cert
noncomputable section

variable {G Ω Δ : Type} [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype Δ]
  {L : Model Ω G} {M : Model Δ G} {m : Mat}

structure Projection (L : Model Ω G) (M : Model Δ G) (m : Mat) where
  toFun : Ω → Δ
  coord : ∀ x, act m (L.coords x) = M.coords (toFun x)
  law : ∀ i, push (L.p i) toFun = M.p i

variable [Four G]

lemma Projection.link (h : Projection L M m) : Link L M m :=
  link_law h.toFun h.coord h.law

omit [Fintype G] in
lemma Projection.safe (h : Projection L M m) {r : Row} (s : Safe M r) :
    Safe L (subRow m r) := pull_safe h.toFun h.coord h.law s

def Projection.inv (T : Ω → Ω) (coord : ∀ x, act m (L.coords x) = L.coords (T x))
    (inv : Function.Involutive T) (hi : ∀ i, Invariant (L.p i) T) : Projection L L m :=
  ⟨T,coord,fun i => (invariant_observation inv (hi i) id).trans (push_id _)⟩

end
end GHZCross.Cert
