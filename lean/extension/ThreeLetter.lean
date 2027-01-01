import BaseRows
import CopyMaps
import EntropyLabels

/-! The ordering coin, and the three-letter inequality (Lemma 3). -/
noncomputable section
namespace GHZCross.Cert

variable {G : Type} [AddCommGroup G] [Fintype G] {p : Law (Triple G)}

def Letters (p : Law (Triple G)) :=
  IsSection (push p Prod.fst) ∧ IsSection (push p (fun x => x.2.1)) ∧
  IsSection (push p (fun x => x.2.2))

lemma letterSections (d : Inputs G) (h : ∀ i, Letters (d.p i)) :
    All (Safe (modelT d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] := by
  refine ⟨?_,?_,?_,trivial⟩
  · intro i
    simpa [dot,modelT,padThree] using (h i).1
  · intro i
    simpa [dot,modelT,padThree] using (h i).2.1
  · intro i
    simpa [dot,modelT,padThree] using (h i).2.2

lemma orderSections (hp : Prob p) (hs : Letters p) :
    ∀ i, Letters ((orderInput hp).p i) := by
  intro i
  cases i
  · exact hs
  change Letters (push p colS)
  unfold Letters
  simp only [push_comp,colS]
  exact ⟨hs.1,hs.2.2,hs.2.1⟩

variable [Four G]

def baseData (hp : Prob p) (hs : Letters p) : BaseData G := by
  let d := orderInput hp
  have hb := letterSections d (orderSections hp hs)
  have hl := sectionsL d hb
  refine ⟨modelT d,hb,?_,modelU d,hl,(mapUsym1 d).link,?_,(mapUpar d).link,
    modelV d,sectionsM d hl,(mapVsym1 d).link,(mapVpar d).link⟩
  · apply link_by colS
    · intro x
      change act _ (padThree x) = padThree (colS x)
      simp [act,dot,padThree,colS]
    intro A _ f
    exact swapMean (F := colS) (fun _ => rfl) d.p rfl f
  · apply link_by colG
    · intro x
      change act _ (padFour x) = padFour (colG x)
      simp [act,dot,padFour,colG]
    intro A _ f
    exact swapMean (F := colG) (fun _ => rfl) (modelU d).p (swap_columns p) f

lemma baseBound (hp : Prob p) (hs : Letters p) :
    let h := baseValues (baseData hp hs)
    0 ≤ 30*h 0 + 36*h 1 - 10*h 2 + 12*h 3 - 50*h 4 + 12*h 5 + 28*h 6 := by
  let d := orderInput hp
  apply threeLinear _ (baseRows (baseData hp hs))
  · change 0 = value (modelU d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] -
      2*value (modelT d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] +
      value (modelT d) [(1,3,0,0,0),(1,0,3,0,0)]
    rw [fullU,fullT,keyT]
    unfold avg
    linarith only [(copy_equations (d.hp false)).1,(copy_equations (d.hp true)).1]
  · change 0 = value (modelV d)
      [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] -
      2*value (modelU d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] +
      value (modelU d) [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)]
    rw [fullV,fullU,sharedVU]
    unfold avg
    linarith only [(copy_equations (d.hp false)).2,(copy_equations (d.hp true)).2]

omit [Four G] [AddCommGroup G] in
lemma colEntropy (_hp : Prob p) : H (push p colS) = H p := by
  exact entropy_recode p colS colS (fun _ _ => rfl)

omit [Four G] in
lemma colKey (hp : Prob p) : H (push (push p colS) key) = H (push p key) := by
  rw [push_comp]
  apply H_congr hp
  intro x y _ _
  simp [key,colS,and_comm]

omit [Four G] in
lemma colDiff (p : Law (Triple G)) :
    push (push p colS) (fun x => x.1-x.2.1-x.2.2) = push p (fun x => x.1-x.2.1-x.2.2) := by
  rw [push_comp]
  apply congrArg (push p)
  funext x
  simp [colS,sub_right_comm]

set_option maxHeartbeats 1800000 in
theorem threeLetter (hp : Prob p) (hs : Letters p) :
    0 ≤ 30*H (push p Prod.fst) +
      18*(H (push p (fun x => x.2.1)) + H (push p (fun x => x.2.2))) -
      5*(H (push p xy) + H (push p (fun x => (x.1,x.2.2)))) +
      6*(H (push p (fun x => x.1-x.2.1)) + H (push p (fun x => x.1-x.2.2))) -
      50*H p + 12*H (push p (fun x => x.1-x.2.1-x.2.2)) + 28*H (push p key) := by
  have h := baseBound hp hs
  let d := orderInput hp
  change 0 ≤ 30*value (modelT d) [(1,0,0,0,0)] + 36*value (modelT d) [(0,1,0,0,0)] -
    10*value (modelT d) [(1,0,0,0,0),(0,1,0,0,0)] + 12*value (modelT d) [(1,3,0,0,0)] -
    50*value (modelT d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] +
    12*value (modelT d) [(3,1,1,0,0)] +
    28*value (modelT d) [(1,3,0,0,0),(1,0,3,0,0)] at h
  rw [firstT,secondT,xyT,qT,fullT,negMinusT,keyT] at h
  have e : d.p false = p := rfl
  have f : d.p true = push p colS := rfl
  simp only [avg,e,f] at h
  rw [colEntropy hp,colDiff,colKey hp] at h
  simp only [push_comp,colS,xy] at h
  unfold xy at h ⊢
  linarith! only [h]

#print axioms threeLetter
end GHZCross.Cert
