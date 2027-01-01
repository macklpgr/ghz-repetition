import ThreeLetter
import StationaryRows

/-! Derivation of all stationary rows at the two maximizing laws. -/
noncomputable section
namespace GHZCross.Cert

variable {G : Type} [AddCommGroup G] [Fintype G] {m n : Law (Triple G)}
  {a b : Law (Pair G)}

def oriented (hm : Prob m) (hn : Prob n) : Inputs G :=
  ⟨fun i => if i then n else m,by intro i; cases i; exact hm; exact hn⟩

lemma admissibleLetters (am : admissible m) : Letters m := by
  unfold admissible Sections lft rgt at am
  simp only [push_comp,xy,qz] at am
  exact ⟨am.1,am.2.1,am.2.2.2⟩

variable [Four G]

lemma sectionsT (d : Inputs G) (h : ∀ i, admissible (d.p i)) :
    All (Safe (modelT d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0)] := by
  have e := letterSections d (fun i => admissibleLetters (h i))
  refine ⟨e.1,e.2.1,e.2.2.1,?_,trivial⟩
  intro i
  have q := (h i).2.2.1
  unfold lft at q
  rw [push_comp] at q
  have f := sec_neg q
  have eq (x : Triple G) : -(x.1 - x.2.1) = -x.1 + x.2.1 := by abel
  simpa only [qz,eq,modelT,dot,padThree,three,one_smul,zero_smul,add_zero] using f

variable (hm : Best key xy qz a b m) (hn : Best key xy qz (flipLaw a) b n)
  (am : admissible m) (an' : admissible n)

def atOptimum (hm : Best key xy qz a b m) (hn : Best key xy qz (flipLaw a) b n)
    (am : admissible m) (an' : admissible n) : StationaryData G := by
  let d := oriented hm.1.1 hn.1.1
  have st := sectionsT d (by intro i; cases i; exact am; exact an')
  have su := sectionsU d st
  refine ⟨modelT d,st,modelU d,su,(mapUsym1 d).link,?_,(mapUpar d).link,
    modelV d,sectionsV d su,(mapVsym1 d).link,(mapVpar d).link,?_⟩
  · apply link_by move
    · intro x
      change act _ (padFour x) = padFour (move x)
      simp [act,dot,three,padFour,move]
    intro A _ f
    exact encoded_symmetry hm hn f
  · rw [secondT,firstT]
    have e := (averaged_xy hm.1 hn.1).symm
    simp only [lft,rgt,push_comp,xy] at e
    exact e

set_option maxHeartbeats 1800000 in
lemma threeAtOptimum : Tail (stationaryValues (atOptimum hm hn am an')) := by
  let c := atOptimum hm hn am an'
  let d := oriented hm.1.1 hn.1.1
  have eq : value (modelT d) [(0,1,0,0,0)] = value (modelT d) [(1,0,0,0,0)] := c.marginal
  apply stationaryRows
  change 0 ≤ 48*value (modelT d) [(1,0,0,0,0)] + 18*value (modelT d) [(0,0,1,0,0)] -
    5*value (modelT d) [(1,0,0,0,0),(0,0,1,0,0)] -
    5*value (modelT d) [(1,0,0,0,0),(0,1,0,0,0)] +
    6*value (modelT d) [(1,0,3,0,0)] + 6*value (modelT d) [(1,3,0,0,0)] -
    50*value (modelT d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] +
    12*value (modelT d) [(1,3,3,0,0)] +
    28*value (modelT d) [(1,3,0,0,0),(1,0,3,0,0)]
  rw [firstT,lastT,xzT,xyT,diffT,qT,fullT,minusT,keyT]
  rw [secondT,firstT] at eq
  have f : d.p false = m := rfl
  have g : d.p true = n := rfl
  simp only [avg,f,g] at eq ⊢
  linarith only [eq, threeLetter hm.1.1 (admissibleLetters am),
    threeLetter hn.1.1 (admissibleLetters an')]

set_option maxHeartbeats 2000000 in
lemma stationaryIdentification :
    let v := stationaryValues (atOptimum hm hn am an')
    observations m n v = v := by
  let d := oriented hm.1.1 hn.1.1
  intro v
  funext i
  unfold observations
  split
  · exact (fullT d).symm
  · exact (keyT d).symm
  · simp only [meanH,lft,push_comp,xy]
    exact (firstT d).symm
  · simp only [meanH,lft,push_comp,qz]
    exact (qT d).symm
  · exact (xyT d).symm
  · simp only [meanH,rgt,push_comp,qz]
    exact (lastT d).symm
  · simp only [meanH,push_comp,qz]
    exact (minusT d).symm
  · simp only [meanH,push_comp,qz]
    exact (doubleT d).symm
  · exact (qzT d).symm
  · simp only [meanH,push_comp,qz]
    exact (plusT d).symm
  · exact (fullU d).symm
  · exact (fullV d).symm
  · exact (sharedVU d).symm
  · rfl

end GHZCross.Cert

namespace GHZCross
open Cert
variable {G : Type} [AddCommGroup G] [Fintype G] [Four G]

theorem stationaryWitness : StationaryRows G := by
  intro a b m n hm hn am an' _ _
  refine ⟨stationaryValues (atOptimum hm hn am an'),?_⟩
  rw [stationaryIdentification hm hn am an']
  exact threeAtOptimum hm hn am an'

theorem auxiliaryLoss {μ : Law (Triple G)} (hp : Prob μ) (ha : admissible μ) :
    275*iStar μ ≤ aux μ := auxiliary_from_tail stationaryWitness hp ha

#print axioms stationaryWitness
#print axioms auxiliaryLoss

end GHZCross
