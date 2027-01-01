import Stationary
import GameMaps
import GameRows

/-! The rectangle laws give concrete witnesses for every game class.
In particular the two resamplings P and R use different projections. -/
noncomputable section
namespace GHZCross.Cert

variable {G : Type} [AddCommGroup G] [Fintype G] {p : Law (Pair G)}

lemma sectionsE (hp : Prob p) (sec : winningSections p) :
    All (Safe (modelE hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)] := by
  refine ⟨?_,?_,?_,trivial⟩
  · intro i
    simpa [modelE,dot,padTwo,lft] using sec.1
  · intro i
    simpa [modelE,dot,padTwo,rgt] using sec.2.1
  · intro i
    have e : (fun x : Pair G => -third x) = (fun x => x.1+x.2) := by
      funext x
      unfold third
      abel
    have h := sec_neg sec.2.2
    rw [e] at h
    simpa [modelE,dot,padTwo] using h

variable [Four G]

def rectangleData (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) : GameData G := by
  have he := sectionsE hp sec
  have hS := sectionsS hp he
  have hg := sectionsG hp hS
  exact ⟨modelE hp,he,(mapEsym1 hp ht).link,(mapEsym2 hp hs).link,
    modelS hp,hS,(mapSsym1 hp).link,(mapSsym2 hp hs).link,(mapSpar hp).link,
    modelG hp,hg,(mapGsym1 hp).link,(mapGsym2 hp).link,(mapGpar hp).link,
    modelP hp,sectionsP hp hg,(mapPsym1 hp).link,(mapPpar hp).link,
    modelR hp,sectionsR hp hg,(mapRsym1 hp).link,(mapRsym2 hp).link,
    (mapRsym3 hp).link,(mapRsym4 hp).link,(mapRpar hp).link⟩


omit [Four G] in
lemma single {Ω A : Type} [Fintype Ω] [Fintype A] (L : Model Ω G) (rs : List Row)
    (f : Ω → A) (hc : ∀ b, L.p b = L.p false)
    (h : ∀ x y, All (fun r => dot r (L.coords x) = dot r (L.coords y)) rs ↔ f x = f y) :
    value L rs = H (push (L.p false) f) := by
  rw [recode L rs f h]
  simp only [avg]
  rw [hc true]
  ring

omit [Four G] in
lemma total {Ω : Type} [Fintype Ω] (L : Model Ω G) (rs : List Row)
    (hc : ∀ b, L.p b = L.p false)
    (h : ∀ x y, All (fun r => dot r (L.coords x) = dot r (L.coords y)) rs ↔ x = y) :
    value L rs = H (L.p false) :=
  (single L rs id hc h).trans (congrArg H (push_id _))

omit [Four G] [Fintype G] in
lemma keyExtra (x : Quad G) :
    key (extra x) = (x.2.2.1, (x.1+x.1)+x.2.1+x.2.2.1+x.2.2.2) := by
  simp only [key,extra,Prod.mk.injEq]
  constructor <;> abel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8000 in
lemma gameIdentification (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) :
    let v := gameValues (rectangleData hp hs ht sec)
    gameVars p v = v := by
  intro v
  funext i
  unfold gameVars
  split
  · symm
    refine total (modelE hp) [(1,0,0,0,0),(0,1,0,0,0)] (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelE,padTwo,Prod.ext_iff]
  · symm
    refine single (modelE hp) [(1,0,0,0,0)] Prod.fst (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelE,padTwo]
  · symm
    refine total (modelS hp) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelS,padThree,Prod.ext_iff]
  · symm
    refine total (modelG hp) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelG,padFour,Prod.ext_iff]
  · symm
    refine single (modelS hp) [(0,1,0,0,0),(0,0,1,0,0)] columns (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelS,padThree,columns,Prod.ext_iff]
  · symm
    refine total (modelP hp) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelP,Prod.ext_iff]
  · symm
    refine single (modelG hp) [(0,1,0,0,0),(1,0,1,0,0),(1,0,0,1,0)] sharedP (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelG,padFour,sharedP]
  · symm
    refine total (modelR hp) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelR,Prod.ext_iff]
  · symm
    refine single (modelG hp) [(1,0,0,0,0),(0,0,0,1,0),(0,1,1,0,0)] sharedR (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelG,padFour,sharedR]
  · symm
    rw [push_comp]
    refine single (modelS hp) [(0,1,3,0,0)] (fun x => x.2.1 - x.2.2) (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelS,padThree,three,sub_eq_add_neg]
  · symm
    unfold auxiliaryInput
    rw [push_comp]
    refine single (modelG hp) [(0,0,1,0,0),(2,1,1,1,0)] (fun x => key (extra x)) (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelG,padFour,keyExtra,two_nsmul]
  · symm
    rw [push_comp]
    refine single (modelS hp) [(0,2,2,0,0)] (fun x => x.2.1+x.2.1+(x.2.2+x.2.2)) (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelS,padThree,two_nsmul]
  · symm
    rw [push_comp]
    refine single (modelS hp) [(0,1,1,0,0)] (fun x => x.2.1+x.2.2) (fun _ => rfl) ?_
    intro x y
    simp [All,dot,modelS,padThree]
  · rfl

end GHZCross.Cert

namespace GHZCross
open Cert
variable {G : Type} [AddCommGroup G] [Fintype G] [Four G] {p : Law (Pair G)}

theorem gameWitness (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) : ∃ w, GameOther (gameVars p w) := by
  refine ⟨gameValues (rectangleData hp hs ht sec),?_⟩
  rw [gameIdentification hp hs ht sec]
  exact gameRows _

theorem twoLosses (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) :
    551569*H p + 153109*columnMI p + 2200*iStar (auxiliaryInput p) ≤ 1003574*H (lft p) :=
  game_with_losses hp hs ht sec stationaryWitness (gameWitness hp hs ht sec)

theorem sectionEntropy (hp : Prob p) (hs : Invariant p switchE) (ht : Invariant p Prod.swap)
    (sec : winningSections p) : 551569*H p ≤ 1003574*H (lft p) :=
  game_entropy hp hs ht sec stationaryWitness (gameWitness hp hs ht sec)

#print axioms gameWitness
#print axioms twoLosses
#print axioms sectionEntropy
end GHZCross
