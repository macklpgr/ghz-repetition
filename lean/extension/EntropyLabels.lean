import SampleModels

/-! Identification of entropy classes at the interface between ledgers. -/
noncomputable section
namespace GHZCross.Cert
variable {G : Type} [AddCommGroup G] [Fintype G] (d : Inputs G)

lemma fullT : value (modelT d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] =
    avg (fun i => H (d.p i)) := by
  refine (recode _ _ id ?_).trans ?_
  · intro x y
    simp [All,dot,modelT,padThree,Prod.ext_iff]
  · simp only [push_id,modelT]

lemma fullU : value (modelU d) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] =
    avg (fun i => H (U (d.p i))) := by
  refine (recode _ _ id ?_).trans ?_
  · intro x y
    simp [All,dot,modelU,padFour,Prod.ext_iff]
  · simp only [push_id,modelU]

lemma fullV : value (modelV d)
    [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] =
    avg (fun i => H (V (d.p i))) := by
  refine (recode _ _ id ?_).trans ?_
  · intro x y
    simp [All,dot,modelV,Prod.ext_iff]
  · simp only [push_id,modelV]

lemma firstT : value (modelT d) [(1,0,0,0,0)] =
    avg (fun i => H (push (d.p i) Prod.fst)) := by
  apply recode (modelT d) _ Prod.fst
  intro x y
  simp [All,dot,modelT,padThree]

lemma secondT : value (modelT d) [(0,1,0,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.2.1))) := by
  apply recode (modelT d) _ (fun x => x.2.1)
  intro x y
  simp [All,dot,modelT,padThree]

lemma lastT : value (modelT d) [(0,0,1,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.2.2))) := by
  apply recode (modelT d) _ (fun x => x.2.2)
  intro x y
  simp [All,dot,modelT,padThree]

lemma xyT : value (modelT d) [(1,0,0,0,0),(0,1,0,0,0)] =
    avg (fun i => H (push (d.p i) xy)) := by
  apply recode (modelT d) _ xy
  intro x y
  simp [All,dot,modelT,padThree,xy]

lemma xzT : value (modelT d) [(1,0,0,0,0),(0,0,1,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => (x.1,x.2.2)))) := by
  apply recode (modelT d) _ (fun x => (x.1,x.2.2))
  intro x y
  simp [All,dot,modelT,padThree]

variable [Four G]

lemma keyT : value (modelT d) [(1,3,0,0,0),(1,0,3,0,0)] =
    avg (fun i => H (push (d.p i) key)) := by
  apply recode (modelT d) _ key
  intro x y
  simp [All,dot,three,modelT,padThree,key,sub_eq_add_neg]

lemma sharedVU : value (modelU d) [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)] =
    avg (fun i => H (push (U (d.p i)) sharedV)) := by
  apply recode (modelU d) _ sharedV
  intro x y
  simp [All,dot,three,modelU,padFour,sharedV,sub_eq_add_neg,add_comm]

lemma qT : value (modelT d) [(1,3,0,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.1 - x.2.1))) := by
  apply recode (modelT d) _ (fun x => x.1 - x.2.1)
  intro x y
  simp [All,dot,three,modelT,padThree,sub_eq_add_neg]

lemma diffT : value (modelT d) [(1,0,3,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.1 - x.2.2))) := by
  apply recode (modelT d) _ (fun x => x.1 - x.2.2)
  intro x y
  simp [All,dot,three,modelT,padThree,sub_eq_add_neg]

lemma minusT : value (modelT d) [(1,3,3,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.1 - x.2.1 - x.2.2))) := by
  apply recode (modelT d) _ (fun x => x.1 - x.2.1 - x.2.2)
  intro x y
  simp [All,dot,three,modelT,padThree,sub_eq_add_neg]

lemma negMinusT : value (modelT d) [(3,1,1,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.1 - x.2.1 - x.2.2))) := by
  apply recode (modelT d) _ (fun x => x.1 - x.2.1 - x.2.2)
  intro x y
  have e (t : Triple G) : -t.1 + t.2.1 + t.2.2 = -(t.1 - t.2.1 - t.2.2) := by abel
  simp only [All,dot,three,modelT,padThree,one_smul,zero_smul,add_zero,e,neg_inj,and_true]

lemma qzT : value (modelT d) [(1,3,0,0,0),(0,0,1,0,0)] =
    avg (fun i => H (push (d.p i) qz)) := by
  apply recode (modelT d) _ qz
  intro x y
  simp [All,dot,three,modelT,padThree,qz,sub_eq_add_neg]

lemma plusT : value (modelT d) [(1,3,1,0,0)] =
    avg (fun i => H (push (d.p i) (fun x => x.1 - x.2.1 + x.2.2))) := by
  apply recode (modelT d) _ (fun x => x.1 - x.2.1 + x.2.2)
  intro x y
  simp [All,dot,three,modelT,padThree,sub_eq_add_neg]

omit [Fintype G] in
lemma double_neg (x : G) : -(x+x) = x+x := by
  have h := Four.kill x
  rw [show (4:ℕ) = 2+2 from rfl,add_smul,two_nsmul] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

lemma doubleT : value (modelT d) [(2,2,2,0,0)] =
    avg (fun i => H (push (d.p i) (fun x =>
      (x.1-x.2.1)+(x.1-x.2.1)+(x.2.2+x.2.2)))) := by
  apply recode (modelT d) _ (fun x => (x.1-x.2.1)+(x.1-x.2.1)+(x.2.2+x.2.2))
  intro x y
  have e (a b : G) : a-b+(a-b) = a+a+(b+b) := by
    rw [show a-b+(a-b) = a+a+(-(b+b)) by abel,double_neg]
  simp [All,dot,modelT,padThree,e,two_nsmul]

end GHZCross.Cert
