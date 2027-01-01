import SampleModels

noncomputable section
namespace GHZCross.Cert

variable {G : Type} [AddCommGroup G] [Fintype G]

variable (d : Inputs G)

variable [Four G]

def mapUsym1 : Projection (modelU d) (modelU d)
    ((1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(0,0,0,3,0),(0,0,0,0,0)) := by
  refine Projection.inv swapU ?_ (invU) (fun i => U_swap (d.hp i))
  intro x
  change act _ (padFour x) = padFour (swapU x)
  simp [act,dot,three,padFour,swapU]

def mapUpar : Projection (modelU d) (modelT d)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine ⟨dropFour,?_,projectU d⟩
  intro x
  change act _ (padFour x) = padThree (dropFour x)
  simp [act,dot,padFour,padThree,dropFour]

def mapVsym1 : Projection (modelV d) (modelV d)
    ((1,0,0,0,1),(0,1,0,0,0),(0,0,1,0,1),(0,0,0,1,3),(0,0,0,0,3)) := by
  refine Projection.inv swapV ?_ (invV) (fun i => V_swap (d.hp i))
  intro x
  change act _ (id x) = id (swapV x)
  simp [act,dot,three,id,swapV,sub_eq_add_neg]

def mapVpar : Projection (modelV d) (modelU d)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,0)) := by
  refine ⟨dropFive,?_,projectV d⟩
  intro x
  change act _ (id x) = padFour (dropFive x)
  simp [act,dot,id,padFour,dropFive]

lemma sectionsU (s : All (Safe (modelT d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0)]) :
    All (Safe (modelU d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] := by
  have h0 : Safe (modelU d) (1,0,0,0,0) := (mapUpar d).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelU d) (0,1,0,0,0) := (mapUpar d).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelU d) (0,0,1,0,0) := (mapUpar d).safe (r := (0,0,1,0,0)) s.2.2.1
  have h3 : Safe (modelU d) (3,1,0,0,0) := (mapUpar d).safe (r := (3,1,0,0,0)) s.2.2.2.1
  exact ⟨h0, h1, h2, h3, (mapUsym1 d).safe (r := (1,0,0,0,0)) h0, (mapUsym1 d).safe (r := (0,1,0,0,0)) h1, (mapUsym1 d).safe (r := (0,0,1,0,0)) h2, trivial⟩

lemma sectionsV (s : All (Safe (modelU d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]) :
    All (Safe (modelV d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(1,0,0,0,1),(0,0,1,0,1),(0,1,0,1,3),(3,1,0,0,3)] := by
  have h0 : Safe (modelV d) (1,0,0,0,0) := (mapVpar d).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelV d) (0,1,0,0,0) := (mapVpar d).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelV d) (0,0,1,0,0) := (mapVpar d).safe (r := (0,0,1,0,0)) s.2.2.1
  have h3 : Safe (modelV d) (3,1,0,0,0) := (mapVpar d).safe (r := (3,1,0,0,0)) s.2.2.2.1
  have h4 : Safe (modelV d) (1,0,0,1,0) := (mapVpar d).safe (r := (1,0,0,1,0)) s.2.2.2.2.1
  have h5 : Safe (modelV d) (0,1,0,1,0) := (mapVpar d).safe (r := (0,1,0,1,0)) s.2.2.2.2.2.1
  have h6 : Safe (modelV d) (0,0,1,1,0) := (mapVpar d).safe (r := (0,0,1,1,0)) s.2.2.2.2.2.2.1
  exact ⟨h0, h1, h2, h3, h4, h5, h6, (mapVsym1 d).safe (r := (1,0,0,0,0)) h0, (mapVsym1 d).safe (r := (0,0,1,0,0)) h2, (mapVsym1 d).safe (r := (0,1,0,1,0)) h5, (mapVsym1 d).safe (r := (3,1,0,0,0)) h3, trivial⟩

lemma sectionsL (s : All (Safe (modelT d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]) :
    All (Safe (modelU d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] := by
  have h0 : Safe (modelU d) (1,0,0,0,0) := (mapUpar d).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelU d) (0,1,0,0,0) := (mapUpar d).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelU d) (0,0,1,0,0) := (mapUpar d).safe (r := (0,0,1,0,0)) s.2.2.1
  exact ⟨h0, h1, h2, (mapUsym1 d).safe (r := (1,0,0,0,0)) h0, (mapUsym1 d).safe (r := (0,1,0,0,0)) h1, (mapUsym1 d).safe (r := (0,0,1,0,0)) h2, trivial⟩

lemma sectionsM (s : All (Safe (modelU d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]) :
    All (Safe (modelV d)) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(1,0,0,0,1),(0,0,1,0,1),(0,1,0,1,3)] := by
  have h0 : Safe (modelV d) (1,0,0,0,0) := (mapVpar d).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelV d) (0,1,0,0,0) := (mapVpar d).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelV d) (0,0,1,0,0) := (mapVpar d).safe (r := (0,0,1,0,0)) s.2.2.1
  have h3 : Safe (modelV d) (1,0,0,1,0) := (mapVpar d).safe (r := (1,0,0,1,0)) s.2.2.2.1
  have h4 : Safe (modelV d) (0,1,0,1,0) := (mapVpar d).safe (r := (0,1,0,1,0)) s.2.2.2.2.1
  have h5 : Safe (modelV d) (0,0,1,1,0) := (mapVpar d).safe (r := (0,0,1,1,0)) s.2.2.2.2.2.1
  exact ⟨h0, h1, h2, h3, h4, h5, (mapVsym1 d).safe (r := (1,0,0,0,0)) h0, (mapVsym1 d).safe (r := (0,0,1,0,0)) h2, (mapVsym1 d).safe (r := (0,1,0,1,0)) h4, trivial⟩

end GHZCross.Cert
