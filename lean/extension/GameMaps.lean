import SampleModels

noncomputable section
namespace GHZCross.Cert

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {p : Law (Pair G)} (hp : Prob p)

def modelE : Model (Pair G) G := ⟨fun _ => p,fun _ => hp,padTwo⟩
def modelS : Model (Triple G) G := ⟨fun _ => S p,fun _ => S_prob hp,padThree⟩
def modelG : Model (Quad G) G := ⟨fun _ => rectangle p,fun _ => rectangle_prob hp,padFour⟩
def modelP : Model (Five G) G :=
  ⟨fun _ => P p,fun _ => push_prob (copies_coupling sharedP (rectangle_prob hp)).prob encodeV,id⟩
def modelR : Model (Five G) G :=
  ⟨fun _ => R p,fun _ => push_prob (copies_coupling sharedR (rectangle_prob hp)).prob encodeR,id⟩

lemma projectS (_i : Bool) : push ((modelS hp).p _i) dropThree = (modelE hp).p _i :=
  (copy_projection hp Prod.fst encodeS dropThree id false (fun _ _ _ => rfl)).trans (push_id _)

lemma projectG (i : Bool) : push ((modelG hp).p i) dropFour = (modelS hp).p i :=
  (copy_projection (S_prob hp) columns encodeG dropFour id false (fun _ _ _ => rfl)).trans (push_id _)

lemma projectP (i : Bool) : push ((modelP hp).p i) dropFive = (modelG hp).p i :=
  (copy_projection (rectangle_prob hp) sharedP encodeV dropFive id false (fun _ _ _ => rfl)).trans
    (push_id _)

lemma projectR (i : Bool) : push ((modelR hp).p i) dropFive = (modelG hp).p i :=
  (copy_projection (rectangle_prob hp) sharedR encodeR dropFive id false (fun _ _ _ => rfl)).trans
    (push_id _)

variable [Four G]

def mapEsym1 (ht : Invariant p Prod.swap) : Projection (modelE hp) (modelE hp)
    ((0,1,0,0,0),(1,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine Projection.inv Prod.swap ?_ (fun _ => rfl) (fun _ => ht)
  intro x
  change act _ (padTwo x) = padTwo (Prod.swap x)
  simp [act,dot,padTwo,Prod.swap]

def mapEsym2 (hs : Invariant p switchE) : Projection (modelE hp) (modelE hp)
    ((1,0,0,0,0),(3,3,0,0,0),(0,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine Projection.inv switchE ?_ (by intro z; simp [switchE]) (fun _ => hs)
  intro x
  change act _ (padTwo x) = padTwo (switchE x)
  simp [act,dot,three,padTwo,switchE,sub_eq_add_neg]

def mapSsym1 : Projection (modelS hp) (modelS hp)
    ((1,0,0,0,0),(0,0,1,0,0),(0,1,0,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine Projection.inv colS ?_ (fun _ => rfl) (fun _ => S_columns hp)
  intro x
  change act _ (padThree x) = padThree (colS x)
  simp [act,dot,padThree,colS]

def mapSsym2 (hs : Invariant p switchE) : Projection (modelS hp) (modelS hp)
    ((1,0,0,0,0),(3,3,0,0,0),(0,0,1,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine Projection.inv switchS ?_ (by intro z; simp [switchS]) (fun _ => S_switch hs)
  intro x
  change act _ (padThree x) = padThree (switchS x)
  simp [act,dot,three,padThree,switchS,sub_eq_add_neg]

def mapSpar : Projection (modelS hp) (modelE hp)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,0,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine ⟨dropThree,?_,projectS hp⟩
  intro x
  change act _ (padThree x) = padTwo (dropThree x)
  simp [act,dot,padThree,padTwo,dropThree]

def mapGsym1 : Projection (modelG hp) (modelG hp)
    ((1,0,0,0,0),(0,0,1,0,0),(0,1,0,0,0),(0,0,0,1,0),(0,0,0,0,0)) := by
  refine Projection.inv colG ?_ (fun _ => rfl) (fun _ => rectangle_columns hp)
  intro x
  change act _ (padFour x) = padFour (colG x)
  simp [act,dot,padFour,colG]

def mapGsym2 : Projection (modelG hp) (modelG hp)
    ((1,0,0,1,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,3,0),(0,0,0,0,0)) := by
  refine Projection.inv rowG ?_ (rowG_inv) (fun _ => rectangle_rows hp)
  intro x
  change act _ (padFour x) = padFour (rowG x)
  simp [act,dot,three,padFour,rowG]

def mapGpar : Projection (modelG hp) (modelS hp)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,0,0),(0,0,0,0,0)) := by
  refine ⟨dropFour,?_,projectG hp⟩
  intro x
  change act _ (padFour x) = padThree (dropFour x)
  simp [act,dot,padFour,padThree,dropFour]

def mapPsym1 : Projection (modelP hp) (modelP hp)
    ((1,0,0,0,1),(0,1,0,0,0),(0,0,1,0,3),(0,0,0,1,3),(0,0,0,0,3)) := by
  refine Projection.inv swapP ?_ (by intro z; simp [swapP]) (fun _ => P_swap hp)
  intro x
  change act _ (id x) = id (swapP x)
  simp [act,dot,three,id,swapP,sub_eq_add_neg]

def mapPpar : Projection (modelP hp) (modelG hp)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,0)) := by
  refine ⟨dropFive,?_,projectP hp⟩
  intro x
  change act _ (id x) = padFour (dropFive x)
  simp [act,dot,id,padFour,dropFive]

def mapRsym1 : Projection (modelR hp) (modelR hp)
    ((1,0,0,0,0),(0,1,0,0,1),(0,0,1,0,3),(0,0,0,1,0),(0,0,0,0,3)) := by
  refine Projection.inv Rdraw ?_ (by intro z; simp [Rdraw]) (fun _ => (R_symmetries hp).1)
  intro x
  change act _ (id x) = id (Rdraw x)
  simp [act,dot,three,id,Rdraw,sub_eq_add_neg]

def mapRsym2 : Projection (modelR hp) (modelR hp)
    ((1,0,0,0,0),(0,0,1,0,0),(0,1,0,0,0),(0,0,0,1,0),(0,0,0,0,3)) := by
  refine Projection.inv Rcol ?_ (by intro z; simp [Rcol]) (fun _ => (R_symmetries hp).2.1)
  intro x
  change act _ (id x) = id (Rcol x)
  simp [act,dot,three,id,Rcol]

def mapRsym3 : Projection (modelR hp) (modelR hp)
    ((1,0,0,1,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,3,0),(0,0,0,0,1)) := by
  refine Projection.inv Rrow ?_ (by intro z; simp [Rrow]) (fun _ => (R_symmetries hp).2.2.1)
  intro x
  change act _ (id x) = id (Rrow x)
  simp [act,dot,three,id,Rrow]

def mapRsym4 : Projection (modelR hp) (modelR hp)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,3,1,0,3)) := by
  refine Projection.inv Rlast ?_ (by intro z; simp [Rlast]) (fun _ => (R_symmetries hp).2.2.2)
  intro x
  change act _ (id x) = id (Rlast x)
  simp [act,dot,three,id,Rlast,sub_eq_add_neg,add_comm,add_assoc]

def mapRpar : Projection (modelR hp) (modelG hp)
    ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,0)) := by
  refine ⟨dropFive,?_,projectR hp⟩
  intro x
  change act _ (id x) = padFour (dropFive x)
  simp [act,dot,id,padFour,dropFive]

lemma sectionsS (s : All (Safe (modelE hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0)]) :
    All (Safe (modelS hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0)] := by
  have h0 : Safe (modelS hp) (1,0,0,0,0) := (mapSpar hp).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelS hp) (0,1,0,0,0) := (mapSpar hp).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelS hp) (1,1,0,0,0) := (mapSpar hp).safe (r := (1,1,0,0,0)) s.2.2.1
  exact ⟨h0, h1, h2, (mapSsym1 hp).safe (r := (0,1,0,0,0)) h1, (mapSsym1 hp).safe (r := (1,1,0,0,0)) h2, trivial⟩

lemma sectionsG (s : All (Safe (modelS hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0)]) :
    All (Safe (modelG hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,1,0,1,0),(1,0,1,1,0)] := by
  have h0 : Safe (modelG hp) (1,0,0,0,0) := (mapGpar hp).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelG hp) (0,1,0,0,0) := (mapGpar hp).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelG hp) (1,1,0,0,0) := (mapGpar hp).safe (r := (1,1,0,0,0)) s.2.2.1
  have h3 : Safe (modelG hp) (0,0,1,0,0) := (mapGpar hp).safe (r := (0,0,1,0,0)) s.2.2.2.1
  have h4 : Safe (modelG hp) (1,0,1,0,0) := (mapGpar hp).safe (r := (1,0,1,0,0)) s.2.2.2.2.1
  exact ⟨h0, h1, h2, h3, h4, (mapGsym2 hp).safe (r := (1,0,0,0,0)) h0, (mapGsym2 hp).safe (r := (1,1,0,0,0)) h2, (mapGsym2 hp).safe (r := (1,0,1,0,0)) h4, trivial⟩

lemma sectionsP (s : All (Safe (modelG hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,1,0,1,0),(1,0,1,1,0)]) :
    All (Safe (modelP hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,1,0,1,0),(1,0,1,1,0),(1,0,0,0,1),(0,0,1,0,3),(1,1,0,0,1),(1,0,1,1,3)] := by
  have h0 : Safe (modelP hp) (1,0,0,0,0) := (mapPpar hp).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelP hp) (0,1,0,0,0) := (mapPpar hp).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelP hp) (1,1,0,0,0) := (mapPpar hp).safe (r := (1,1,0,0,0)) s.2.2.1
  have h3 : Safe (modelP hp) (0,0,1,0,0) := (mapPpar hp).safe (r := (0,0,1,0,0)) s.2.2.2.1
  have h4 : Safe (modelP hp) (1,0,1,0,0) := (mapPpar hp).safe (r := (1,0,1,0,0)) s.2.2.2.2.1
  have h5 : Safe (modelP hp) (1,0,0,1,0) := (mapPpar hp).safe (r := (1,0,0,1,0)) s.2.2.2.2.2.1
  have h6 : Safe (modelP hp) (1,1,0,1,0) := (mapPpar hp).safe (r := (1,1,0,1,0)) s.2.2.2.2.2.2.1
  have h7 : Safe (modelP hp) (1,0,1,1,0) := (mapPpar hp).safe (r := (1,0,1,1,0)) s.2.2.2.2.2.2.2.1
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, (mapPsym1 hp).safe (r := (1,0,0,0,0)) h0, (mapPsym1 hp).safe (r := (0,0,1,0,0)) h3, (mapPsym1 hp).safe (r := (1,1,0,0,0)) h2, (mapPsym1 hp).safe (r := (1,0,1,1,0)) h7, trivial⟩

lemma sectionsR (s : All (Safe (modelG hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,1,0,1,0),(1,0,1,1,0)]) :
    All (Safe (modelR hp)) [(1,0,0,0,0),(0,1,0,0,0),(1,1,0,0,0),(0,0,1,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,1,0,1,0),(1,0,1,1,0),(0,1,0,0,1),(0,0,1,0,3),(1,1,0,0,1),(1,0,1,0,3),(1,1,0,1,1),(1,0,1,1,3)] := by
  have h0 : Safe (modelR hp) (1,0,0,0,0) := (mapRpar hp).safe (r := (1,0,0,0,0)) s.1
  have h1 : Safe (modelR hp) (0,1,0,0,0) := (mapRpar hp).safe (r := (0,1,0,0,0)) s.2.1
  have h2 : Safe (modelR hp) (1,1,0,0,0) := (mapRpar hp).safe (r := (1,1,0,0,0)) s.2.2.1
  have h3 : Safe (modelR hp) (0,0,1,0,0) := (mapRpar hp).safe (r := (0,0,1,0,0)) s.2.2.2.1
  have h4 : Safe (modelR hp) (1,0,1,0,0) := (mapRpar hp).safe (r := (1,0,1,0,0)) s.2.2.2.2.1
  have h5 : Safe (modelR hp) (1,0,0,1,0) := (mapRpar hp).safe (r := (1,0,0,1,0)) s.2.2.2.2.2.1
  have h6 : Safe (modelR hp) (1,1,0,1,0) := (mapRpar hp).safe (r := (1,1,0,1,0)) s.2.2.2.2.2.2.1
  have h7 : Safe (modelR hp) (1,0,1,1,0) := (mapRpar hp).safe (r := (1,0,1,1,0)) s.2.2.2.2.2.2.2.1
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, (mapRsym1 hp).safe (r := (0,1,0,0,0)) h1, (mapRsym1 hp).safe (r := (0,0,1,0,0)) h3, (mapRsym1 hp).safe (r := (1,1,0,0,0)) h2, (mapRsym1 hp).safe (r := (1,0,1,0,0)) h4, (mapRsym1 hp).safe (r := (1,1,0,1,0)) h6, (mapRsym1 hp).safe (r := (1,0,1,1,0)) h7, trivial⟩

end GHZCross.Cert
