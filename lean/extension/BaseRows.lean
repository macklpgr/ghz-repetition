import ObservationMaps

/-! Explicit recovery proofs for the base ledger. Each row uses
only the indicated substitutions, section rules and additive identities. -/

noncomputable section
namespace GHZCross.Cert

set_option maxRecDepth 8000

structure BaseData (G : Type) [AddCommGroup G] [Fintype G] where
  lawB : Model (Triple G) G
  safeB : All (Safe lawB) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
  Bsym1 : Link lawB lawB ((1,0,0,0,0),(0,0,1,0,0),(0,1,0,0,0),(0,0,0,0,0),(0,0,0,0,0))
  lawL : Model (Quad G) G
  safeL : All (Safe lawL) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
  Lsym1 : Link lawL lawL ((1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(0,0,0,3,0),(0,0,0,0,0))
  Lsym2 : Link lawL lawL ((1,0,0,0,0),(0,0,1,0,0),(0,1,0,0,0),(0,0,0,1,0),(0,0,0,0,0))
  Lpar : Link lawL lawB ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,0,0),(0,0,0,0,0))
  lawM : Model (Five G) G
  safeM : All (Safe lawM) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(1,0,0,0,1),(0,0,1,0,1),(0,1,0,1,3)]
  Msym1 : Link lawM lawM ((1,0,0,0,1),(0,1,0,0,0),(0,0,1,0,1),(0,0,0,1,3),(0,0,0,0,3))
  Mpar : Link lawM lawL ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,0))

variable {G : Type} [AddCommGroup G] [Fintype G] (c : BaseData G)

def baseValues : ℕ → ℝ
  | 0 => value c.lawB [(1,0,0,0,0)]
  | 1 => value c.lawB [(0,1,0,0,0)]
  | 2 => value c.lawB [(1,0,0,0,0),(0,1,0,0,0)]
  | 3 => value c.lawB [(1,3,0,0,0)]
  | 4 => value c.lawB [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
  | 5 => value c.lawB [(3,1,1,0,0)]
  | 6 => value c.lawB [(1,3,0,0,0),(1,0,3,0,0)]
  | 7 => value c.lawB [(1,1,3,0,0)]
  | 8 => value c.lawB [(2,2,2,0,0)]
  | 9 => value c.lawB [(0,0,1,0,0),(3,1,0,0,0)]
  | 10 => value c.lawL [(2,0,2,2,0)]
  | 11 => value c.lawL [(0,0,1,0,0),(2,2,0,2,0)]
  | 12 => value c.lawL [(1,0,1,1,0)]
  | 13 => value c.lawL [(0,0,1,0,0),(1,1,0,1,0)]
  | 14 => value c.lawL [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
  | 15 => value c.lawL [(1,0,0,0,0),(0,0,0,1,0)]
  | 16 => value c.lawL [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
  | 17 => value c.lawL [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)]
  | 18 => value c.lawL [(0,0,1,0,0),(1,0,0,1,0)]
  | 19 => value c.lawM [(1,0,3,0,1)]
  | 20 => value c.lawM [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)]
  | 21 => value c.lawM [(0,1,0,1,0),(1,0,0,1,1)]
  | 22 => value c.lawM [(1,0,0,1,1)]
  | 23 => value c.lawM [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)]
  | 24 => value c.lawM [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)]
  | 25 => value c.lawM [(1,0,0,1,0),(0,0,1,1,1)]
  | 26 => value c.lawM [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
  | 27 => value c.lawM [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
  | 28 => value c.lawM [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)]
  | 29 => value c.lawM [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
  | 30 => value c.lawM [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | 31 => value c.lawM [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | 32 => value c.lawM [(0,0,1,0,0),(1,0,0,0,1)]
  | 33 => value c.lawM [(0,1,0,1,0),(1,0,3,0,1)]
  | 34 => value c.lawM [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)]
  | 35 => value c.lawM [(0,0,0,1,0),(1,0,0,0,1)]
  | 36 => value c.lawM [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | _ => 0

def BaseRows (h : ℕ → ℝ) : Prop :=
  0 ≤ h 5 + h 7 - h 8 - h 9 ∧
  0 ≤ h 10 + h 8 - h 11 ∧
  0 ≤ h 11 + h 12 - h 10 - h 13 ∧
  0 ≤ 2 * h 14 - h 15 - h 16 ∧
  0 ≤ h 9 + h 13 - h 7 - h 17 ∧
  0 ≤ 2 * h 18 - h 12 - h 14 ∧
  0 ≤ h 0 + h 19 - h 20 ∧
  0 ≤ h 0 + h 1 - h 18 ∧
  0 ≤ h 1 + h 3 - h 21 ∧
  0 ≤ h 3 + h 22 - h 23 ∧
  0 ≤ h 15 + h 18 - h 0 - h 24 ∧
  0 ≤ h 15 + h 25 - h 0 - h 26 ∧
  0 ≤ h 20 + h 14 - h 2 - h 26 ∧
  0 ≤ h 23 + h 4 - h 2 - h 27 ∧
  0 ≤ h 26 + h 27 - h 28 - h 29 ∧
  0 ≤ h 26 + h 30 - h 31 - h 29 ∧
  0 ≤ h 32 + h 33 - h 19 - h 34 ∧
  0 ≤ h 35 + h 21 - h 22 - h 36 ∧
  0 ≤ h 28 + h 24 - h 25 - h 26 ∧
  0 ≤ h 34 + h 27 - h 33 - h 29 ∧
  0 ≤ h 36 + h 31 - h 35 - h 30 ∧
  0 ≤ h 0 + h 1 - h 32

set_option maxHeartbeats 5000000 in
lemma threeLinear (h : ℕ → ℝ) (rows : BaseRows h)
    (r23 : 0 = h 16 - 2 * h 4 + h 6) (r24 : 0 = h 29 - 2 * h 16 + h 17) :
    0 ≤ 30 * h 0 + 36 * h 1 - 10 * h 2 + 12 * h 3 - 50 * h 4 + 12 * h 5 + 28 * h 6 := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22⟩ := rows
  linear_combination 12 * r1 + 12 * r2 + 12 * r3 + 4 * r4 + 12 * r5 + 12 * r6 + 4 * r7 + 26 * r8 + 6 * r9 + 6 * r10 + 2 * r11 + 2 * r12 + 4 * r13 + 6 * r14 + 2 * r15 + 6 * r16 + 4 * r17 + 6 * r18 + 2 * r19 + 4 * r20 + 6 * r21 + 4 * r22 + 28 * r23 + 12 * r24

variable [Four G]

-- 12 B 222,311 222,331
set_option maxHeartbeats 1200000 in
private lemma baseRow1 : 0 ≤ baseValues c 5 + baseValues c 7 - baseValues c 8 - baseValues c 9 := by
  exact (transport c.safeB
    [(3,1,1,0,0)] [(1,1,3,0,0)] [(2,2,2,0,0)] [(0,1,0,0,0),(3,0,1,0,0)]
    rfl
    rfl
    rfl
    (c.Bsym1 [(0,0,1,0,0),(3,1,0,0,0)])
    (fun _ r _ x _ => ⟨(r.dbl (r := (3,1,1,0,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,1,3,0,0)) x.1), trivial⟩)
    (fun _ r s x y => ⟨(s.2.1 (r.add (r := (3,1,1,0,0)) (s := (1,1,3,0,0)) x.1 y.1)), (r.add (r := (0,1,0,0,0)) (s := (3,3,1,0,0)) (s.2.1 (r.add (r := (3,1,1,0,0)) (s := (1,1,3,0,0)) x.1 y.1)) (r.neg (r := (1,1,3,0,0)) y.1)), trivial⟩))

-- 12 L 2022 2222
set_option maxHeartbeats 1200000 in
private lemma baseRow2 : 0 ≤ baseValues c 10 + baseValues c 8 - baseValues c 11 := by
  exact noCommon (transport c.safeL
    [(2,0,2,2,0)] [(2,2,2,2,0)] [] [(0,1,0,0,0),(2,0,2,2,0)]
    rfl
    ((c.Lsym1 [(2,2,2,0,0)]).trans (c.Lpar [(2,2,2,0,0)]))
    (empty c.lawL)
    (c.Lsym2 [(0,0,1,0,0),(2,2,0,2,0)])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r s x y => ⟨(s.2.1 (r.add (r := (2,2,2,2,0)) (s := (2,0,2,2,0)) y.1 x.1)), x.1, trivial⟩))

-- 12 L 222,2202 2202,1101
set_option maxHeartbeats 1200000 in
private lemma baseRow3 : 0 ≤ baseValues c 11 + baseValues c 12 - baseValues c 10 - baseValues c 13 := by
  exact (transport c.safeL
    [(0,0,1,1,0),(2,2,0,2,0)] [(1,1,0,1,0)] [(2,2,0,2,0)] [(0,0,1,1,0),(1,1,0,1,0)]
    (c.Lsym1 [(0,0,1,0,0),(2,2,0,2,0)])
    (c.Lsym2 [(1,0,1,1,0)])
    (c.Lsym2 [(2,0,2,2,0)])
    (c.Lsym1 [(0,0,1,0,0),(1,1,0,1,0)])
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,1,0,1,0)) x.1), trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, trivial⟩))

-- 4 L 2,02,0002 2,002,0002
set_option maxHeartbeats 1200000 in
private lemma baseRow4 : 0 ≤ 2 * baseValues c 14 - baseValues c 15 - baseValues c 16 := by
  exact equalSides (transport c.safeL
    [(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] [(1,0,0,0,0),(0,0,0,1,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    (c.Lsym2 [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)])
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, x.2.1, y.2.1, x.2.2.1, trivial⟩))

-- 12 L 22,002,31 222,0202,131
set_option maxHeartbeats 1200000 in
private lemma baseRow5 : 0 ≤ baseValues c 9 + baseValues c 13 - baseValues c 7 - baseValues c 17 := by
  exact (transport c.safeL
    [(0,0,1,0,0),(3,1,0,0,0)] [(0,1,0,1,0),(1,0,1,1,0)] [(1,3,1,0,0)] [(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0)]
    (c.Lpar [(0,0,1,0,0),(3,1,0,0,0)])
    ((c.Lsym1 [(0,1,0,0,0),(1,0,1,1,0)]).trans (c.Lsym2 [(0,0,1,0,0),(1,1,0,1,0)]))
    ((c.Lpar [(1,3,1,0,0)]).trans (c.Bsym1 [(1,1,3,0,0)]))
    (c.Lsym2 [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)])
    (fun _ r _ x _ => ⟨(r.add (r := (1,3,0,0,0)) (s := (0,0,1,0,0)) (r.neg (r := (3,1,0,0,0)) x.2.1) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,3,0,3,0)) (s := (1,0,1,1,0)) (r.neg (r := (0,1,0,1,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.1, x.2.1, (r.add (r := (0,0,3,0,0)) (s := (1,0,1,1,0)) (r.neg (r := (0,0,1,0,0)) x.1) y.2.1), trivial⟩))

-- 12 L 2,0202 02,2002
set_option maxHeartbeats 1200000 in
private lemma baseRow6 : 0 ≤ 2 * baseValues c 18 - baseValues c 12 - baseValues c 14 := by
  exact equalSides (transport c.safeL
    [(0,1,0,1,0),(1,0,0,0,0)] [(0,1,0,0,0),(1,0,0,1,0)] [(1,1,0,1,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0)]
    ((c.Lsym1 [(0,1,0,0,0),(1,0,0,1,0)]).trans (c.Lsym2 [(0,0,1,0,0),(1,0,0,1,0)]))
    (c.Lsym2 [(0,0,1,0,0),(1,0,0,1,0)])
    (c.Lsym2 [(1,0,1,1,0)])
    (c.Lsym2 [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)])
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,1,0,1,0)) x.2.1 x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,1,0)) (s := (0,1,0,0,0)) x.2.1 x.1), trivial⟩)
    (fun _ r _ x y => ⟨x.2.1, y.1, (r.add (r := (0,3,0,0,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,1,0,0,0)) y.1) x.1), trivial⟩))

-- 4 M 2 30103
set_option maxHeartbeats 1200000 in
private lemma baseRow7 : 0 ≤ baseValues c 0 + baseValues c 19 - baseValues c 20 := by
  exact noCommon (transport c.safeM
    [(1,0,0,0,0)] [(1,0,3,0,1)] [] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)]
    ((c.Mpar [(1,0,0,0,0)]).trans (c.Lpar [(1,0,0,0,0)]))
    rfl
    (empty c.lawM)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r s x y => ⟨x.1, (s.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,0,3)) (s.2.2.2.2.2.2.2.1 (r.dbl (r := (2,0,3,0,1)) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.add (r := (3,0,1,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (1,0,3,0,1)) y.1) x.1))), (r.add (r := (1,0,0,0,1)) (s := (3,0,0,0,0)) (s.2.2.2.2.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (2,0,3,0,1)) (s.2.2.2.2.2.2.2.1 (r.dbl (r := (2,0,3,0,1)) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.neg (r := (1,0,0,0,0)) x.1)), trivial⟩))

-- 26 M 2002 002
set_option maxHeartbeats 1200000 in
private lemma baseRow8 : 0 ≤ baseValues c 0 + baseValues c 1 - baseValues c 18 := by
  exact noCommon (transport c.safeM
    [(1,0,0,1,0)] [(0,0,1,0,0)] [] [(0,0,1,0,0),(1,0,0,1,0)]
    ((c.Mpar [(1,0,0,1,0)]).trans ((c.Lsym1 [(1,0,0,0,0)]).trans (c.Lpar [(1,0,0,0,0)])))
    ((c.Mpar [(0,0,1,0,0)]).trans ((c.Lpar [(0,0,1,0,0)]).trans (c.Bsym1 [(0,1,0,0,0)])))
    (empty c.lawM)
    (c.Mpar [(0,0,1,0,0),(1,0,0,1,0)])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨y.1, x.1, trivial⟩))

-- 6 M 0202 22002,31003
set_option maxHeartbeats 1200000 in
private lemma baseRow9 : 0 ≤ baseValues c 1 + baseValues c 3 - baseValues c 21 := by
  exact noCommon (transport c.safeM
    [(0,1,0,1,0)] [(1,3,0,0,1)] [] [(0,1,0,1,0),(1,0,0,1,1)]
    ((c.Mpar [(0,1,0,1,0)]).trans ((c.Lsym1 [(0,1,0,0,0)]).trans (c.Lpar [(0,1,0,0,0)])))
    ((c.Msym1 [(1,3,0,0,0)]).trans ((c.Mpar [(1,3,0,0,0)]).trans (c.Lpar [(1,3,0,0,0)])))
    (empty c.lawM)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r _ x y => ⟨x.1, (r.add (r := (1,3,0,0,1)) (s := (0,1,0,1,0)) y.1 x.1), trivial⟩))

-- 6 M 22,31 10011
set_option maxHeartbeats 1200000 in
private lemma baseRow10 : 0 ≤ baseValues c 3 + baseValues c 22 - baseValues c 23 := by
  exact noCommon (transport c.safeM
    [(1,3,0,0,0)] [(1,0,0,1,1)] [] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)]
    ((c.Mpar [(1,3,0,0,0)]).trans (c.Lpar [(1,3,0,0,0)]))
    rfl
    (empty c.lawM)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r s x y => ⟨(r.add (r := (3,0,0,3,0)) (s := (1,0,0,1,1)) (r.neg (r := (1,0,0,1,0)) (s.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (2,3,0,1,1)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1)))) y.1), (s.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (2,3,0,1,1)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))), (s.2.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (0,1,0,1,1)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (3,1,0,0,0)) (s := (1,0,0,1,1)) (r.neg (r := (1,3,0,0,0)) x.1) y.1))), trivial⟩))

-- 2 M 2,0002 00202,2002
set_option maxHeartbeats 1200000 in
private lemma baseRow11 : 0 ≤ baseValues c 15 + baseValues c 18 - baseValues c 0 - baseValues c 24 := by
  exact (transport c.safeM
    [(1,0,0,0,0),(0,0,0,1,0)] [(0,0,1,0,1),(1,0,0,1,0)] [(1,0,0,1,0)] [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)]
    (c.Mpar [(1,0,0,0,0),(0,0,0,1,0)])
    ((c.Msym1 [(0,0,1,0,0),(1,0,0,1,0)]).trans (c.Mpar [(0,0,1,0,0),(1,0,0,1,0)]))
    ((c.Mpar [(1,0,0,1,0)]).trans ((c.Lsym1 [(1,0,0,0,0)]).trans (c.Lpar [(1,0,0,0,0)])))
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, x.2.1, y.1, trivial⟩))

-- 2 M 2,0002 30103,1001
set_option maxHeartbeats 1200000 in
private lemma baseRow12 : 0 ≤ baseValues c 15 + baseValues c 25 - baseValues c 0 - baseValues c 26 := by
  exact (transport c.safeM
    [(1,0,0,0,0),(0,0,0,1,0)] [(1,0,0,1,0),(0,0,1,1,3)] [(1,0,0,1,0)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    (c.Mpar [(1,0,0,0,0),(0,0,0,1,0)])
    (c.Msym1 [(1,0,0,1,0),(0,0,1,1,1)])
    ((c.Mpar [(1,0,0,1,0)]).trans ((c.Lsym1 [(1,0,0,0,0)]).trans (c.Lpar [(1,0,0,0,0)])))
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, trivial⟩)
    (fun _ r s x y => ⟨x.1, (s.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,0,3)) (s.2.2.2.2.2.2.2.1 (r.dbl (r := (0,0,1,2,3)) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,1,0)) y.2.1 x.2.1))) (r.add (r := (0,0,0,3,0)) (s := (0,0,1,1,3)) (r.neg (r := (0,0,0,1,0)) x.2.1) y.2.1))), x.2.1, (r.add (r := (0,0,1,1,0)) (s := (0,0,3,3,1)) (s.2.2.2.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,2,3)) (s.2.2.2.2.2.2.2.1 (r.dbl (r := (0,0,1,2,3)) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,1,0)) y.2.1 x.2.1))) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,1,0)) y.2.1 x.2.1))) (r.neg (r := (0,0,1,1,3)) y.2.1)), trivial⟩))

-- 4 M 00003,10001,00101 2,002,0002
set_option maxHeartbeats 1200000 in
private lemma baseRow13 : 0 ≤ baseValues c 20 + baseValues c 14 - baseValues c 2 - baseValues c 26 := by
  exact (transport c.safeM
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)] [(1,0,0,0,0),(0,0,1,0,0)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    (c.Mpar [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0)])
    ((c.Mpar [(1,0,0,0,0),(0,0,1,0,0)]).trans ((c.Lpar [(1,0,0,0,0),(0,0,1,0,0)]).trans (c.Bsym1 [(1,0,0,0,0),(0,1,0,0,0)])))
    rfl
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, x.2.1, y.2.2.1, x.2.2.1, trivial⟩))

-- 6 M 00003,1001,01013 22,202,2002
set_option maxHeartbeats 1200000 in
private lemma baseRow14 : 0 ≤ baseValues c 23 + baseValues c 4 - baseValues c 2 - baseValues c 27 := by
  exact (transport c.safeM
    [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)] [(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(1,0,0,1,0),(0,1,0,1,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
    rfl
    ((c.Mpar [(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]).trans ((c.Lsym1 [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]).trans (c.Lpar [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)])))
    ((c.Mpar [(1,0,0,1,0),(0,1,0,1,0)]).trans ((c.Lsym1 [(1,0,0,0,0),(0,1,0,0,0)]).trans (c.Lpar [(1,0,0,0,0),(0,1,0,0,0)])))
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, x.2.1, x.2.2.1, y.2.2.1, trivial⟩))

-- 2 M 00003,10001,1001,00101 00003,1001,01013,0011
set_option maxHeartbeats 1200000 in
private lemma baseRow15 : 0 ≤ baseValues c 26 + baseValues c 27 - baseValues c 28 - baseValues c 29 := by
  exact (transport c.safeM
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.2.2.1, (r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.2.1), (r.add (r := (0,0,1,0,0)) (s := (0,0,0,1,0)) x.2.1 x.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.1, x.2.2.2.1, trivial⟩)
    (fun _ r _ x y => ⟨x.1, (r.add (r := (0,0,0,3,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,1,0)) x.2.2.1) y.2.2.1), x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩))

-- 6 M 00003,10001,1001,00101 10001,01,0101,001
set_option maxHeartbeats 1200000 in
private lemma baseRow16 : 0 ≤ baseValues c 26 + baseValues c 30 - baseValues c 31 - baseValues c 29 := by
  exact (transport c.safeM
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.1, x.2.2.1, (r.add (r := (1,0,0,0,0)) (s := (0,0,0,0,1)) x.1 x.2.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩))

-- 4 M 1,00101 30101,01013
set_option maxHeartbeats 1200000 in
private lemma baseRow17 : 0 ≤ baseValues c 32 + baseValues c 33 - baseValues c 19 - baseValues c 34 := by
  exact (transport c.safeM
    [(0,0,1,0,1),(1,0,0,0,0)] [(0,1,0,1,3),(1,0,3,0,3)] [(1,0,3,0,3)] [(0,0,1,0,1),(0,1,0,1,3),(1,0,0,0,0)]
    (c.Msym1 [(0,0,1,0,0),(1,0,0,0,1)])
    (c.Msym1 [(0,1,0,1,0),(1,0,3,0,1)])
    (c.Msym1 [(1,0,3,0,1)])
    (c.Msym1 [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)])
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,3,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (0,0,1,0,1)) x.1) x.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, trivial⟩))

-- 6 M 10011,10001 10011,0101
set_option maxHeartbeats 1200000 in
private lemma baseRow18 : 0 ≤ baseValues c 35 + baseValues c 21 - baseValues c 22 - baseValues c 36 := by
  exact (transport c.safeM
    [(0,0,0,1,0),(1,0,0,0,1)] [(0,1,0,1,0),(1,0,0,1,1)] [(1,0,0,1,1)] [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,1)) (s := (0,0,0,1,0)) x.2.1 x.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ r _ x y => ⟨(r.add (r := (0,0,0,3,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,1,0)) x.1) y.1), x.1, x.2.1, trivial⟩))

-- 2 M 00003,1001,0011 1001,1,00101
set_option maxHeartbeats 1200000 in
private lemma baseRow19 : 0 ≤ baseValues c 28 + baseValues c 24 - baseValues c 25 - baseValues c 26 := by
  exact (transport c.safeM
    [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)] [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)] [(1,0,0,1,0),(0,0,1,1,1)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.1, (r.add (r := (0,0,1,1,0)) (s := (0,0,0,0,1)) x.2.2.1 x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.1), (r.add (r := (0,0,1,0,1)) (s := (0,0,0,1,0)) x.2.2.1 x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨y.1, (r.add (r := (0,0,0,0,3)) (s := (0,0,1,0,1)) (r.neg (r := (0,0,0,0,1)) x.1) y.2.2.1), y.2.1, x.1, trivial⟩))

-- 4 M 1,01013,00101 00003,1001,01013,0011
set_option maxHeartbeats 1200000 in
private lemma baseRow20 : 0 ≤ baseValues c 34 + baseValues c 27 - baseValues c 33 - baseValues c 29 := by
  exact (transport c.safeM
    [(0,0,1,0,1),(0,1,0,1,3),(1,0,0,0,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(0,1,0,1,3),(1,0,3,0,3)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    (c.Msym1 [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)])
    rfl
    (c.Msym1 [(0,1,0,1,0),(1,0,3,0,1)])
    rfl
    (fun _ r _ x _ => ⟨x.2.1, (r.add (r := (0,0,3,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (0,0,1,0,1)) x.1) x.2.2.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,0,0,3)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,0,1)) x.1) x.2.2.1), (r.add (r := (0,0,3,3,3)) (s := (1,0,0,1,0)) (r.neg (r := (0,0,1,1,1)) (r.add (r := (0,0,1,1,0)) (s := (0,0,0,0,1)) x.2.2.2.1 x.1)) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.2.2.1, (r.add (r := (0,1,1,1,0)) (s := (0,0,3,3,0)) (r.add (r := (0,1,0,1,3)) (s := (0,0,1,0,1)) x.2.1 x.1) (r.neg (r := (0,0,1,1,0)) y.2.2.2.1)), (r.add (r := (0,0,0,0,3)) (s := (0,0,1,0,1)) (r.neg (r := (0,0,0,0,1)) y.1) x.1), (r.add (r := (3,0,0,0,0)) (s := (1,0,0,1,0)) (r.neg (r := (1,0,0,0,0)) x.2.2.1) y.2.1), y.1, trivial⟩))

-- 6 M 10001,01,0101 10001,001,0011
set_option maxHeartbeats 1200000 in
private lemma baseRow21 : 0 ≤ baseValues c 36 + baseValues c 31 - baseValues c 35 - baseValues c 30 := by
  exact (transport c.safeM
    [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,0,1,0),(1,0,0,0,1)] [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, x.2.2.1, trivial⟩))

-- 4 M 10001 001
set_option maxHeartbeats 1200000 in
private lemma baseRow22 : 0 ≤ baseValues c 0 + baseValues c 1 - baseValues c 32 := by
  exact noCommon (transport c.safeM
    [(1,0,0,0,1)] [(0,0,1,0,0)] [] [(0,0,1,0,0),(1,0,0,0,1)]
    ((c.Msym1 [(1,0,0,0,0)]).trans ((c.Mpar [(1,0,0,0,0)]).trans (c.Lpar [(1,0,0,0,0)])))
    ((c.Mpar [(0,0,1,0,0)]).trans ((c.Lpar [(0,0,1,0,0)]).trans (c.Bsym1 [(0,1,0,0,0)])))
    (empty c.lawM)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨y.1, x.1, trivial⟩))

set_option maxHeartbeats 3000000 in
theorem baseRows
    : BaseRows (baseValues c) :=
  ⟨baseRow1 c,
   baseRow2 c,
   baseRow3 c,
   baseRow4 c,
   baseRow5 c,
   baseRow6 c,
   baseRow7 c,
   baseRow8 c,
   baseRow9 c,
   baseRow10 c,
   baseRow11 c,
   baseRow12 c,
   baseRow13 c,
   baseRow14 c,
   baseRow15 c,
   baseRow16 c,
   baseRow17 c,
   baseRow18 c,
   baseRow19 c,
   baseRow20 c,
   baseRow21 c,
   baseRow22 c⟩

end GHZCross.Cert
