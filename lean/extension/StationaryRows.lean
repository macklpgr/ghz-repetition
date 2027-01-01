import ObservationMaps

/-! Explicit recovery proofs for the stationary ledger. Each row uses
only the indicated substitutions, section rules and additive identities. -/

noncomputable section
namespace GHZCross.Cert

set_option maxRecDepth 8000

structure StationaryData (G : Type) [AddCommGroup G] [Fintype G] where
  lawT : Model (Triple G) G
  safeT : All (Safe lawT) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0)]
  lawU : Model (Quad G) G
  safeU : All (Safe lawU) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
  Usym1 : Link lawU lawU ((1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(0,0,0,3,0),(0,0,0,0,0))
  Usym2 : Link lawU lawU ((0,3,0,0,0),(3,0,0,0,0),(0,0,1,1,0),(0,0,0,3,0),(0,0,0,0,0))
  Upar : Link lawU lawT ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,0,0),(0,0,0,0,0))
  lawV : Model (Five G) G
  safeV : All (Safe lawV) [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(3,1,0,0,0),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0),(1,0,0,0,1),(0,0,1,0,1),(0,1,0,1,3),(3,1,0,0,3)]
  Vsym1 : Link lawV lawV ((1,0,0,0,1),(0,1,0,0,0),(0,0,1,0,1),(0,0,0,1,3),(0,0,0,0,3))
  Vpar : Link lawV lawU ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,0))
  marginal : value lawT [(0,1,0,0,0)] = value lawT [(1,0,0,0,0)]

variable {G : Type} [AddCommGroup G] [Fintype G] (c : StationaryData G)

def stationaryValues : ℕ → ℝ
  | 0 => value c.lawT [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
  | 1 => value c.lawT [(1,3,0,0,0),(1,0,3,0,0)]
  | 2 => value c.lawT [(1,0,0,0,0)]
  | 3 => value c.lawT [(1,3,0,0,0)]
  | 4 => value c.lawT [(1,0,0,0,0),(0,1,0,0,0)]
  | 5 => value c.lawT [(0,0,1,0,0)]
  | 6 => value c.lawT [(1,3,3,0,0)]
  | 7 => value c.lawT [(2,2,2,0,0)]
  | 8 => value c.lawT [(1,3,0,0,0),(0,0,1,0,0)]
  | 9 => value c.lawT [(1,3,1,0,0)]
  | 10 => value c.lawU [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
  | 11 => value c.lawV [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
  | 12 => value c.lawU [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)]
  | 13 => value c.lawV [(1,0,3,0,1)]
  | 14 => value c.lawV [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)]
  | 15 => value c.lawV [(0,1,0,1,0),(1,0,0,1,1)]
  | 16 => value c.lawV [(1,0,0,1,1)]
  | 17 => value c.lawV [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)]
  | 18 => value c.lawU [(0,1,0,0,0),(0,0,0,1,0)]
  | 19 => value c.lawT [(0,1,0,0,0),(0,0,1,0,0)]
  | 20 => value c.lawV [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)]
  | 21 => value c.lawV [(1,0,0,1,0),(0,0,1,1,1)]
  | 22 => value c.lawV [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
  | 23 => value c.lawU [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
  | 24 => value c.lawT [(1,0,0,0,0),(0,0,1,0,0)]
  | 25 => value c.lawV [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
  | 26 => value c.lawV [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)]
  | 27 => value c.lawV [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | 28 => value c.lawV [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | 29 => value c.lawV [(0,0,1,0,0),(1,0,0,0,1)]
  | 30 => value c.lawV [(0,1,0,1,0),(1,0,3,0,1)]
  | 31 => value c.lawV [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)]
  | 32 => value c.lawV [(0,0,0,1,0),(1,0,0,0,1)]
  | 33 => value c.lawV [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)]
  | 34 => value c.lawT [(1,0,3,0,0)]
  | 35 => value c.lawU [(0,0,0,1,0),(1,0,1,0,0),(0,1,1,0,0)]
  | 36 => value c.lawU [(0,0,0,2,0),(1,0,1,0,0),(0,1,1,0,0)]
  | 37 => value c.lawU [(0,1,0,0,0),(1,0,0,1,0)]
  | 38 => value c.lawU [(0,0,1,0,0),(2,2,0,2,0)]
  | 39 => value c.lawT [(0,2,2,0,0)]
  | 40 => value c.lawT [(1,0,0,0,0),(0,2,2,0,0)]
  | 41 => value c.lawU [(2,2,0,2,0)]
  | 42 => value c.lawT [(3,1,0,0,0),(2,0,2,0,0)]
  | 43 => value c.lawT [(1,0,0,0,0),(0,3,1,0,0)]
  | 44 => value c.lawT [(1,1,3,0,0)]
  | 45 => value c.lawT [(0,1,0,0,0),(3,0,1,0,0)]
  | 46 => value c.lawU [(0,0,1,0,0),(3,1,0,1,0)]
  | 47 => value c.lawT [(0,3,1,0,0)]
  | 48 => value c.lawU [(0,0,0,2,0),(3,1,0,0,0)]
  | 49 => value c.lawU [(0,0,0,2,0),(3,1,0,0,0),(2,0,2,0,0)]
  | 50 => value c.lawT [(1,0,1,0,0),(0,1,1,0,0)]
  | 51 => value c.lawU [(0,0,1,0,0),(1,1,0,1,0)]
  | 52 => value c.lawU [(3,1,0,0,0),(2,0,2,0,0),(1,0,1,1,0)]
  | 53 => value c.lawU [(1,1,0,1,0)]
  | 54 => value c.lawU [(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0)]
  | 55 => value c.lawU [(1,3,0,1,0)]
  | 56 => value c.lawU [(0,0,0,1,0),(3,1,0,0,0)]
  | 57 => value c.lawU [(0,0,0,1,0),(3,1,0,0,0),(2,0,2,0,0)]
  | _ => 0

variable [Four G]

-- 7 V 2 30103
set_option maxHeartbeats 1200000 in
private lemma stationaryRow3 : 0 ≤ stationaryValues c 2 + stationaryValues c 13 - stationaryValues c 14 := by
  exact noCommon (transport c.safeV
    [(1,0,0,0,0)] [(1,0,3,0,1)] [] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)]
    ((c.Vpar [(1,0,0,0,0)]).trans (c.Upar [(1,0,0,0,0)]))
    rfl
    (empty c.lawV)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r s x y => ⟨x.1, (s.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,0,3)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,0,3,0,1)) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.add (r := (3,0,1,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (1,0,3,0,1)) y.1) x.1))), (r.add (r := (1,0,0,0,1)) (s := (3,0,0,0,0)) (s.2.2.2.2.2.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (2,0,3,0,1)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,0,3,0,1)) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.add (r := (1,0,3,0,1)) (s := (1,0,0,0,0)) y.1 x.1))) (r.neg (r := (1,0,0,0,0)) x.1)), trivial⟩))

-- 40 V 0202 22002,31003
set_option maxHeartbeats 1200000 in
private lemma stationaryRow4 : 0 ≤ stationaryValues c 2 + stationaryValues c 3 - stationaryValues c 15 := by
  exact noCommon (transport c.safeV
    [(0,1,0,1,0)] [(1,3,0,0,1)] [] [(0,1,0,1,0),(1,0,0,1,1)]
    ((c.Vpar [(0,1,0,1,0)]).trans ((c.Usym1 [(0,1,0,0,0)]).trans ((c.Upar [(0,1,0,0,0)]).trans c.marginal)))
    ((c.Vsym1 [(1,3,0,0,0)]).trans ((c.Vpar [(1,3,0,0,0)]).trans (c.Upar [(1,3,0,0,0)])))
    (empty c.lawV)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r _ x y => ⟨x.1, (r.add (r := (1,3,0,0,1)) (s := (0,1,0,1,0)) y.1 x.1), trivial⟩))

-- 40 V 22,31 10011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow5 : 0 ≤ stationaryValues c 3 + stationaryValues c 16 - stationaryValues c 17 := by
  exact noCommon (transport c.safeV
    [(1,3,0,0,0)] [(1,0,0,1,1)] [] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)]
    ((c.Vpar [(1,3,0,0,0)]).trans (c.Upar [(1,3,0,0,0)]))
    rfl
    (empty c.lawV)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r s x y => ⟨(r.add (r := (3,0,0,3,0)) (s := (1,0,0,1,1)) (r.neg (r := (1,0,0,1,0)) (s.2.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (2,3,0,1,1)) (s.2.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1)))) y.1), (s.2.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (2,3,0,1,1)) (s.2.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))), (s.2.2.2.2.2.1 (r.add (r := (0,1,0,1,3)) (s := (0,1,0,1,1)) (s.2.2.2.2.2.2.2.2.2.1 (r.dbl (r := (2,3,0,1,1)) (r.add (r := (1,3,0,0,0)) (s := (1,0,0,1,1)) x.1 y.1))) (r.add (r := (3,1,0,0,0)) (s := (1,0,0,1,1)) (r.neg (r := (1,3,0,0,0)) x.1) y.1))), trivial⟩))

-- 33 V 2,0002 00202,2002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow6 : 0 ≤ stationaryValues c 18 + stationaryValues c 19 - stationaryValues c 2 - stationaryValues c 20 := by
  exact (transport c.safeV
    [(3,0,0,0,0),(0,0,0,3,0)] [(3,0,0,3,0),(0,0,1,0,1)] [(1,0,0,1,0)] [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)]
    ((c.Vpar [(3,0,0,0,0),(0,0,0,3,0)]).trans (c.Usym2 [(0,1,0,0,0),(0,0,0,1,0)]))
    ((c.Vsym1 [(3,0,0,3,0),(0,0,1,0,0)]).trans ((c.Vpar [(3,0,0,3,0),(0,0,1,0,0)]).trans ((c.Usym1 [(3,0,0,0,0),(0,0,1,1,0)]).trans ((c.Usym2 [(0,1,0,0,0),(0,0,1,0,0)]).trans (c.Upar [(0,1,0,0,0),(0,0,1,0,0)])))))
    ((c.Vpar [(1,0,0,1,0)]).trans ((c.Usym1 [(1,0,0,0,0)]).trans (c.Upar [(1,0,0,0,0)])))
    rfl
    (fun _ r _ x _ => ⟨(r.neg (r := (3,0,0,3,0)) (r.add (r := (3,0,0,0,0)) (s := (0,0,0,3,0)) x.1 x.2.1)), trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (3,0,0,3,0)) x.1), trivial⟩)
    (fun _ r _ x y => ⟨(r.neg (r := (3,0,0,0,0)) x.1), (r.neg (r := (0,0,0,3,0)) x.2.1), y.2.1, trivial⟩))

-- 33 V 2,0002 30103,1001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow7 : 0 ≤ stationaryValues c 18 + stationaryValues c 21 - stationaryValues c 2 - stationaryValues c 22 := by
  exact (transport c.safeV
    [(3,0,0,0,0),(0,0,0,3,0)] [(1,0,0,1,0),(0,0,1,1,3)] [(1,0,0,1,0)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    ((c.Vpar [(3,0,0,0,0),(0,0,0,3,0)]).trans (c.Usym2 [(0,1,0,0,0),(0,0,0,1,0)]))
    (c.Vsym1 [(1,0,0,1,0),(0,0,1,1,1)])
    ((c.Vpar [(1,0,0,1,0)]).trans ((c.Usym1 [(1,0,0,0,0)]).trans (c.Upar [(1,0,0,0,0)])))
    rfl
    (fun _ r _ x _ => ⟨(r.neg (r := (3,0,0,3,0)) (r.add (r := (3,0,0,0,0)) (s := (0,0,0,3,0)) x.1 x.2.1)), trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, trivial⟩)
    (fun _ r s x y => ⟨(r.neg (r := (3,0,0,0,0)) x.1), (s.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,0,3)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (0,0,1,0,3)) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,3,0)) y.2.1 x.2.1))) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,3,0)) y.2.1 x.2.1))), (r.neg (r := (0,0,0,3,0)) x.2.1), (r.add (r := (0,0,1,1,0)) (s := (0,0,3,3,1)) (s.2.2.2.2.2.2.1 (r.add (r := (0,0,1,0,1)) (s := (0,0,1,2,3)) (s.2.2.2.2.2.2.2.2.1 (r.dbl (r := (0,0,1,0,3)) (r.add (r := (0,0,1,1,3)) (s := (0,0,0,3,0)) y.2.1 x.2.1))) (r.add (r := (0,0,0,1,0)) (s := (0,0,1,1,3)) (r.neg (r := (0,0,0,3,0)) x.2.1) y.2.1))) (r.neg (r := (0,0,1,1,3)) y.2.1)), trivial⟩))

-- 7 V 00003,10001,00101 2,002,0002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow8 : 0 ≤ stationaryValues c 14 + stationaryValues c 23 - stationaryValues c 24 - stationaryValues c 22 := by
  exact (transport c.safeV
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,0,1)] [(3,0,0,0,0),(0,0,1,1,0),(0,0,0,3,0)] [(1,0,0,0,0),(0,0,1,0,0)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    ((c.Vpar [(3,0,0,0,0),(0,0,1,1,0),(0,0,0,3,0)]).trans (c.Usym2 [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]))
    ((c.Vpar [(1,0,0,0,0),(0,0,1,0,0)]).trans (c.Upar [(1,0,0,0,0),(0,0,1,0,0)]))
    rfl
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (3,0,0,0,0)) x.1), (r.add (r := (0,0,1,1,0)) (s := (0,0,0,3,0)) x.2.1 x.2.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.1, x.2.1, (r.neg (r := (0,0,0,3,0)) y.2.2.1), x.2.2.1, trivial⟩))

-- 40 V 00003,1001,01013 22,202,2002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow9 : 0 ≤ stationaryValues c 17 + stationaryValues c 0 - stationaryValues c 4 - stationaryValues c 25 := by
  exact (transport c.safeV
    [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0)] [(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(1,0,0,1,0),(0,1,0,1,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]
    rfl
    ((c.Vpar [(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)]).trans ((c.Usym1 [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]).trans (c.Upar [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)])))
    ((c.Vpar [(1,0,0,1,0),(0,1,0,1,0)]).trans ((c.Usym1 [(1,0,0,0,0),(0,1,0,0,0)]).trans (c.Upar [(1,0,0,0,0),(0,1,0,0,0)])))
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, x.2.1, x.2.2.1, y.2.2.1, trivial⟩))

-- 33 V 00003,10001,1001,00101 00003,1001,01013,0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow10 : 0 ≤ stationaryValues c 22 + stationaryValues c 25 - stationaryValues c 26 - stationaryValues c 11 := by
  exact (transport c.safeV
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.2.2.1, (r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.2.1), (r.add (r := (0,0,1,0,0)) (s := (0,0,0,1,0)) x.2.1 x.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.1, x.2.2.2.1, trivial⟩)
    (fun _ r _ x y => ⟨x.1, (r.add (r := (0,0,0,3,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,1,0)) x.2.2.1) y.2.2.1), x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩))

-- 40 V 00003,10001,1001,00101 10001,01,0101,001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow11 : 0 ≤ stationaryValues c 22 + stationaryValues c 27 - stationaryValues c 28 - stationaryValues c 11 := by
  exact (transport c.safeV
    [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.1, x.2.2.1, (r.add (r := (1,0,0,0,0)) (s := (0,0,0,0,1)) x.1 x.2.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, x.2.2.1, x.2.2.2.1, trivial⟩))

-- 7 V 1,00101 30101,01013
set_option maxHeartbeats 1200000 in
private lemma stationaryRow12 : 0 ≤ stationaryValues c 29 + stationaryValues c 30 - stationaryValues c 13 - stationaryValues c 31 := by
  exact (transport c.safeV
    [(0,0,1,0,1),(1,0,0,0,0)] [(0,1,0,1,3),(1,0,3,0,3)] [(1,0,3,0,3)] [(0,0,1,0,1),(0,1,0,1,3),(1,0,0,0,0)]
    (c.Vsym1 [(0,0,1,0,0),(1,0,0,0,1)])
    (c.Vsym1 [(0,1,0,1,0),(1,0,3,0,1)])
    (c.Vsym1 [(1,0,3,0,1)])
    (c.Vsym1 [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)])
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,3,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (0,0,1,0,1)) x.1) x.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, trivial⟩))

-- 40 V 10011,10001 10011,0101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow13 : 0 ≤ stationaryValues c 32 + stationaryValues c 15 - stationaryValues c 16 - stationaryValues c 33 := by
  exact (transport c.safeV
    [(0,0,0,1,0),(1,0,0,0,1)] [(0,1,0,1,0),(1,0,0,1,1)] [(1,0,0,1,1)] [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,1)) (s := (0,0,0,1,0)) x.2.1 x.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ r _ x y => ⟨(r.add (r := (0,0,0,3,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,1,0)) x.1) y.1), x.1, x.2.1, trivial⟩))

-- 33 V 00003,1001,0011 1001,1,00101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow14 : 0 ≤ stationaryValues c 26 + stationaryValues c 20 - stationaryValues c 21 - stationaryValues c 22 := by
  exact (transport c.safeV
    [(0,0,0,0,1),(1,0,0,1,0),(0,0,1,1,0)] [(1,0,0,0,0),(0,0,0,1,0),(0,0,1,0,1)] [(1,0,0,1,0),(0,0,1,1,1)] [(1,0,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨x.2.1, (r.add (r := (0,0,1,1,0)) (s := (0,0,0,0,1)) x.2.2.1 x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,0,0,1,0)) x.1 x.2.1), (r.add (r := (0,0,1,0,1)) (s := (0,0,0,1,0)) x.2.2.1 x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨y.1, (r.add (r := (0,0,0,0,3)) (s := (0,0,1,0,1)) (r.neg (r := (0,0,0,0,1)) x.1) y.2.2.1), y.2.1, x.1, trivial⟩))

-- 7 V 1,01013,00101 00003,1001,01013,0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow15 : 0 ≤ stationaryValues c 31 + stationaryValues c 25 - stationaryValues c 30 - stationaryValues c 11 := by
  exact (transport c.safeV
    [(0,0,1,0,1),(0,1,0,1,3),(1,0,0,0,0)] [(0,0,0,0,1),(1,0,0,1,0),(0,1,0,1,0),(0,0,1,1,0)] [(0,1,0,1,3),(1,0,3,0,3)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
    (c.Vsym1 [(0,0,1,0,0),(0,1,0,1,0),(1,0,0,0,1)])
    rfl
    (c.Vsym1 [(0,1,0,1,0),(1,0,3,0,1)])
    rfl
    (fun _ r _ x _ => ⟨x.2.1, (r.add (r := (0,0,3,0,3)) (s := (1,0,0,0,0)) (r.neg (r := (0,0,1,0,1)) x.1) x.2.2.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,0,0,3)) (s := (0,1,0,1,0)) (r.neg (r := (0,0,0,0,1)) x.1) x.2.2.1), (r.add (r := (0,0,3,3,3)) (s := (1,0,0,1,0)) (r.neg (r := (0,0,1,1,1)) (r.add (r := (0,0,1,1,0)) (s := (0,0,0,0,1)) x.2.2.2.1 x.1)) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.2.2.1, (r.add (r := (0,1,1,1,0)) (s := (0,0,3,3,0)) (r.add (r := (0,1,0,1,3)) (s := (0,0,1,0,1)) x.2.1 x.1) (r.neg (r := (0,0,1,1,0)) y.2.2.2.1)), (r.add (r := (0,0,0,0,3)) (s := (0,0,1,0,1)) (r.neg (r := (0,0,0,0,1)) y.1) x.1), (r.add (r := (3,0,0,0,0)) (s := (1,0,0,1,0)) (r.neg (r := (1,0,0,0,0)) x.2.2.1) y.2.1), y.1, trivial⟩))

-- 40 V 10001,01,0101 10001,001,0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow16 : 0 ≤ stationaryValues c 33 + stationaryValues c 28 - stationaryValues c 32 - stationaryValues c 27 := by
  exact (transport c.safeV
    [(0,1,0,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)] [(0,0,0,1,0),(1,0,0,0,1)] [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(1,0,0,0,1)]
    rfl
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, x.2.1, x.2.2.1, trivial⟩))

-- 7 V 10001 001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow17 : 0 ≤ stationaryValues c 2 + stationaryValues c 5 - stationaryValues c 29 := by
  exact noCommon (transport c.safeV
    [(1,0,0,0,1)] [(0,0,1,0,0)] [] [(0,0,1,0,0),(1,0,0,0,1)]
    ((c.Vsym1 [(1,0,0,0,0)]).trans ((c.Vpar [(1,0,0,0,0)]).trans (c.Upar [(1,0,0,0,0)])))
    ((c.Vpar [(0,0,1,0,0)]).trans (c.Upar [(0,0,1,0,0)]))
    (empty c.lawV)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨y.1, x.1, trivial⟩))

-- 7 U 31,101,0001 !31,101,0002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow19 : 0 ≤ stationaryValues c 35 - stationaryValues c 36 := by
  exact (transportLe c.safeU
    [(0,0,0,1,0),(1,0,1,0,0),(0,1,1,0,0)] [(0,0,0,2,0),(1,0,1,0,0),(0,1,1,0,0)]
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.dbl (r := (0,0,0,1,0)) x.1), x.2.1, x.2.2.1, trivial⟩))

-- 167 T 01 001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow20 : 0 ≤ stationaryValues c 2 + stationaryValues c 5 - stationaryValues c 19 := by
  exact noCommon (transport c.safeT
    [(0,1,0,0,0)] [(0,0,1,0,0)] [] [(0,1,0,0,0),(0,0,1,0,0)]
    c.marginal
    rfl
    (empty c.lawT)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨x.1, y.1, trivial⟩))

-- 146 U 1 0101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow21 : 0 ≤ 2 * stationaryValues c 2 - stationaryValues c 37 := by
  exact sameSides (transport c.safeU
    [(1,0,0,0,0)] [(0,1,0,1,0)] [] [(0,1,0,1,0),(1,0,0,0,0)]
    (c.Upar [(1,0,0,0,0)])
    ((c.Usym1 [(0,1,0,0,0)]).trans ((c.Upar [(0,1,0,0,0)]).trans c.marginal))
    (empty c.lawU)
    (c.Usym1 [(0,1,0,0,0),(1,0,0,1,0)])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨y.1, x.1, trivial⟩))

-- 7 U 222 0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow22 : 0 ≤ stationaryValues c 7 + stationaryValues c 5 - stationaryValues c 38 := by
  exact noCommon (transport c.safeU
    [(2,2,2,0,0)] [(0,0,1,1,0)] [] [(0,0,1,1,0),(2,2,0,2,0)]
    (c.Upar [(2,2,2,0,0)])
    ((c.Usym1 [(0,0,1,0,0)]).trans (c.Upar [(0,0,1,0,0)]))
    (empty c.lawU)
    (c.Usym1 [(0,0,1,0,0),(2,2,0,2,0)])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ r _ x y => ⟨y.1, (r.add (r := (0,0,2,2,0)) (s := (2,2,2,0,0)) (r.dbl (r := (0,0,1,1,0)) y.1) x.1), trivial⟩))

-- 67 T 1 022
set_option maxHeartbeats 1200000 in
private lemma stationaryRow23 : 0 ≤ stationaryValues c 2 + stationaryValues c 39 - stationaryValues c 40 := by
  exact noCommon (transport c.safeT
    [(1,0,0,0,0)] [(0,2,2,0,0)] [] [(1,0,0,0,0),(0,2,2,0,0)]
    rfl
    rfl
    (empty c.lawT)
    rfl
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨x.1, y.1, trivial⟩))

-- 73 U 2202 0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow24 : 0 ≤ stationaryValues c 41 + stationaryValues c 5 - stationaryValues c 38 := by
  exact noCommon (transport c.safeU
    [(2,2,0,2,0)] [(0,0,1,1,0)] [] [(0,0,1,1,0),(2,2,0,2,0)]
    rfl
    ((c.Usym1 [(0,0,1,0,0)]).trans (c.Upar [(0,0,1,0,0)]))
    (empty c.lawU)
    (c.Usym1 [(0,0,1,0,0),(2,2,0,2,0)])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ x y => ⟨y.1, x.1, trivial⟩))

-- 7 T 1,01 31,202
set_option maxHeartbeats 1200000 in
private lemma stationaryRow25 : 0 ≤ stationaryValues c 4 + stationaryValues c 42 - stationaryValues c 3 - stationaryValues c 0 := by
  exact (transport c.safeT
    [(1,0,0,0,0),(0,1,0,0,0)] [(3,1,0,0,0),(2,0,2,0,0)] [(1,3,0,0,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (0,3,0,0,0)) (s := (1,0,0,0,0)) (r.neg (r := (0,1,0,0,0)) x.2.1) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (3,1,0,0,0)) x.1), trivial⟩)
    (fun _ r s x y => ⟨x.1, x.2.1, (s.2.2.1 (r.add (r := (2,0,0,0,0)) (s := (2,0,2,0,0)) (r.dbl (r := (1,0,0,0,0)) x.1) y.2.1)), trivial⟩))

-- 67 T 31,001 1,031
set_option maxHeartbeats 1200000 in
private lemma stationaryRow26 : 0 ≤ stationaryValues c 8 + stationaryValues c 43 - stationaryValues c 9 - stationaryValues c 0 := by
  exact (transport c.safeT
    [(1,3,0,0,0),(0,0,1,0,0)] [(1,0,0,0,0),(0,3,1,0,0)] [(1,3,1,0,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,3,0,0,0)) (s := (0,0,1,0,0)) x.1 x.2.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,3,1,0,0)) x.1 x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨y.1, (r.add (r := (0,1,3,0,0)) (s := (0,0,1,0,0)) (r.neg (r := (0,3,1,0,0)) y.2.1) x.2.1), x.2.1, trivial⟩))

-- 66 T 311 331
set_option maxHeartbeats 1200000 in
private lemma stationaryRow27 : 0 ≤ stationaryValues c 6 + stationaryValues c 44 - stationaryValues c 7 - stationaryValues c 45 := by
  exact (transport c.safeT
    [(1,3,3,0,0)] [(1,1,3,0,0)] [(2,2,2,0,0)] [(0,1,0,0,0),(3,0,1,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,3,3,0,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,1,3,0,0)) x.1), trivial⟩)
    (fun _ r s x y => ⟨(s.2.1 (r.add (r := (3,1,1,0,0)) (s := (1,1,3,0,0)) (r.neg (r := (1,3,3,0,0)) x.1) y.1)), (r.add (r := (0,1,0,0,0)) (s := (3,3,1,0,0)) (s.2.1 (r.add (r := (3,1,1,0,0)) (s := (1,1,3,0,0)) (r.neg (r := (1,3,3,0,0)) x.1) y.1)) (r.neg (r := (1,1,3,0,0)) y.1)), trivial⟩))

-- 14 U 311 222,0011
set_option maxHeartbeats 1200000 in
private lemma stationaryRow28 : 0 ≤ stationaryValues c 6 + stationaryValues c 38 - stationaryValues c 7 - stationaryValues c 46 := by
  exact (transport c.safeU
    [(1,3,3,0,0)] [(0,0,1,1,0),(2,2,0,2,0)] [(2,2,2,0,0)] [(0,0,1,1,0),(3,1,0,3,0)]
    (c.Upar [(1,3,3,0,0)])
    (c.Usym1 [(0,0,1,0,0),(2,2,0,2,0)])
    (c.Upar [(2,2,2,0,0)])
    (c.Usym1 [(0,0,1,0,0),(3,1,0,1,0)])
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,3,3,0,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,2,2,0)) (s := (2,2,0,2,0)) (r.dbl (r := (0,0,1,1,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨y.1, (r.neg (r := (1,3,0,1,0)) (r.add (r := (1,3,3,0,0)) (s := (0,0,1,1,0)) x.1 y.1)), trivial⟩))

-- 6 U 1,001 301,1001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow29 : 0 ≤ 2 * stationaryValues c 24 - stationaryValues c 34 - stationaryValues c 23 := by
  exact equalSides (transport c.safeU
    [(1,0,0,0,0),(0,0,1,0,0)] [(1,0,0,1,0),(0,0,1,1,0)] [(1,0,3,0,0)] [(3,0,0,0,0),(0,0,1,1,0),(0,0,0,3,0)]
    (c.Upar [(1,0,0,0,0),(0,0,1,0,0)])
    ((c.Usym1 [(1,0,0,0,0),(0,0,1,0,0)]).trans (c.Upar [(1,0,0,0,0),(0,0,1,0,0)]))
    (c.Upar [(1,0,3,0,0)])
    (c.Usym2 [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)])
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,3,0,0)) (s := (1,0,0,0,0)) (r.neg (r := (0,0,1,0,0)) x.2.1) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,3,3,0)) (s := (1,0,0,1,0)) (r.neg (r := (0,0,1,1,0)) x.2.1) x.1), trivial⟩)
    (fun _ r _ x y => ⟨(r.neg (r := (1,0,0,0,0)) x.1), y.2.1, (r.add (r := (0,0,3,3,0)) (s := (0,0,1,0,0)) (r.neg (r := (0,0,1,1,0)) y.2.1) x.2.1), trivial⟩))

-- 67 T 1,022 031
set_option maxHeartbeats 1200000 in
private lemma stationaryRow30 : 0 ≤ stationaryValues c 40 + stationaryValues c 47 - stationaryValues c 39 - stationaryValues c 43 := by
  exact (transport c.safeT
    [(1,0,0,0,0),(0,2,2,0,0)] [(0,3,1,0,0)] [(0,2,2,0,0)] [(1,0,0,0,0),(0,3,1,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (0,3,1,0,0)) x.1), trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, trivial⟩))

-- 67 U 01,001 031,0101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow31 : 0 ≤ 2 * stationaryValues c 19 - stationaryValues c 47 - stationaryValues c 23 := by
  exact equalSides (transport c.safeU
    [(0,1,0,0,0),(0,0,1,0,0)] [(0,1,0,1,0),(0,0,1,1,0)] [(0,3,1,0,0)] [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    (c.Upar [(0,1,0,0,0),(0,0,1,0,0)])
    ((c.Usym1 [(0,1,0,0,0),(0,0,1,0,0)]).trans (c.Upar [(0,1,0,0,0),(0,0,1,0,0)]))
    (c.Upar [(0,3,1,0,0)])
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (0,3,0,0,0)) (s := (0,0,1,0,0)) (r.neg (r := (0,1,0,0,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,3,0,3,0)) (s := (0,0,1,1,0)) (r.neg (r := (0,1,0,1,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.1, x.2.1, (r.add (r := (0,0,3,0,0)) (s := (0,0,1,1,0)) (r.neg (r := (0,0,1,0,0)) x.2.1) y.2.1), trivial⟩))

-- 7 U 31,202 31,0002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow32 : 0 ≤ stationaryValues c 42 + stationaryValues c 48 - stationaryValues c 3 - stationaryValues c 49 := by
  exact (transport c.safeU
    [(3,1,0,0,0),(2,0,2,0,0)] [(0,0,0,2,0),(3,1,0,0,0)] [(1,3,0,0,0)] [(0,0,0,2,0),(3,1,0,0,0),(2,0,2,0,0)]
    (c.Upar [(3,1,0,0,0),(2,0,2,0,0)])
    rfl
    (c.Upar [(1,3,0,0,0)])
    rfl
    (fun _ r _ x _ => ⟨(r.neg (r := (3,1,0,0,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (3,1,0,0,0)) x.2.1), trivial⟩)
    (fun _ _ _ x y => ⟨y.1, x.1, x.2.1, trivial⟩))

-- 7 U 1,01,001 31,101,0002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow33 : 0 ≤ stationaryValues c 0 + stationaryValues c 36 - stationaryValues c 50 - stationaryValues c 10 := by
  exact (transport c.safeU
    [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] [(0,0,0,2,0),(1,0,1,0,0),(0,1,1,0,0)] [(1,0,1,0,0),(0,1,1,0,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    (c.Upar [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)])
    rfl
    (c.Upar [(1,0,1,0,0),(0,1,1,0,0)])
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,0,1,0,0)) x.1 x.2.2.1), (r.add (r := (0,1,0,0,0)) (s := (0,0,1,0,0)) x.2.1 x.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ r s x y => ⟨x.1, x.2.1, x.2.2.1, (r.add (r := (0,0,1,1,0)) (s := (0,0,3,0,0)) (s.2.2.2.2.2.2.1 (r.add (r := (0,0,2,0,0)) (s := (0,0,0,2,0)) (r.dbl (r := (0,0,1,0,0)) x.2.2.1) y.1)) (r.neg (r := (0,0,1,0,0)) x.2.2.1)), trivial⟩))

-- 66 U 01,301 331,1101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow34 : 0 ≤ stationaryValues c 45 + stationaryValues c 51 - stationaryValues c 44 - stationaryValues c 12 := by
  exact (transport c.safeU
    [(0,1,0,0,0),(3,0,1,0,0)] [(0,0,1,1,0),(1,1,0,1,0)] [(1,1,3,0,0)] [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)]
    (c.Upar [(0,1,0,0,0),(3,0,1,0,0)])
    (c.Usym1 [(0,0,1,0,0),(1,1,0,1,0)])
    (c.Upar [(1,1,3,0,0)])
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,3,0,0)) (s := (0,1,0,0,0)) (r.neg (r := (3,0,1,0,0)) x.2.1) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (0,0,3,3,0)) (s := (1,1,0,1,0)) (r.neg (r := (0,0,1,1,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.1, x.2.1, (r.add (r := (0,3,0,0,0)) (s := (1,1,0,1,0)) (r.neg (r := (0,1,0,0,0)) x.1) y.2.1), trivial⟩))

-- 7 T 31,101 31,301
set_option maxHeartbeats 1200000 in
private lemma stationaryRow35 : 0 ≤ stationaryValues c 50 + stationaryValues c 1 - stationaryValues c 42 - stationaryValues c 0 := by
  exact (transport c.safeT
    [(1,0,1,0,0),(0,1,1,0,0)] [(1,3,0,0,0),(1,0,3,0,0)] [(3,1,0,0,0),(2,0,2,0,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (3,0,3,0,0)) (s := (0,1,1,0,0)) (r.neg (r := (1,0,1,0,0)) x.1) x.2.1), (r.dbl (r := (1,0,1,0,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (1,3,0,0,0)) x.1), (r.dbl (r := (1,0,3,0,0)) x.2.1), trivial⟩)
    (fun _ r s x y => ⟨(s.1 (r.add (r := (1,0,3,0,0)) (s := (1,0,1,0,0)) y.2.1 x.1)), (r.add (r := (1,0,0,0,0)) (s := (3,1,0,0,0)) (s.1 (r.add (r := (1,0,3,0,0)) (s := (1,0,1,0,0)) y.2.1 x.1)) (r.neg (r := (1,3,0,0,0)) y.1)), (s.2.2.1 (r.add (r := (3,0,1,0,0)) (s := (1,0,1,0,0)) (r.neg (r := (1,0,3,0,0)) y.2.1) x.1)), trivial⟩))

-- 7 U 31,301 31,202,0002
set_option maxHeartbeats 1200000 in
private lemma stationaryRow36 : 0 ≤ stationaryValues c 1 + stationaryValues c 49 - stationaryValues c 42 - stationaryValues c 52 := by
  exact (transport c.safeU
    [(1,3,0,0,0),(1,0,3,0,0)] [(0,0,0,2,0),(3,1,0,0,0),(2,0,2,0,0)] [(3,1,0,0,0),(2,0,2,0,0)] [(3,1,0,0,0),(0,2,2,2,0),(0,3,1,0,0)]
    (c.Upar [(1,3,0,0,0),(1,0,3,0,0)])
    rfl
    (c.Upar [(3,1,0,0,0),(2,0,2,0,0)])
    (c.Usym2 [(3,1,0,0,0),(2,0,2,0,0),(1,0,1,1,0)])
    (fun _ r _ x _ => ⟨(r.neg (r := (1,3,0,0,0)) x.1), (r.dbl (r := (1,0,3,0,0)) x.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.2.1, x.2.2.1, trivial⟩)
    (fun _ r _ x y => ⟨y.2.1, (r.add (r := (2,0,2,2,0)) (s := (2,2,0,0,0)) (r.add (r := (2,0,2,0,0)) (s := (0,0,0,2,0)) y.2.2.1 y.1) (r.dbl (r := (1,3,0,0,0)) x.1)), (r.add (r := (3,0,1,0,0)) (s := (1,3,0,0,0)) (r.neg (r := (1,0,3,0,0)) x.2.1) x.1), trivial⟩))

-- 66 U 1,0101 01,1001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow37 : 0 ≤ 2 * stationaryValues c 37 - stationaryValues c 53 - stationaryValues c 54 := by
  exact equalSides (transport c.safeU
    [(0,1,0,1,0),(1,0,0,0,0)] [(0,1,0,0,0),(1,0,0,1,0)] [(1,1,0,1,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0)]
    (c.Usym1 [(0,1,0,0,0),(1,0,0,1,0)])
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,0,0)) (s := (0,1,0,1,0)) x.2.1 x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.add (r := (1,0,0,1,0)) (s := (0,1,0,0,0)) x.2.1 x.1), trivial⟩)
    (fun _ r _ x y => ⟨x.2.1, y.1, (r.add (r := (0,3,0,0,0)) (s := (0,1,0,1,0)) (r.neg (r := (0,1,0,0,0)) y.1) x.1), trivial⟩))

-- 14 U 1,0101 001,3101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow38 : 0 ≤ stationaryValues c 37 + stationaryValues c 46 - stationaryValues c 55 - stationaryValues c 12 := by
  exact (transport c.safeU
    [(0,1,0,1,0),(1,0,0,0,0)] [(0,0,1,0,0),(3,1,0,1,0)] [(1,3,0,3,0)] [(0,1,0,1,0),(3,0,1,0,0),(1,0,0,0,0)]
    (c.Usym1 [(0,1,0,0,0),(1,0,0,1,0)])
    rfl
    (c.Usym1 [(1,3,0,1,0)])
    (c.Usym1 [(0,1,0,0,0),(3,0,1,0,0),(1,0,0,1,0)])
    (fun _ r _ x _ => ⟨(r.add (r := (0,3,0,3,0)) (s := (1,0,0,0,0)) (r.neg (r := (0,1,0,1,0)) x.1) x.2.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.neg (r := (3,1,0,1,0)) x.2.1), trivial⟩)
    (fun _ r _ x y => ⟨x.1, (r.add (r := (3,0,0,0,0)) (s := (0,0,1,0,0)) (r.neg (r := (1,0,0,0,0)) x.2.1) y.1), x.2.1, trivial⟩))

-- 66 U 001,2202 1101
set_option maxHeartbeats 1200000 in
private lemma stationaryRow39 : 0 ≤ stationaryValues c 38 + stationaryValues c 53 - stationaryValues c 41 - stationaryValues c 51 := by
  exact (transport c.safeU
    [(0,0,1,0,0),(2,2,0,2,0)] [(1,1,0,1,0)] [(2,2,0,2,0)] [(0,0,1,0,0),(1,1,0,1,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.2.1, trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,1,0,1,0)) x.1), trivial⟩)
    (fun _ _ _ x y => ⟨x.1, y.1, trivial⟩))

-- 7 U 3101 1301
set_option maxHeartbeats 1200000 in
private lemma stationaryRow40 : 0 ≤ 2 * stationaryValues c 55 - stationaryValues c 41 - stationaryValues c 56 := by
  exact equalSides (transport c.safeU
    [(1,3,0,3,0)] [(1,3,0,1,0)] [(2,2,0,2,0)] [(0,0,0,1,0),(3,1,0,0,0)]
    (c.Usym1 [(1,3,0,1,0)])
    rfl
    rfl
    rfl
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,3,0,3,0)) x.1), trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (1,3,0,1,0)) x.1), trivial⟩)
    (fun _ r s x y => ⟨(r.add (r := (3,1,0,0,0)) (s := (1,3,0,1,0)) (s.2.2.2.1 (r.add (r := (1,3,0,3,0)) (s := (1,3,0,1,0)) x.1 y.1)) y.1), (s.2.2.2.1 (r.add (r := (1,3,0,3,0)) (s := (1,3,0,1,0)) x.1 y.1)), trivial⟩))

-- 66 U 1,01,0001 1,001,0001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow41 : 0 ≤ stationaryValues c 54 + stationaryValues c 23 - stationaryValues c 18 - stationaryValues c 10 := by
  exact (transport c.safeU
    [(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0)] [(3,0,0,0,0),(0,0,1,1,0),(0,0,0,3,0)] [(3,0,0,0,0),(0,0,0,3,0)] [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)]
    rfl
    (c.Usym2 [(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)])
    (c.Usym2 [(0,1,0,0,0),(0,0,0,1,0)])
    rfl
    (fun _ r _ x _ => ⟨(r.neg (r := (1,0,0,0,0)) x.1), (r.neg (r := (0,0,0,1,0)) x.2.2.1), trivial⟩)
    (fun _ _ _ x _ => ⟨x.1, x.2.2.1, trivial⟩)
    (fun _ r _ x y => ⟨x.1, x.2.1, (r.add (r := (0,0,1,1,0)) (s := (0,0,0,3,0)) y.2.1 y.2.2.1), x.2.2.1, trivial⟩))

-- 7 U 31,202,0002 31,0001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow42 : 0 ≤ stationaryValues c 49 + stationaryValues c 56 - stationaryValues c 48 - stationaryValues c 57 := by
  exact (transport c.safeU
    [(0,0,0,2,0),(3,1,0,0,0),(2,0,2,0,0)] [(0,0,0,1,0),(3,1,0,0,0)] [(0,0,0,2,0),(3,1,0,0,0)] [(0,0,0,1,0),(3,1,0,0,0),(2,0,2,0,0)]
    rfl
    rfl
    rfl
    rfl
    (fun _ _ _ x _ => ⟨x.1, x.2.1, trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (0,0,0,1,0)) x.1), x.2.1, trivial⟩)
    (fun _ _ _ x y => ⟨y.1, x.2.1, x.2.2.1, trivial⟩))

-- 7 U 31,301,0002 31,202,0001
set_option maxHeartbeats 1200000 in
private lemma stationaryRow43 : 0 ≤ stationaryValues c 52 + stationaryValues c 57 - stationaryValues c 49 - stationaryValues c 35 := by
  exact (transport c.safeU
    [(3,1,0,0,0),(0,2,2,2,0),(0,3,1,0,0)] [(0,0,0,1,0),(3,1,0,0,0),(2,0,2,0,0)] [(0,0,0,2,0),(3,1,0,0,0),(2,0,2,0,0)] [(0,0,0,3,0),(0,3,1,1,0),(3,0,1,1,0)]
    (c.Usym2 [(3,1,0,0,0),(2,0,2,0,0),(1,0,1,1,0)])
    rfl
    rfl
    (c.Usym2 [(0,0,0,1,0),(1,0,1,0,0),(0,1,1,0,0)])
    (fun _ r _ x _ => ⟨(r.add (r := (0,2,2,0,0)) (s := (0,2,2,2,0)) (r.dbl (r := (0,3,1,0,0)) x.2.2.1) x.2.1), x.1, (r.dbl (r := (3,0,1,0,0)) (r.add (r := (3,1,0,0,0)) (s := (0,3,1,0,0)) x.1 x.2.2.1)), trivial⟩)
    (fun _ r _ x _ => ⟨(r.dbl (r := (0,0,0,1,0)) x.1), x.2.1, x.2.2.1, trivial⟩)
    (fun _ r _ x y => ⟨(r.neg (r := (0,0,0,1,0)) y.1), (r.add (r := (0,3,1,0,0)) (s := (0,0,0,1,0)) x.2.2.1 y.1), (r.add (r := (0,3,1,1,0)) (s := (3,1,0,0,0)) (r.add (r := (0,3,1,0,0)) (s := (0,0,0,1,0)) x.2.2.1 y.1) x.1), trivial⟩))

set_option maxHeartbeats 3000000 in
theorem stationaryRows
    (threeRow : 0 ≤ 48 * stationaryValues c 2 + 18 * stationaryValues c 5 - 5 * stationaryValues c 24 - 5 * stationaryValues c 4 + 6 * stationaryValues c 34 + 6 * stationaryValues c 3 - 50 * stationaryValues c 0 + 12 * stationaryValues c 6 + 28 * stationaryValues c 1)
    : Tail (stationaryValues c) :=
  ⟨stationaryRow3 c,
   stationaryRow4 c,
   stationaryRow5 c,
   stationaryRow6 c,
   stationaryRow7 c,
   stationaryRow8 c,
   stationaryRow9 c,
   stationaryRow10 c,
   stationaryRow11 c,
   stationaryRow12 c,
   stationaryRow13 c,
   stationaryRow14 c,
   stationaryRow15 c,
   stationaryRow16 c,
   stationaryRow17 c,
   threeRow,
   stationaryRow19 c,
   stationaryRow20 c,
   stationaryRow21 c,
   stationaryRow22 c,
   stationaryRow23 c,
   stationaryRow24 c,
   stationaryRow25 c,
   stationaryRow26 c,
   stationaryRow27 c,
   stationaryRow28 c,
   stationaryRow29 c,
   stationaryRow30 c,
   stationaryRow31 c,
   stationaryRow32 c,
   stationaryRow33 c,
   stationaryRow34 c,
   stationaryRow35 c,
   stationaryRow36 c,
   stationaryRow37 c,
   stationaryRow38 c,
   stationaryRow39 c,
   stationaryRow40 c,
   stationaryRow41 c,
   stationaryRow42 c,
   stationaryRow43 c⟩

end GHZCross.Cert
