/-
Coordinate identities in Sections 1, 2 and 5. The group identities are
stated in a commutative ring, so they apply in particular in (Z/4)^n.
No entropy or probability theorem is assumed or derived in this file.
-/
import Std

namespace GHZ
open Lean.Grind

def lift (u b : Fin 2) : Nat := u.val + 2 * b.val

theorem parity (u v a b c : Fin 2) :
    (lift u a + lift v b + lift (u + v) c) % 4 = 0 ↔
    (a.val + b.val + c.val) % 2 = max u.val v.val := by
  revert u v a b c
  decide +kernel

theorem section_recovery (x y : Fin 2) (f : Fin 2 → Fin 2)
    (h : (2 * lift x (f x)) % 4 = (2 * lift y (f y)) % 4) :
    lift x (f x) = lift y (f y) := by
  have e : x = y := by
    unfold lift at h
    omega
  rw [e]

variable {R : Type} [CommRing R]

abbrev Triple (R : Type) := R × R × R
def key (t : Triple R) : R × R := (t.1 - t.2.1, t.1 - t.2.2)
def cross (s t : Triple R) : Triple R × Triple R :=
  ((-s.2.1, -s.1, t.2.2), (-t.2.1, -t.1, s.2.2))

theorem diagonal (x y z a b c : R)
    (h : key (x,y,z) = key (a,b,c)) :
    (a,b,c) = (x+(a-x),y+(a-x),z+(a-x)) := by
  simp only [key, Prod.mk.injEq] at *
  grind

theorem involution (s t : Triple R) :
    cross (cross s t).1 (cross s t).2 = (s,t) := by
  rcases s with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [cross, Prod.mk.injEq]
  grind

theorem crossed_key (x y z d : R) :
    let p := cross (x,y,z) (x+d,y+d,z+d)
    key p.1 = (x-y,-y-z-d) ∧ key p.2 = (x-y,-y-z-d) := by
  simp only [cross, key, Prod.mk.injEq]
  grind

theorem game_substitution (a b c d : R) :
    key (a+c,a,-a-b-d) = (c,a+c+a+b+d) := by
  simp only [key, Prod.mk.injEq]
  grind

theorem last_swap (b c e : R) :
    let e' := c-b-e
    (b+e', c-e') = (c-e, b+e) ∧ c-b-e' = e := by
  simp only [Prod.mk.injEq]
  grind

#print axioms parity
#print axioms section_recovery
#print axioms diagonal
#print axioms involution
#print axioms crossed_key
#print axioms game_substitution
#print axioms last_swap
end GHZ
