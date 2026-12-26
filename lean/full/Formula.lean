import Bridge
import Certificate
namespace Ramsey17
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [CommRing R]
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def factored (r g b : R) : R :=
  11520*(r*g*b)^2*((1-2*r)^2+2*g*b)*((1-2*g)^2+2*b*r)*((1-2*b)^2+2*r*g)

def homogeneous (r g b : R) : R :=
  let s := r+g+b
  11520*s^4*(r*g*b)^2*((s-2*r)^2+2*g*b)*((s-2*g)^2+2*b*r)*((s-2*b)^2+2*r*g)

theorem sum17 (f : Nat → R) : sumN f 17 =
  0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by rfl

theorem eval_zeros (r g b : R) : evalTable r g b zeros = 0 := by
  have h (i j : Nat) (hi : i < 17) (hj : j < 17) :
      ((zeros[i]?.getD [])[j]?).getD 0 = 0 := by
    unfold zeros
    rw [List.getElem?_replicate,if_pos hi, Option.getD_some, List.getElem?_replicate,if_pos hj]; rfl
  unfold evalTable
  refine Eq.trans (sum_congr _ (fun _ => (0:R)) ?_) (sum_zero 17)
  intro i hi
  refine Eq.trans (sum_congr _ (fun _ => (0:R)) ?_) (sum_zero 17)
  intro j hj
  rw [h i j hi hj,Ring.intCast_zero,Semiring.zero_mul]


theorem eval_sixth (r g b : R) :
    evalTable r g b sixth = homogeneous r g b := by
  simp [evalTable,sixth,sum17,mon,Ring.intCast_zero,Semiring.zero_mul,Semiring.add_zero,homogeneous]
  grind

#print axioms eval_sixth
end Ramsey17
