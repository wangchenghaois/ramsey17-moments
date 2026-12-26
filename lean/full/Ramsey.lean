import Algebra
import LocalCounts
import Formula
namespace Ramsey17
open Lean.Grind
variable {R : Type} [CommRing R]
private theorem eq_of_diff {x y : R} (h : x-y=0) : x=y := by grind

theorem lower (k : Nat) (hk : k < 6) (r g b : R) :
    moment true k r g b = moment false k r g b := by
  apply eq_of_diff
  rw [bridge, coeff k (by omega), answer, if_neg (by omega), eval_zeros]

theorem sixth_formula (r g b : R) (h : r+g+b=1) :
    moment true 6 r g b - moment false 6 r g b = factored r g b := by
  rw [bridge, coeff 6 (by decide), show answer 6 = sixth from rfl, eval_sixth]
  unfold homogeneous factored
  rw [h]
  grind

theorem boundary (r g b : R) (h : r+g+b=1) (hz : r*g*b=0) :
    moment true 6 r g b = moment false 6 r g b := by
  apply eq_of_diff
  rw [sixth_formula r g b h, factored, hz]
  grind

open Std
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing
private theorem factor_pos (x y z : R) (hy : 0 < y) (hz : 0 < z) :
    0 < (1-2*x)^2+2*y*z := by
  have hs : 0 ≤ (1-2*x)^2 := sq_nonneg
  have hp := mul_pos (mul_pos (show (0:R) < 2 by grind) hy) hz
  grind

private theorem greater {x y : R} (h : 0 < x-y) : y < x := by grind

theorem separated (r g b : R) (h : r+g+b=1) (hr : 0 < r) (hg : 0 < g) (hb : 0 < b) :
    moment false 6 r g b < moment true 6 r g b := by
  apply greater
  rw [sixth_formula r g b h, factored, Semiring.pow_two]
  have hp := mul_pos (mul_pos hr hg) hb
  exact mul_pos (mul_pos (mul_pos (mul_pos (by grind) (mul_pos hp hp))
    (factor_pos r g b hg hb)) (factor_pos g b r hb hr)) (factor_pos b r g hr hg)

#print axioms lower
#print axioms sixth_formula
#print axioms boundary
#print axioms separated
end Ramsey17
