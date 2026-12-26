import Twists
import ScoreBridge
import CloseForm
open Lean.Grind
namespace Ramsey17.Parity
attribute [local instance] Semiring.natCast
variable {K : Type} [CommRing K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue

-- Orientation here is A minus B. This keeps all six score gaps in the same order.
theorem difference (k : Nat) (r g b : K) :
    32 * (moment false k r g b - moment true k r g b) =
    mean r g b (fun x => diff (six x) (fun y => y^k) (base x)) := by
  rw [score_bridge false,score_bridge true]
  exact parity r g b (fun y => y^k)

theorem scaled_low (k : Nat) (hk : k < 6) (r g b : K) :
    32 * (moment false k r g b - moment true k r g b) = 0 := by
  rw [difference]
  refine Eq.trans ?_ (meanLinear r g b).zero
  apply congrArg (mean r g b); funext x
  exact diff_low (six x) k hk (powers k) (base x)

theorem scaled_sixth (r g b : K) (norm : r+g+b=1) :
    32 * (moment false 6 r g b - moment true 6 r g b) =
      32 * (-(11520 * target r g b)) := by
  rw [difference]
  have h (x : Board) :
      diff (six x) (fun y : K => y^6) (base x) = gaps (six x) * (720:K) := by
    rw [← fac_six]
    exact diff_top (six x) (powers 6) (base x)
  simp only [h]
  rw [post (meanLinear r g b) (fun x => gaps (six x)) 720]
  unfold six
  rw [factor,formula r g b norm,norm]
  grind

-- The only cancellation required of the coefficient ring is injectivity of 32.
open Std
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
open OrderedRing

theorem cancel32 (x y : K) (h : 32*x=32*y) : x=y := by grind

theorem lower (k : Nat) (hk : k < 6) (r g b : K) :
    moment true k r g b = moment false k r g b := by
  have eq (x y : K) (h : 32*(x-y)=0) : y=x := by grind
  exact eq _ _ (scaled_low k hk r g b)

theorem sixth_formula (r g b : K) (norm : r+g+b=1) :
    moment true 6 r g b - moment false 6 r g b =
      11520*(r*g*b)^2*((1-2*r)^2+2*g*b)*((1-2*g)^2+2*b*r)*((1-2*b)^2+2*r*g) := by
  have e := cancel32 _ _ (scaled_sixth r g b norm)
  have rev (x y z : K) (h : x-y= -z) : y-x=z := by grind
  rw [rev _ _ _ e]
  unfold target
  grind

theorem boundary (r g b : K) (norm : r+g+b=1) (hz : r*g*b=0) :
    moment true 6 r g b = moment false 6 r g b := by
  have zero (x y : K) (h : x-y=0) : x=y := by grind
  apply zero
  rw [sixth_formula r g b norm,hz]
  grind

private theorem factor_pos (x y z : K) (hy : 0 < y) (hz : 0 < z) :
    0 < (1-2*x)^2+2*y*z := by
  have hs : 0 ≤ (1-2*x)^2 := sq_nonneg
  have hp := mul_pos (mul_pos (show (0:K) < 2 by grind) hy) hz
  grind

theorem separated (r g b : K) (norm : r+g+b=1) (hr : 0 < r) (hg : 0 < g) (hb : 0 < b) :
    moment false 6 r g b < moment true 6 r g b := by
  have gt (x y : K) (h : 0 < x-y) : y < x := by grind
  apply gt
  rw [sixth_formula r g b norm,Semiring.pow_two]
  have hp := mul_pos (mul_pos hr hg) hb
  exact mul_pos (mul_pos (mul_pos (mul_pos (by grind) (mul_pos hp hp))
    (factor_pos r g b hg hb)) (factor_pos g b r hb hr)) (factor_pos b r g hr hg)

-- An explicit instance guards against accidental strengthening of the type classes.
theorem rational_sixth (r g b : Rat) (norm : r+g+b=1) :
    moment true 6 r g b - moment false 6 r g b =
      11520*(r*g*b)^2*((1-2*r)^2+2*g*b)*((1-2*g)^2+2*b*r)*((1-2*b)^2+2*r*g) :=
  sixth_formula r g b norm

#print axioms rational_sixth
#print axioms scaled_low
#print axioms scaled_sixth
#print axioms lower
#print axioms sixth_formula
#print axioms boundary
#print axioms separated
end Ramsey17.Parity
