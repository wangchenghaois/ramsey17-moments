import Network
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

def target (r g b : K) : K :=
  (r*g*b)^2*((1-2*r)^2+2*g*b)*((1-2*g)^2+2*b*r)*((1-2*b)^2+2*r*g)

-- The three slots correspond to the three nonconstant characters of a block.
theorem tRRB (r g b : K) : tensor r g b R R B =
    r*b*(2*r-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tRRG (r g b : K) : tensor r g b R R G =
    r*g*(2*r-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tRBB (r g b : K) : tensor r g b R B B =
    b*r*(2*b-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tRBG (r g b : K) : tensor r g b R B G =
    2*r*g*b := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tGRB (r g b : K) : tensor r g b G R B =
    2*r*g*b := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tGRG (r g b : K) : tensor r g b G R G =
    g*r*(2*g-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tGBB (r g b : K) : tensor r g b G B B =
    b*g*(2*b-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind
theorem tGBG (r g b : K) : tensor r g b G B G =
    g*b*(2*g-(r+g+b)) := by
  simp only [tensor,raw3,draw,mark,reduceCtorEq,if_true,if_false]
  grind

def tetra (a b c d e f g h : K) : K :=
  let p := a^2-e^2
  let q := b^2-f^2
  let u := c^2-g^2
  let v := d^2-h^2
  p^2+q^2+u^2+v^2 -
    2*((a*b-e*f)^2+(a*c-e*g)^2+(b*d-f*h)^2+(c*d-g*h)^2) +
    4*(a*d-e*h)*(b*c-f*g)

theorem compress (t : Three K) :
    network t = tetra (t R R B) (t R R G) (t R B B) (t R B G)
                      (t G R B) (t G R G) (t G B B) (t G B G) := by
  simp only [network,signs,pick,join,tetra]
  grind

theorem formula (r g b : K) (norm : r+g+b=1) :
    network (tensor r g b) = -2*target r g b := by
  rw [compress,tRRB,tRRG,tRBB,tRBG,tGRB,tGRG,tGBB,tGBG]
  unfold tetra target
  rw [show b=1-r-g by grind]
  grind
#print axioms formula
end Ramsey17.Parity
