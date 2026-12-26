import Scores
import Bridge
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


-- Unfold just the deterministic coordinate table. No vertex labels are assigned.
theorem rows (tw : Bool) : graph tw =
  [[],
   [R],
   [G,B],
   [R,B,G],
   [G,R,G,R],
   [R,R,G,R,G],
   [G,B,G,R,G,R],
   [R,B,G,R,G,R,G],
   [G,G,B,B,R,B,B,R],
   [R,G,G,B,B,B,R,R,B],
   [G,B,B,B,G,G,B,R,R,B],
   [R,B,G,B,B,G,G,R,B,B,R],
   [G,R,G,R,R,B,B,R,(if tw then B else G),(if tw then B else G),(if tw then G else B),(if tw then G else B)],
   [R,R,G,R,G,B,R,R,B,(if tw then B else G),(if tw then B else G),(if tw then G else B),(if tw then G else B)],
   [G,B,G,R,G,R,B,R,R,B,(if tw then G else B),(if tw then G else B),(if tw then B else G),(if tw then B else G)],
   [R,B,G,R,G,R,G,R,B,B,R,(if tw then G else B),(if tw then G else B),(if tw then B else G),(if tw then B else G)]] := by
  cases tw <;> rfl

theorem visit (r g b : K) (k : Nat) (row : List Color) (tail : Graph)
    (past : List Color) (n : Nat) (f : Color → K)
    (h : ∀ i, momentFrom r g b k tail (i::past) (n+hits i row past) = f i) :
    momentFrom r g b k (row::tail) past n = draw r g b f := by
  rw [momentFrom,h,h,h]; rfl

theorem oneHit (x c y : Color) (cs ys : List Color) :
    (Nat.cast (hits x (c::cs) (y::ys)) : K) = hit c x y + Nat.cast (hits x cs ys) := by
  rw [hits,Semiring.natCast_add]
  congr 1
  have be (a b : Color) : (a == b) = true ↔ b = a := by
    cases a <;> cases b <;> constructor <;> intro he <;> (first | rfl | cases he)
  by_cases h : c = x
  · subst c
    by_cases h' : x = y
    · subst y; simp [hit,mark,be,Semiring.natCast_one,Semiring.one_mul]
    · simp [hit,mark,be,h',Ne.symm h',Semiring.natCast_zero,Semiring.one_mul]
  · simp [hit,mark,be,h,Semiring.natCast_zero,Semiring.zero_mul]

theorem score_bridge (tw : Bool) (r g b : K) (k : Nat) :
    moment tw k r g b = mean r g b (fun x => (score tw x : K)^k) := by
  unfold moment
  rw [rows]
  unfold mean block four
  apply visit; intro l0
  apply visit; intro l1
  apply visit; intro l2
  apply visit; intro l3
  apply visit; intro l4
  apply visit; intro l5
  apply visit; intro l6
  apply visit; intro l7
  apply visit; intro l8
  apply visit; intro l9
  apply visit; intro l10
  apply visit; intro l11
  apply visit; intro l12
  apply visit; intro l13
  apply visit; intro l14
  apply visit; intro l15
  rw [momentFrom]
  apply congrArg (fun t : K => t ^ k)
  simp only [Semiring.natCast_add,oneHit,show ∀ c, hits c [] [] = 0 from fun _ => rfl,
    Semiring.natCast_zero]
  cases tw <;>
    simp only [score,base,p0,p1,p2,p3,p4,p5,u,v,w,pairScore,eqSide,neSide,U,Vg,W,halves,
      plus,Y,inside,hit,if_true,if_false,Bool.false_eq_true] <;> grind
#print axioms score_bridge
end Ramsey17.Parity
