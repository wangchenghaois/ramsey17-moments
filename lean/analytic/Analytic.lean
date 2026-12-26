import Blocks
import Contraction
import Fourier
namespace Ramsey17.Analytic
open Lean.Grind Block Color
variable {K : Type} [CommRing K]
set_option maxHeartbeats 5000000

-- Joint moments of a family of indicator functions on one color label.
def labels (p : Vec K) (xs : List Color) :=
  dot p fun i => (xs.map (fun a => if i=a then (1:K) else 0)).foldr (· * ·) 1

theorem third (p : Vec K) (unit : p red + p green + p blue = 1) (a b c : Color) :
    cumulant (labels p) [a,b,c] = cubic p 1 a b c := by
  rw [cumulant]
  simp only [cuts,List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,dite_true,dite_false]
  rw [cumulant, cumulant]
  simp only [cuts,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,dite_true,dite_false]
  rw [cumulant]
  simp only [cuts,List.length_nil,Nat.reduceLT,dite_false]
  cases a <;> cases b <;> cases c <;>
    simp only [labels,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,cubic,
      dot,center,reduceCtorEq,if_true,if_false,Semiring.mul_one,
      Semiring.mul_zero] <;> grind
#print axioms third
#print axioms core_formula
#print axioms fourier_sum
#print axioms Ramsey17.Block.iid_partition
end Ramsey17.Analytic
