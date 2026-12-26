import Model
namespace Ramsey17
open Color
set_option maxHeartbeats 15000000
def special (tw : Bool) (i j k l : Nat) : Bool :=
  let e := edge tw
  e i j != e i k && e i j != e i l && e i k != e i l &&
  e i j == e k l && e i k == e j l && e i l == e j k

def specialCount (tw : Bool) : Nat :=
  sumN (fun i => sumN (fun j => sumN (fun k =>
    sumN (fun l => if special tw i j k l then 1 else 0) k) j) i) 16

theorem special_counts : specialCount false = 20 ∧ specialCount true = 4 := by
  decide +kernel

def colors := [red,green,blue]
def checkPairs (tw : Bool) : Bool :=
  let e := edge tw
  let vs := List.range 16
  vs.all fun i => vs.all fun j =>
    (i == j || e i j == e j i) &&
    colors.all fun a => colors.all fun b =>
      let t := e i j
      let target := if i == j then (if a == b then 5 else 0)
        else if a == b && a == t then 0
        else if a == b || a == t || b == t then 2 else 1
      (vs.filter fun k => k != i && k != j && e i k == a && e k j == b).length == target

theorem pair_parameters : checkPairs false = true ∧ checkPairs true = true := by
  decide +kernel
#print axioms special_counts
#print axioms pair_parameters
end Ramsey17
