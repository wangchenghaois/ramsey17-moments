import Model
namespace Ramsey17
set_option maxHeartbeats 4000000

-- Candidate coefficient tables. Nothing here is assumed:
-- count_certificate recomputes all entries from graph false/true.
def zeros : List (List Int) := List.replicate 17 (List.replicate 17 0)
def sixth : List (List Int) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,11520,46080,-34560,-184320,23040,276480,23040,-184320,-34560,46080,11520,0,0,0,0],
   [0,0,46080,276480,138240,-322560,-138240,-138240,-322560,138240,276480,46080,0,0,0,0,0],
   [0,0,-34560,138240,138240,967680,2004480,967680,138240,138240,-34560,0,0,0,0,0,0],
   [0,0,-184320,-322560,967680,4700160,4700160,967680,-322560,-184320,0,0,0,0,0,0,0],
   [0,0,23040,-138240,2004480,4700160,2004480,-138240,23040,0,0,0,0,0,0,0,0],
   [0,0,276480,-138240,967680,967680,-138240,276480,0,0,0,0,0,0,0,0,0],
   [0,0,23040,-322560,138240,-322560,23040,0,0,0,0,0,0,0,0,0,0],
   [0,0,-184320,138240,138240,-184320,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,-34560,276480,-34560,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,46080,46080,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,11520,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def answer (k : Nat) : List (List Int) := if k = 6 then sixth else zeros

theorem old_triangles : noOld false = true ∧ noOld true = true := by decide +kernel
theorem count_certificate : tables = (List.range 7).map answer := by native_decide
#print axioms count_certificate

theorem coeff (k : Nat) (hk : k < 7) :
    table k (hist false) (hist true) = answer k := by
  have eq := congrArg (fun x : List (List (List Int)) => x[k]?) count_certificate
  change ((List.range 7).map (fun j => table j (hist false) (hist true)))[k]? =
    ((List.range 7).map answer)[k]? at eq
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_range hk] at eq
  exact Option.some.inj eq
end Ramsey17
