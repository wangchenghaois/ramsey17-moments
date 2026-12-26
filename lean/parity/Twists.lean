import Scores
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

theorem grow (r g b : K) (f : K → K)
    (p q : Board → Pair K) (ps : Board → List (Pair K)) (z : Board → K)
    (t : Board → Board) (inv : Inv (mean r g b) t)
    (rel : ∀ x, p (t x) = (p x).swap ∧ q (t x) = (q x).swap ∧
      ps (t x) = ps x ∧ z (t x) = z x) :
    2 * mean r g b (fun x => diff (p x :: ps x) f (z x + (q x).1)) =
    mean r g b (fun x => diff (q x :: p x :: ps x) f (z x)) := by
  let F := fun x => diff (p x :: ps x) f (z x + (q x).1)
  change 2*mean r g b F = _
  rw [show 2*mean r g b F = mean r g b F + mean r g b (fun x => F (t x)) by rw [inv]; grind,
    ← (meanLinear r g b).add]
  apply congrArg (mean r g b)
  funext x
  obtain ⟨hp,hq,hps,hz⟩ := rel x
  unfold F
  rw [hp,hq,hps,hz]
  simp only [diff,Prod.swap]
  grind

theorem uYR (a q : Q) : (u a (Y q) : Pair K) =
    u a q := by
  rw [uComm,uY,uComm q a]
theorem vYR (a q : Q) : (v a (Y q) : Pair K) =
    (v a q).swap := by
  rw [vComm,vY,vComm q a]
theorem wYR (a q : Q) : (w a (Y q) : Pair K) =
    (w a q).swap := by
  rw [wComm,wY,wComm q a]
theorem uXR (a q : Q) : (u a (X q) : Pair K) =
    (u a q).swap := by
  rw [uComm,uX,uComm q a]
theorem vXR (a q : Q) : (v a (X q) : Pair K) =
    (v a q).swap := by
  rw [vComm,vX,vComm q a]
theorem wXR (a q : Q) : (w a (X q) : Pair K) =
    w a q := by
  rw [wComm,wX,wComm q a]


theorem step0 (r g b : K) (f : K → K) :
    2 * mean r g b (fun x => diff [p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1 + (p1 x).1)) =
    mean r g b (fun x => diff [p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1)) := by
  apply grow r g b f p0 p1 (fun x => []) (fun x => base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1) (atA Z) (liftA (invZ r g b))
  intro x
  simp only [p0,p1,p2,p3,p4,p5,base,atA,insideZ,uZ,vZ,wZ,and_self] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step1 (r g b : K) (f : K → K) :
    2 * mean r g b (fun x => diff [p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1)) =
    mean r g b (fun x => diff [p2 x,p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1)) := by
  apply grow r g b f p1 p2 (fun x => [p0 x]) (fun x => base x + (p5 x).1 + (p4 x).1 + (p3 x).1) (atA X) (liftA (invX r g b))
  intro x
  simp only [p0,p1,p2,p3,p4,p5,base,atA,insideX,uX,vX,wX,and_self] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step2 (r g b : K) (f : K → K) :
    2 * mean r g b (fun x => diff [p2 x,p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1)) =
    mean r g b (fun x => diff [p3 x,p2 x,p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1)) := by
  apply grow r g b f p2 p3 (fun x => [p1 x,p0 x]) (fun x => base x + (p5 x).1 + (p4 x).1) (atC Y) (liftC (invY r g b))
  intro x
  simp only [p0,p1,p2,p3,p4,p5,base,atC,insideY,uY,vYR,wYR,and_self] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step3 (r g b : K) (f : K → K) :
    2 * mean r g b (fun x => diff [p3 x,p2 x,p1 x,p0 x] f (base x + (p5 x).1 + (p4 x).1)) =
    mean r g b (fun x => diff [p4 x,p3 x,p2 x,p1 x,p0 x] f (base x + (p5 x).1)) := by
  apply grow r g b f p3 p4 (fun x => [p2 x,p1 x,p0 x]) (fun x => base x + (p5 x).1) (atB Y) (liftB (invY r g b))
  intro x
  simp only [p0,p1,p2,p3,p4,p5,base,atB,insideY,vY,wY,uYR,and_self] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step4 (r g b : K) (f : K → K) :
    2 * mean r g b (fun x => diff [p4 x,p3 x,p2 x,p1 x,p0 x] f (base x + (p5 x).1)) =
    mean r g b (fun x => diff [p5 x,p4 x,p3 x,p2 x,p1 x,p0 x] f (base x)) := by
  apply grow r g b f p4 p5 (fun x => [p3 x,p2 x,p1 x,p0 x]) (fun x => base x) (atD X) (liftD (invX r g b))
  intro x
  simp only [p0,p1,p2,p3,p4,p5,base,atD,insideX,uXR,vXR,wXR,and_self] <;> exact ⟨rfl,rfl,rfl,rfl⟩

def six (x : Board) : List (Pair K) := [p5 x,p4 x,p3 x,p2 x,p1 x,p0 x]

theorem parity (r g b : K) (f : K → K) :
    32 * (mean r g b (fun x => f (score false x)) - mean r g b (fun x => f (score true x))) =
    mean r g b (fun x => diff (six x) f (base x)) := by
  have first : mean r g b (fun x => f (score false x)) - mean r g b (fun x => f (score true x)) =
      mean r g b (fun x => diff [p0 x] f (base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1 + (p1 x).1)) := by
    rw [← (meanLinear r g b).sub]
    rfl
  rw [first]
  unfold six
  rw [← step4 r g b f, ← step3 r g b f, ← step2 r g b f, ← step1 r g b f, ← step0 r g b f]
  grind

#print axioms parity
end Ramsey17.Parity
