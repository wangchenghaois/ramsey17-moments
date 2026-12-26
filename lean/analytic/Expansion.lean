import Patterns
open Lean.Grind
namespace Ramsey17.Analytic
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]

abbrev Vec (K : Type) := Color → K
def dot (a f : Vec K) := a R*f R + a G*f G + a B*f B
def x (a : Vec K) := a R - a B
def y (a : Vec K) := a G - a B
theorem dist (a f g : Vec K) :
    dot a (fun i => -(f i+g i)) = -(dot a f+dot a g) := by unfold dot; grind

theorem reduceDot (a f : Vec K) (u : f B = -(f R + f G)) :
    dot a f = x a * f R + y a * f G := by unfold dot x y; rw [u]; grind

def form (a b c d e f : Vec K) : K :=
  (-4)*y a*y b*x c*x d*y e*y f +
  2*y a*y b*x c*x d*y e*x f +
  2*y a*y b*x c*x d*x e*y f +
  (-4)*y a*x b*y c*y d*x e*y f +
  2*y a*x b*y c*y d*x e*x f +
  2*y a*x b*y c*x d*x e*y f +
  2*y a*x b*x c*y d*x e*y f +
  2*y a*x b*x c*x d*y e*y f +
  (-4)*y a*x b*x c*x d*x e*y f +
  (-4)*x a*y b*y c*y d*y e*x f +
  2*x a*y b*y c*y d*x e*x f +
  2*x a*y b*y c*x d*y e*x f +
  2*x a*y b*x c*y d*y e*x f +
  2*x a*y b*x c*x d*y e*y f +
  (-4)*x a*y b*x c*x d*y e*x f +
  2*x a*x b*y c*y d*y e*x f +
  2*x a*x b*y c*y d*x e*y f +
  (-4)*x a*x b*y c*y d*x e*x f

def eval (D : Tensor K) (a b c d e f : Vec K) : K := (dot a fun a0 => (dot b fun b0 => (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0))))))
variable {D : Tensor K} {h : K}
theorem step0 (q : Rules D h) (a b c d e f : Vec K) :
    (dot a fun a0 => (dot b fun b0 => (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0)))))) =
    x a * (dot b fun b0 => (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D R b0 c0 d0 e0 f0))))) + y a * (dot b fun b0 => (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D G b0 c0 d0 e0 f0))))) := by
  apply reduceDot
  simp only [q.blue0, dist]

theorem step1 (q : Rules D h) (a0 : Color) (b c d e f : Vec K) :
    (dot b fun b0 => (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0))))) =
    x b * (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 R c0 d0 e0 f0)))) + y b * (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 G c0 d0 e0 f0)))) := by
  apply reduceDot
  simp only [q.blue1, dist]

theorem step2 (q : Rules D h) (a0 b0 : Color) (c d e f : Vec K) :
    (dot c fun c0 => (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0)))) =
    x c * (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 R d0 e0 f0))) + y c * (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 G d0 e0 f0))) := by
  apply reduceDot
  simp only [q.blue2, dist]

theorem step3 (q : Rules D h) (a0 b0 c0 : Color) (d e f : Vec K) :
    (dot d fun d0 => (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0))) =
    x d * (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 R e0 f0)) + y d * (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 G e0 f0)) := by
  apply reduceDot
  simp only [q.blue3, dist]

theorem step4 (q : Rules D h) (a0 b0 c0 d0 : Color) (e f : Vec K) :
    (dot e fun e0 => (dot f fun f0 => D a0 b0 c0 d0 e0 f0)) =
    x e * (dot f fun f0 => D a0 b0 c0 d0 R f0) + y e * (dot f fun f0 => D a0 b0 c0 d0 G f0) := by
  apply reduceDot
  simp only [q.blue4, dist]

theorem step5 (q : Rules D h) (a0 b0 c0 d0 e0 : Color) (f : Vec K) :
    (dot f fun f0 => D a0 b0 c0 d0 e0 f0) =
    x f * D a0 b0 c0 d0 e0 R + y f * D a0 b0 c0 d0 e0 G := by
  apply reduceDot
  simp only [q.blue5]


theorem expansion (q : Rules D h) (cancel : ∀ u : K, 2*u=0 → u=0) (a b c d e f : Vec K) :
    eval D a b c d e f = h * form a b c d e f := by
  obtain ⟨hm,ht,hc⟩ := q.determine cancel
  simp only [eval, ↓ step0 q, ↓ step1 q, ↓ step2 q, ↓ step3 q, ↓ step4 q, step5 q,
    q.pGGGGGG, q.pGGGGGR, q.pGGGGRG, q.pGGGGRR, q.pGGGRGG, q.pGGGRGR, q.pGGGRRG, q.pGGGRRR, q.pGGRGGG, q.pGGRGGR, q.pGGRGRG, q.pGGRGRR, q.pGGRRGG, q.pGGRRGR, q.pGGRRRG, q.pGGRRRR, q.pGRGGGG, q.pGRGGGR, q.pGRGGRG, q.pGRGGRR, q.pGRGRGG, q.pGRGRGR, q.pGRGRRG, q.pGRGRRR, q.pGRRGGG, q.pGRRGGR, q.pGRRGRG, q.pGRRGRR, q.pGRRRGG, q.pGRRRGR, q.pGRRRRR, q.pRGGGGG, q.pRGGGRG, q.pRGGGRR, q.pRGGRGG, q.pRGGRRG, q.pRGGRRR, q.pRGRGGG, q.pRGRGGR, q.pRGRGRG, q.pRGRGRR, q.pRGRRGG, q.pRGRRGR, q.pRGRRRG, q.pRGRRRR, q.pRRGGGG, q.pRRGGGR, q.pRRGGRG, q.pRRGGRR, q.pRRGRGG, q.pRRGRGR, q.pRRGRRG, q.pRRGRRR, q.pRRRGGG, q.pRRRGGR, q.pRRRGRG, q.pRRRGRR, q.pRRRRGG, q.pRRRRGR, q.pRRRRRG, q.pRRRRRR, hm, ht, hc, Semiring.mul_zero, Semiring.add_zero]
  unfold form
  grind
#print axioms expansion
theorem sym0 (a b c d e f : Vec K) : form a b c d e f = form a d e b c f := by unfold form; grind
theorem sym1 (a b c d e f : Vec K) : form a b c d e f = form b a c d f e := by unfold form; grind
theorem sym2 (a b c d e f : Vec K) : form a b c d e f = form a c b e d f := by unfold form; grind
