import Boxes
import Differences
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

def mark (c x : Color) : K := if c=x then 1 else 0
def hit (c x y : Color) : K := mark c x * mark c y
def inside (q : Q) : K :=
  hit R q.a q.b + hit R q.c q.d + hit B q.a q.c +
  hit B q.b q.d + hit G q.a q.d + hit G q.b q.c
def base (w : Board) : K := inside w.a + inside w.b + inside w.c + inside w.d

def plus (q : Q) (c : Color) : K := mark c q.a + mark c q.b
def halves (q : Q) (c : Color) : Pair K := (plus q c, plus (Y q) c)
def U (q : Q) (c : Color) : Pair K := halves ⟨q.a,q.c,q.b,q.d⟩ c
def Vg (q : Q) (c : Color) : Pair K := halves ⟨q.a,q.d,q.b,q.c⟩ c
def W (q : Q) (c : Color) : Pair K := halves q c

def eqSide (a b : Pair K) := a.1*b.1 + a.2*b.2
def neSide (a b : Pair K) := a.1*b.2 + a.2*b.1
def pairScore (d : Q → Color → Pair K) (i j : Color) (q t : Q) : Pair K :=
  (eqSide (d q i) (d t i) + neSide (d q j) (d t j),
   neSide (d q i) (d t i) + eqSide (d q j) (d t j))
def u (i j : Q) : Pair K := pairScore U R G i j
def v (i j : Q) : Pair K := pairScore Vg R B i j
def w (i j : Q) : Pair K := pairScore W B G i j

def p0 (x : Board) : Pair K := w x.a x.d
def p1 (x : Board) : Pair K := u x.a x.b
def p2 (x : Board) : Pair K := v x.a x.c
def p3 (x : Board) : Pair K := w x.b x.c
def p4 (x : Board) : Pair K := v x.b x.d
def p5 (x : Board) : Pair K := u x.c x.d

def score (tw : Bool) (x : Board) : K :=
  base x + (p5 x).1 + (p4 x).1 + (p3 x).1 + (p2 x).1 + (p1 x).1 +
    (if tw then (p0 x).2 else (p0 x).1)

theorem insideX (q : Q) : (inside (X q):K) = inside q := by
  simp only [inside,X,hit]; grind
theorem insideY (q : Q) : (inside (Y q):K) = inside q := by
  simp only [inside,Y,hit]; grind
theorem insideZ (q : Q) : (inside (Z q):K) = inside q := by
  simp only [inside,Z,hit]; grind
theorem uComm (a b : Q) : (u a b : Pair K) = u b a := by
  unfold u pairScore eqSide neSide; congr 1 <;> grind
theorem vComm (a b : Q) : (v a b : Pair K) = v b a := by
  unfold v pairScore eqSide neSide; congr 1 <;> grind
theorem wComm (a b : Q) : (w a b : Pair K) = w b a := by
  unfold w pairScore eqSide neSide; congr 1 <;> grind
theorem uX (q a : Q) : (u (X q) a : Pair K) = (u q a).swap := by
  simp only [u,pairScore,eqSide,neSide,U,halves,plus,X,Y,Prod.swap]
  congr 1 <;> grind
theorem vX (q a : Q) : (v (X q) a : Pair K) = (v q a).swap := by
  simp only [v,pairScore,eqSide,neSide,Vg,halves,plus,X,Y,Prod.swap]
  congr 1 <;> grind
theorem wX (q a : Q) : (w (X q) a : Pair K) = w q a := by
  simp only [w,pairScore,eqSide,neSide,W,halves,plus,X,Y]
  congr 1 <;> grind
theorem uY (q a : Q) : (u (Y q) a : Pair K) = u q a := by
  simp only [u,pairScore,eqSide,neSide,U,halves,plus,Y]
  congr 1 <;> grind
theorem vY (q a : Q) : (v (Y q) a : Pair K) = (v q a).swap := by
  simp only [v,pairScore,eqSide,neSide,Vg,halves,plus,Y,Prod.swap]
  congr 1 <;> grind
theorem wY (q a : Q) : (w (Y q) a : Pair K) = (w q a).swap := by
  simp only [w,pairScore,eqSide,neSide,W,halves,plus,Y,Prod.swap]
  congr 1 <;> grind
theorem uZ (q a : Q) : (u (Z q) a : Pair K) = (u q a).swap := by
  simp only [u,pairScore,eqSide,neSide,U,halves,plus,Z,Y,Prod.swap]
  congr 1 <;> grind
theorem vZ (q a : Q) : (v (Z q) a : Pair K) = v q a := by
  simp only [v,pairScore,eqSide,neSide,Vg,halves,plus,Z,Y]
  congr 1 <;> grind
theorem wZ (q a : Q) : (w (Z q) a : Pair K) = (w q a).swap := by
  simp only [w,pairScore,eqSide,neSide,W,halves,plus,Z,Y,Prod.swap]
  congr 1 <;> grind
end Ramsey17.Parity
