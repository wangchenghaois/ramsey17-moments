import Expansion
import Algebra
open Lean.Grind
namespace Ramsey17.Analytic
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]

def prob (r g b : K) : Vec K | R => r | G => g | B => b
def center (p : Vec K) (s : K) (i a : Color) := (if i=a then s else 0)-p a
def link (p : Vec K) (s : K) (i j : Color) : Vec K := fun a => center p s i a * center p s j a
def pattern (p : Vec K) (s : K) (i j k l : Color) :=
  form (link p s i j) (link p s i k) (link p s i l) (link p s j k) (link p s j l) (link p s k l)
def mix (p : Vec K) (s : K) :=
  dot p fun i => dot p fun j => dot p fun k => dot p fun l => pattern p s i j k l

theorem rev (p : Vec K) (s : K) (i j : Color) : link p s i j = link p s j i := by
  funext a
  unfold link
  grind
theorem move0 (p : Vec K) (s : K) (i j k l : Color) : pattern p s i j k l = pattern p s j i k l := by
  unfold pattern
  rw [sym0, rev p s i j]
theorem move1 (p : Vec K) (s : K) (i j k l : Color) : pattern p s i j k l = pattern p s i k j l := by
  unfold pattern
  rw [sym1, rev p s j k]
theorem move2 (p : Vec K) (s : K) (i j k l : Color) : pattern p s i j k l = pattern p s i j l k := by
  unfold pattern
  rw [sym2, rev p s k l]
theorem sortRRGR (p : Vec K) (s : K) : pattern p s R R G R = pattern p s R R R G := by
  rw [move2 p s R R G R]
theorem sortRRBR (p : Vec K) (s : K) : pattern p s R R B R = pattern p s R R R B := by
  rw [move2 p s R R B R]
theorem sortRRBG (p : Vec K) (s : K) : pattern p s R R B G = pattern p s R R G B := by
  rw [move2 p s R R B G]
theorem sortRGRR (p : Vec K) (s : K) : pattern p s R G R R = pattern p s R R R G := by
  rw [move1 p s R G R R, move2 p s R R G R]
theorem sortRGRG (p : Vec K) (s : K) : pattern p s R G R G = pattern p s R R G G := by
  rw [move1 p s R G R G]
theorem sortRGRB (p : Vec K) (s : K) : pattern p s R G R B = pattern p s R R G B := by
  rw [move1 p s R G R B]
theorem sortRGGR (p : Vec K) (s : K) : pattern p s R G G R = pattern p s R R G G := by
  rw [move2 p s R G G R, move1 p s R G R G]
theorem sortRGBR (p : Vec K) (s : K) : pattern p s R G B R = pattern p s R R G B := by
  rw [move2 p s R G B R, move1 p s R G R B]
theorem sortRGBG (p : Vec K) (s : K) : pattern p s R G B G = pattern p s R G G B := by
  rw [move2 p s R G B G]
theorem sortRBRR (p : Vec K) (s : K) : pattern p s R B R R = pattern p s R R R B := by
  rw [move1 p s R B R R, move2 p s R R B R]
theorem sortRBRG (p : Vec K) (s : K) : pattern p s R B R G = pattern p s R R G B := by
  rw [move1 p s R B R G, move2 p s R R B G]
theorem sortRBRB (p : Vec K) (s : K) : pattern p s R B R B = pattern p s R R B B := by
  rw [move1 p s R B R B]
theorem sortRBGR (p : Vec K) (s : K) : pattern p s R B G R = pattern p s R R G B := by
  rw [move1 p s R B G R, move2 p s R G B R, move1 p s R G R B]
theorem sortRBGG (p : Vec K) (s : K) : pattern p s R B G G = pattern p s R G G B := by
  rw [move1 p s R B G G, move2 p s R G B G]
theorem sortRBGB (p : Vec K) (s : K) : pattern p s R B G B = pattern p s R G B B := by
  rw [move1 p s R B G B]
theorem sortRBBR (p : Vec K) (s : K) : pattern p s R B B R = pattern p s R R B B := by
  rw [move2 p s R B B R, move1 p s R B R B]
theorem sortRBBG (p : Vec K) (s : K) : pattern p s R B B G = pattern p s R G B B := by
  rw [move2 p s R B B G, move1 p s R B G B]
theorem sortGRRR (p : Vec K) (s : K) : pattern p s G R R R = pattern p s R R R G := by
  rw [move0 p s G R R R, move1 p s R G R R, move2 p s R R G R]
theorem sortGRRG (p : Vec K) (s : K) : pattern p s G R R G = pattern p s R R G G := by
  rw [move0 p s G R R G, move1 p s R G R G]
theorem sortGRRB (p : Vec K) (s : K) : pattern p s G R R B = pattern p s R R G B := by
  rw [move0 p s G R R B, move1 p s R G R B]
theorem sortGRGR (p : Vec K) (s : K) : pattern p s G R G R = pattern p s R R G G := by
  rw [move0 p s G R G R, move2 p s R G G R, move1 p s R G R G]
theorem sortGRGG (p : Vec K) (s : K) : pattern p s G R G G = pattern p s R G G G := by
  rw [move0 p s G R G G]
theorem sortGRGB (p : Vec K) (s : K) : pattern p s G R G B = pattern p s R G G B := by
  rw [move0 p s G R G B]
theorem sortGRBR (p : Vec K) (s : K) : pattern p s G R B R = pattern p s R R G B := by
  rw [move0 p s G R B R, move2 p s R G B R, move1 p s R G R B]
theorem sortGRBG (p : Vec K) (s : K) : pattern p s G R B G = pattern p s R G G B := by
  rw [move0 p s G R B G, move2 p s R G B G]
theorem sortGRBB (p : Vec K) (s : K) : pattern p s G R B B = pattern p s R G B B := by
  rw [move0 p s G R B B]
theorem sortGGRR (p : Vec K) (s : K) : pattern p s G G R R = pattern p s R R G G := by
  rw [move1 p s G G R R, move2 p s G R G R, move0 p s G R R G, move1 p s R G R G]
theorem sortGGRG (p : Vec K) (s : K) : pattern p s G G R G = pattern p s R G G G := by
  rw [move1 p s G G R G, move0 p s G R G G]
theorem sortGGRB (p : Vec K) (s : K) : pattern p s G G R B = pattern p s R G G B := by
  rw [move1 p s G G R B, move0 p s G R G B]
theorem sortGGGR (p : Vec K) (s : K) : pattern p s G G G R = pattern p s R G G G := by
  rw [move2 p s G G G R, move1 p s G G R G, move0 p s G R G G]
theorem sortGGBR (p : Vec K) (s : K) : pattern p s G G B R = pattern p s R G G B := by
  rw [move2 p s G G B R, move1 p s G G R B, move0 p s G R G B]
theorem sortGGBG (p : Vec K) (s : K) : pattern p s G G B G = pattern p s G G G B := by
  rw [move2 p s G G B G]
theorem sortGBRR (p : Vec K) (s : K) : pattern p s G B R R = pattern p s R R G B := by
  rw [move1 p s G B R R, move2 p s G R B R, move0 p s G R R B, move1 p s R G R B]
theorem sortGBRG (p : Vec K) (s : K) : pattern p s G B R G = pattern p s R G G B := by
  rw [move1 p s G B R G, move2 p s G R B G, move0 p s G R G B]
theorem sortGBRB (p : Vec K) (s : K) : pattern p s G B R B = pattern p s R G B B := by
  rw [move1 p s G B R B, move0 p s G R B B]
theorem sortGBGR (p : Vec K) (s : K) : pattern p s G B G R = pattern p s R G G B := by
  rw [move1 p s G B G R, move2 p s G G B R, move1 p s G G R B, move0 p s G R G B]
theorem sortGBGG (p : Vec K) (s : K) : pattern p s G B G G = pattern p s G G G B := by
  rw [move1 p s G B G G, move2 p s G G B G]
theorem sortGBGB (p : Vec K) (s : K) : pattern p s G B G B = pattern p s G G B B := by
  rw [move1 p s G B G B]
theorem sortGBBR (p : Vec K) (s : K) : pattern p s G B B R = pattern p s R G B B := by
  rw [move2 p s G B B R, move1 p s G B R B, move0 p s G R B B]
theorem sortGBBG (p : Vec K) (s : K) : pattern p s G B B G = pattern p s G G B B := by
  rw [move2 p s G B B G, move1 p s G B G B]
theorem sortBRRR (p : Vec K) (s : K) : pattern p s B R R R = pattern p s R R R B := by
  rw [move0 p s B R R R, move1 p s R B R R, move2 p s R R B R]
theorem sortBRRG (p : Vec K) (s : K) : pattern p s B R R G = pattern p s R R G B := by
  rw [move0 p s B R R G, move1 p s R B R G, move2 p s R R B G]
theorem sortBRRB (p : Vec K) (s : K) : pattern p s B R R B = pattern p s R R B B := by
  rw [move0 p s B R R B, move1 p s R B R B]
theorem sortBRGR (p : Vec K) (s : K) : pattern p s B R G R = pattern p s R R G B := by
  rw [move0 p s B R G R, move1 p s R B G R, move2 p s R G B R, move1 p s R G R B]
theorem sortBRGG (p : Vec K) (s : K) : pattern p s B R G G = pattern p s R G G B := by
  rw [move0 p s B R G G, move1 p s R B G G, move2 p s R G B G]
theorem sortBRGB (p : Vec K) (s : K) : pattern p s B R G B = pattern p s R G B B := by
  rw [move0 p s B R G B, move1 p s R B G B]
theorem sortBRBR (p : Vec K) (s : K) : pattern p s B R B R = pattern p s R R B B := by
  rw [move0 p s B R B R, move2 p s R B B R, move1 p s R B R B]
theorem sortBRBG (p : Vec K) (s : K) : pattern p s B R B G = pattern p s R G B B := by
  rw [move0 p s B R B G, move2 p s R B B G, move1 p s R B G B]
theorem sortBRBB (p : Vec K) (s : K) : pattern p s B R B B = pattern p s R B B B := by
  rw [move0 p s B R B B]
theorem sortBGRR (p : Vec K) (s : K) : pattern p s B G R R = pattern p s R R G B := by
  rw [move0 p s B G R R, move1 p s G B R R, move2 p s G R B R, move0 p s G R R B, move1 p s R G R B]
theorem sortBGRG (p : Vec K) (s : K) : pattern p s B G R G = pattern p s R G G B := by
  rw [move0 p s B G R G, move1 p s G B R G, move2 p s G R B G, move0 p s G R G B]
theorem sortBGRB (p : Vec K) (s : K) : pattern p s B G R B = pattern p s R G B B := by
  rw [move0 p s B G R B, move1 p s G B R B, move0 p s G R B B]
theorem sortBGGR (p : Vec K) (s : K) : pattern p s B G G R = pattern p s R G G B := by
  rw [move0 p s B G G R, move1 p s G B G R, move2 p s G G B R, move1 p s G G R B, move0 p s G R G B]
theorem sortBGGG (p : Vec K) (s : K) : pattern p s B G G G = pattern p s G G G B := by
  rw [move0 p s B G G G, move1 p s G B G G, move2 p s G G B G]
theorem sortBGGB (p : Vec K) (s : K) : pattern p s B G G B = pattern p s G G B B := by
  rw [move0 p s B G G B, move1 p s G B G B]
theorem sortBGBR (p : Vec K) (s : K) : pattern p s B G B R = pattern p s R G B B := by
  rw [move0 p s B G B R, move2 p s G B B R, move1 p s G B R B, move0 p s G R B B]
theorem sortBGBG (p : Vec K) (s : K) : pattern p s B G B G = pattern p s G G B B := by
  rw [move0 p s B G B G, move2 p s G B B G, move1 p s G B G B]
theorem sortBGBB (p : Vec K) (s : K) : pattern p s B G B B = pattern p s G B B B := by
  rw [move0 p s B G B B]
theorem sortBBRR (p : Vec K) (s : K) : pattern p s B B R R = pattern p s R R B B := by
  rw [move1 p s B B R R, move2 p s B R B R, move0 p s B R R B, move1 p s R B R B]
theorem sortBBRG (p : Vec K) (s : K) : pattern p s B B R G = pattern p s R G B B := by
  rw [move1 p s B B R G, move2 p s B R B G, move0 p s B R G B, move1 p s R B G B]
theorem sortBBRB (p : Vec K) (s : K) : pattern p s B B R B = pattern p s R B B B := by
  rw [move1 p s B B R B, move0 p s B R B B]
theorem sortBBGR (p : Vec K) (s : K) : pattern p s B B G R = pattern p s R G B B := by
  rw [move1 p s B B G R, move2 p s B G B R, move0 p s B G R B, move1 p s G B R B, move0 p s G R B B]
theorem sortBBGG (p : Vec K) (s : K) : pattern p s B B G G = pattern p s G G B B := by
  rw [move1 p s B B G G, move2 p s B G B G, move0 p s B G G B, move1 p s G B G B]
theorem sortBBGB (p : Vec K) (s : K) : pattern p s B B G B = pattern p s G B B B := by
  rw [move1 p s B B G B, move0 p s B G B B]
theorem sortBBBR (p : Vec K) (s : K) : pattern p s B B B R = pattern p s R B B B := by
  rw [move2 p s B B B R, move1 p s B B R B, move0 p s B R B B]
theorem sortBBBG (p : Vec K) (s : K) : pattern p s B B B G = pattern p s G B B B := by
  rw [move2 p s B B B G, move1 p s B B G B, move0 p s B G B B]

def grouped (p : Vec K) (s : K) :=
  1 * p R * p R * p R * p R * pattern p s R R R R +
  4 * p R * p R * p R * p G * pattern p s R R R G +
  4 * p R * p R * p R * p B * pattern p s R R R B +
  6 * p R * p R * p G * p G * pattern p s R R G G +
  12 * p R * p R * p G * p B * pattern p s R R G B +
  6 * p R * p R * p B * p B * pattern p s R R B B +
  4 * p R * p G * p G * p G * pattern p s R G G G +
  12 * p R * p G * p G * p B * pattern p s R G G B +
  12 * p R * p G * p B * p B * pattern p s R G B B +
  4 * p R * p B * p B * p B * pattern p s R B B B +
  1 * p G * p G * p G * p G * pattern p s G G G G +
  4 * p G * p G * p G * p B * pattern p s G G G B +
  6 * p G * p G * p B * p B * pattern p s G G B B +
  4 * p G * p B * p B * p B * pattern p s G B B B +
  1 * p B * p B * p B * p B * pattern p s B B B B

theorem group (p : Vec K) (s : K) : mix p s = grouped p s := by
  simp only [mix,dot,sortRRGR, sortRRBR, sortRRBG, sortRGRR, sortRGRG, sortRGRB, sortRGGR, sortRGBR, sortRGBG, sortRBRR, sortRBRG, sortRBRB, sortRBGR, sortRBGG, sortRBGB, sortRBBR, sortRBBG, sortGRRR, sortGRRG, sortGRRB, sortGRGR, sortGRGG, sortGRGB, sortGRBR, sortGRBG, sortGRBB, sortGGRR, sortGGRG, sortGGRB, sortGGGR, sortGGBR, sortGGBG, sortGBRR, sortGBRG, sortGBRB, sortGBGR, sortGBGG, sortGBGB, sortGBBR, sortGBBG, sortBRRR, sortBRRG, sortBRRB, sortBRGR, sortBRGG, sortBRGB, sortBRBR, sortBRBG, sortBRBB, sortBGRR, sortBGRG, sortBGRB, sortBGGR, sortBGGG, sortBGGB, sortBGBR, sortBGBG, sortBGBB, sortBBRR, sortBBRG, sortBBRB, sortBBGR, sortBBGG, sortBBGB, sortBBBR, sortBBBG]
  unfold grouped
  grind

set_option maxHeartbeats 25000000 in
theorem poly (r g b : K) :
    grouped (prob r g b) (r+g+b) = 24*(r+g+b)^4*(r*g*b)^2*Pure.product r g b := by
  simp only [grouped,pattern,form,x,y,link,center,prob,reduceCtorEq,if_true,if_false,Pure.product,Pure.Q]
  grind
#print axioms poly
