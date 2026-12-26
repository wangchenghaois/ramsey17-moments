import Model
open Lean.Grind
namespace Ramsey17.Analytic
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]

abbrev Tensor (K : Type) := Color → Color → Color → Color → Color → Color → K
structure Rules (D : Tensor K) (h : K) : Prop where
  marginal : ∀ b c d e f, D R b c d e f + D G b c d e f + D B b c d e f = 0
  mono : ∀ x c e f, D x x c x e f = 0
  swap0 : ∀ a b c d e f, D a b c d e f = D a d e b c f
  swap1 : ∀ a b c d e f, D a b c d e f = D b a c d f e
  swap2 : ∀ a b c d e f, D a b c d e f = D a c b e d f
  special : D R G B B G R = -4*h

variable {D : Tensor K} {h : K}
namespace Rules
theorem blue0 (q : Rules D h) (b c d e f : Color) :
    D B b c d e f = -(D R b c d e f + D G b c d e f) := by
  have := q.marginal b c d e f
  grind

theorem blue1 (q : Rules D h) (a c d e f : Color) :
    D a B c d e f = -(D a R c d e f + D a G c d e f) := by
  rw [q.swap1 a B c d e f, q.swap1 a R c d e f, q.swap1 a G c d e f]
  have := q.marginal a c d f e
  grind

theorem blue2 (q : Rules D h) (a b d e f : Color) :
    D a b B d e f = -(D a b R d e f + D a b G d e f) := by
  rw [q.swap2 a b B d e f, q.swap1 a B b e d f, q.swap2 a b R d e f, q.swap1 a R b e d f, q.swap2 a b G d e f, q.swap1 a G b e d f]
  have := q.marginal a b e f d
  grind

theorem blue3 (q : Rules D h) (a b c e f : Color) :
    D a b c B e f = -(D a b c R e f + D a b c G e f) := by
  rw [q.swap0 a b c B e f, q.swap1 a B e b c f, q.swap0 a b c R e f, q.swap1 a R e b c f, q.swap0 a b c G e f, q.swap1 a G e b c f]
  have := q.marginal a e b f c
  grind

theorem blue4 (q : Rules D h) (a b c d f : Color) :
    D a b c d B f = -(D a b c d R f + D a b c d G f) := by
  rw [q.swap0 a b c d B f, q.swap2 a d B b c f, q.swap1 a B d c b f, q.swap0 a b c d R f, q.swap2 a d R b c f, q.swap1 a R d c b f, q.swap0 a b c d G f, q.swap2 a d G b c f, q.swap1 a G d c b f]
  have := q.marginal a d c f b
  grind

theorem blue5 (q : Rules D h) (a b c d e : Color) :
    D a b c d e B = -(D a b c d e R + D a b c d e G) := by
  rw [q.swap1 a b c d e B, q.swap0 b a c d B e, q.swap2 b d B a c e, q.swap1 b B d c a e, q.swap1 a b c d e R, q.swap0 b a c d R e, q.swap2 b d R a c e, q.swap1 b R d c a e, q.swap1 a b c d e G, q.swap0 b a c d G e, q.swap2 b d G a c e, q.swap1 b G d c a e]
  have := q.marginal b d c e a
  grind

theorem pGGGGGG (q : Rules D h) : D G G G G G G = 0 := by
  rw [q.mono]
theorem pGGGGGR (q : Rules D h) : D G G G G G R = 0 := by
  rw [q.mono]
theorem pGGGGRG (q : Rules D h) : D G G G G R G = 0 := by
  rw [q.mono]
theorem pGGGGRR (q : Rules D h) : D G G G G R R = 0 := by
  rw [q.mono]
theorem pGGGRGG (q : Rules D h) : D G G G R G G = 0 := by
  rw [q.swap2 G G G R G G, q.mono]
theorem pGGGRGR (q : Rules D h) : D G G G R G R = 0 := by
  rw [q.swap2 G G G R G R, q.mono]
theorem pGGGRRG (q : Rules D h) : D G G G R R G = 0 := by
  rw [q.swap1 G G G R R G, q.swap2 G G G R G R, q.mono]
theorem pGGGRRR (q : Rules D h) : D G G G R R R = 0 := by
  rw [q.swap0 G G G R R R, q.swap1 G R R G G R, q.swap2 R G R G R G, q.mono]
theorem pGGRGGG (q : Rules D h) : D G G R G G G = 0 := by
  rw [q.mono]
theorem pGGRGGR (q : Rules D h) : D G G R G G R = 0 := by
  rw [q.mono]
theorem pGGRGRG (q : Rules D h) : D G G R G R G = 0 := by
  rw [q.mono]
theorem pGGRGRR (q : Rules D h) : D G G R G R R = 0 := by
  rw [q.mono]
theorem pGGRRGG (q : Rules D h) : D G G R R G G = D R G G G G R := by
  rw [q.swap0 G G R R G G, q.swap1 G R G G R G]
theorem pGGRRGR (q : Rules D h) : D G G R R G R = D R G G R G R := by
  rw [q.swap0 G G R R G R, q.swap1 G R G G R R, q.swap2 R G G G R R]
theorem pGGRRRG (q : Rules D h) : D G G R R R G = D R G G R G R := by
  rw [q.swap2 G G R R R G, q.swap1 G R G R R G]
theorem pGGRRRR (q : Rules D h) : D G G R R R R = 0 := by
  rw [q.swap0 G G R R R R, q.swap1 G R R G R R, q.swap2 R G R G R R, q.mono]
theorem pGRGGGG (q : Rules D h) : D G R G G G G = 0 := by
  rw [q.swap2 G R G G G G, q.mono]
theorem pGRGGGR (q : Rules D h) : D G R G G G R = 0 := by
  rw [q.swap2 G R G G G R, q.mono]
theorem pGRGGRG (q : Rules D h) : D G R G G R G = D R G G G G R := by
  rw [q.swap1 G R G G R G]
theorem pGRGGRR (q : Rules D h) : D G R G G R R = D R G G R G R := by
  rw [q.swap1 G R G G R R, q.swap2 R G G G R R]
theorem pGRGRGG (q : Rules D h) : D G R G R G G = 0 := by
  rw [q.swap2 G R G R G G, q.mono]
theorem pGRGRGR (q : Rules D h) : D G R G R G R = 0 := by
  rw [q.swap2 G R G R G R, q.mono]
theorem pGRGRRG (q : Rules D h) : D G R G R R G = D R G G R G R := by
  rw [q.swap1 G R G R R G]
theorem pGRGRRR (q : Rules D h) : D G R G R R R = 0 := by
  rw [q.swap0 G R G R R R, q.swap1 G R R R G R, q.swap2 R G R R R G, q.mono]
theorem pGRRGGG (q : Rules D h) : D G R R G G G = 0 := by
  rw [q.swap0 G R R G G G, q.swap1 G G G R R G, q.swap2 G G G R G R, q.mono]
theorem pGRRGGR (q : Rules D h) : D G R R G G R = 0 := by
  rw [q.swap1 G R R G G R, q.swap2 R G R G R G, q.mono]
theorem pGRRGRG (q : Rules D h) : D G R R G R G = D R G G R G R := by
  rw [q.swap0 G R R G R G, q.swap2 G G R R R G, q.swap1 G R G R R G]
theorem pGRRGRR (q : Rules D h) : D G R R G R R = 0 := by
  rw [q.swap1 G R R G R R, q.swap2 R G R G R R, q.mono]
theorem pGRRRGG (q : Rules D h) : D G R R R G G = D R G G R G R := by
  rw [q.swap0 G R R R G G, q.swap1 G R G R R G]
theorem pGRRRGR (q : Rules D h) : D G R R R G R = 0 := by
  rw [q.swap1 G R R R G R, q.swap2 R G R R R G, q.mono]
theorem pGRRRRR (q : Rules D h) : D G R R R R R = 0 := by
  rw [q.swap1 G R R R R R, q.swap2 R G R R R R, q.mono]
theorem pRGGGGG (q : Rules D h) : D R G G G G G = 0 := by
  rw [q.swap1 R G G G G G, q.swap2 G R G G G G, q.mono]
theorem pRGGGRG (q : Rules D h) : D R G G G R G = 0 := by
  rw [q.swap1 R G G G R G, q.swap2 G R G G G R, q.mono]
theorem pRGGGRR (q : Rules D h) : D R G G G R R = D R G G R G R := by
  rw [q.swap2 R G G G R R]
theorem pRGGRGG (q : Rules D h) : D R G G R G G = 0 := by
  rw [q.swap1 R G G R G G, q.swap2 G R G R G G, q.mono]
theorem pRGGRRG (q : Rules D h) : D R G G R R G = 0 := by
  rw [q.swap1 R G G R R G, q.swap2 G R G R G R, q.mono]
theorem pRGGRRR (q : Rules D h) : D R G G R R R = 0 := by
  rw [q.swap0 R G G R R R, q.swap1 R R R G G R, q.swap2 R R R G R G, q.mono]
theorem pRGRGGG (q : Rules D h) : D R G R G G G = 0 := by
  rw [q.swap0 R G R G G G, q.swap1 R G G G R G, q.swap2 G R G G G R, q.mono]
theorem pRGRGGR (q : Rules D h) : D R G R G G R = D R G G R G R := by
  rw [q.swap0 R G R G G R, q.swap2 R G G G R R]
theorem pRGRGRG (q : Rules D h) : D R G R G R G = 0 := by
  rw [q.swap2 R G R G R G, q.mono]
theorem pRGRGRR (q : Rules D h) : D R G R G R R = 0 := by
  rw [q.swap2 R G R G R R, q.mono]
theorem pRGRRGG (q : Rules D h) : D R G R R G G = D R G G R G R := by
  rw [q.swap0 R G R R G G, q.swap1 R R G G R G, q.swap0 R R G G G R]
theorem pRGRRGR (q : Rules D h) : D R G R R G R = D G R R R R G := by
  rw [q.swap1 R G R R G R]
theorem pRGRRRG (q : Rules D h) : D R G R R R G = 0 := by
  rw [q.swap2 R G R R R G, q.mono]
theorem pRGRRRR (q : Rules D h) : D R G R R R R = 0 := by
  rw [q.swap2 R G R R R R, q.mono]
theorem pRRGGGG (q : Rules D h) : D R R G G G G = 0 := by
  rw [q.swap0 R R G G G G, q.swap1 R G G R G G, q.swap2 G R G R G G, q.mono]
theorem pRRGGGR (q : Rules D h) : D R R G G G R = D R G G R G R := by
  rw [q.swap0 R R G G G R]
theorem pRRGGRG (q : Rules D h) : D R R G G R G = D R G G R G R := by
  rw [q.swap1 R R G G R G, q.swap0 R R G G G R]
theorem pRRGGRR (q : Rules D h) : D R R G G R R = D G R R R R G := by
  rw [q.swap0 R R G G R R, q.swap1 R G R R G R]
theorem pRRGRGG (q : Rules D h) : D R R G R G G = 0 := by
  rw [q.mono]
theorem pRRGRGR (q : Rules D h) : D R R G R G R = 0 := by
  rw [q.mono]
theorem pRRGRRG (q : Rules D h) : D R R G R R G = 0 := by
  rw [q.mono]
theorem pRRGRRR (q : Rules D h) : D R R G R R R = 0 := by
  rw [q.mono]
theorem pRRRGGG (q : Rules D h) : D R R R G G G = 0 := by
  rw [q.swap0 R R R G G G, q.swap1 R G G R R G, q.swap2 G R G R G R, q.mono]
theorem pRRRGGR (q : Rules D h) : D R R R G G R = 0 := by
  rw [q.swap1 R R R G G R, q.swap2 R R R G R G, q.mono]
theorem pRRRGRG (q : Rules D h) : D R R R G R G = 0 := by
  rw [q.swap2 R R R G R G, q.mono]
theorem pRRRGRR (q : Rules D h) : D R R R G R R = 0 := by
  rw [q.swap2 R R R G R R, q.mono]
theorem pRRRRGG (q : Rules D h) : D R R R R G G = 0 := by
  rw [q.mono]
theorem pRRRRGR (q : Rules D h) : D R R R R G R = 0 := by
  rw [q.mono]
theorem pRRRRRG (q : Rules D h) : D R R R R R G = 0 := by
  rw [q.mono]
theorem pRRRRRR (q : Rules D h) : D R R R R R R = 0 := by
  rw [q.mono]

set_option linter.unusedSimpArgs false in
theorem determine (q : Rules D h) (cancel : ∀ x : K, 2*x=0 → x=0) :
    D R G G G G R = -4*h ∧ D R G G R G R = 2*h ∧ D G R R R R G = -4*h := by
  have u : D R R G B B B = 0 := by rw [q.swap0 R R G B B B, q.swap1 R B B R G B, q.swap2 B R B R B G, q.mono]
  have v : D G G R B B B = 0 := by rw [q.swap0 G G R B B B, q.swap1 G B B G R B, q.swap2 B G B G B R, q.mono]
  have w := q.special
  simp only [q.blue2,q.blue3,q.blue4,q.blue5,q.pGGGGGG, q.pGGGGGR, q.pGGGGRG, q.pGGGGRR, q.pGGGRGG, q.pGGGRGR, q.pGGGRRG, q.pGGGRRR, q.pGGRGGG, q.pGGRGGR, q.pGGRGRG, q.pGGRGRR, q.pGGRRGG, q.pGGRRGR, q.pGGRRRG, q.pGGRRRR, q.pGRGGGG, q.pGRGGGR, q.pGRGGRG, q.pGRGGRR, q.pGRGRGG, q.pGRGRGR, q.pGRGRRG, q.pGRGRRR, q.pGRRGGG, q.pGRRGGR, q.pGRRGRG, q.pGRRGRR, q.pGRRRGG, q.pGRRRGR, q.pGRRRRR, q.pRGGGGG, q.pRGGGRG, q.pRGGGRR, q.pRGGRGG, q.pRGGRRG, q.pRGGRRR, q.pRGRGGG, q.pRGRGGR, q.pRGRGRG, q.pRGRGRR, q.pRGRRGG, q.pRGRRGR, q.pRGRRRG, q.pRGRRRR, q.pRRGGGG, q.pRRGGGR, q.pRRGGRG, q.pRRGGRR, q.pRRGRGG, q.pRRGRGR, q.pRRGRRG, q.pRRGRRR, q.pRRRGGG, q.pRRRGGR, q.pRRRGRG, q.pRRRGRR, q.pRRRRGG, q.pRRRRGR, q.pRRRRRG, q.pRRRRRR] at u v w
  have t : D R G G R G R - 2*h = 0 := by apply cancel; grind
  have t' : D R G G R G R = 2*h := by
    exact Eq.trans (show D R G G R G R = D R G G R G R - 2*h + 2*h by grind) (by rw [t]; grind)
  rw [t'] at u v ⊢
  grind

end Rules
