import Std
namespace Ramsey17.Pure
open Lean.Grind
set_option maxHeartbeats 3000000
theorem pattern_counts (h m t c : Int) (u : 2*t+c=0) (v : 2*t+m=0)
    (w : -4*h=m+2*t+c) : t=2*h ∧ m= -4*h ∧ c= -4*h := by omega

theorem sign_counts (h C S P : Int) (u : C=324*h) (v : C+S=0) (w : S+2*P=0) :
    S= -324*h ∧ P=162*h := by omega

variable {R : Type} [CommRing R]
def V (r g b : R) := (r-g)^2*(g-b)^2*(b-r)^2
def Q (r g b : R) := (g+b-r)^2+2*g*b
def product (r g b : R) := Q r g b * Q g b r * Q b r g

theorem edge_weights (r g b h : R) :
    -12*h*(r-b)^2*(g-b)^4+24*h*(r-b)^3*(g-b)^3-12*h*(r-b)^4*(g-b)^2 =
    -12*h*V r g b := by unfold V; grind

theorem root_eval (w : R) (hw : w^2+w+1=0) : V 1 w (w^2) = -27 := by
  rw [show w^2= -w-1 by grind]
  unfold V
  grind

theorem contraction (h a b : R) :
    2*(324*h)*a^4+8*(-324*h)*a*b^3+12*(162*h)*b^4 =
    648*h*(a-b)^2*((a+b)^2+2*b^2) := by grind

theorem diagonal (z y : R) :
    let s := z+2*y
    let x := z-y
    let L := (s-x)*(s+2*x)
    let a := (s-x)*L
    let b := -x*L
    (a-b)^2*((a+b)^2+2*b^2) = 3^9*y^4*z^4*s^2*((s-2*z)^2+2*y^2) := by
  dsimp
  grind

theorem match_diag (z y : R) :
    product z y y = z^2*(z+2*y)^2*((z+2*y-2*z)^2+2*y^2) := by
  unfold product Q
  grind

theorem zero_sum (r g : R) :
    product r g (-r-g) = -8*V r g (-r-g) ∧
    V (r^2) (g^2) ((-r-g)^2) = (r*g*(-r-g))^2*V r g (-r-g) := by
  unfold product Q V
  grind

-- Monomial symmetric functions for the seven partitions of 6 into at most 3 parts.
def sextic (a b c d e f k x y z : Int) : Int :=
  a*(x^6+y^6+z^6)+b*(x^5*(y+z)+y^5*(x+z)+z^5*(x+y))+
  c*(x^4*(y^2+z^2)+y^4*(x^2+z^2)+z^4*(x^2+y^2))+
  d*x*y*z*(x^3+y^3+z^3)+e*((x*y)^3+(y*z)^3+(z*x)^3)+
  f*x*y*z*(x^2*(y+z)+y^2*(x+z)+z^2*(x+y))+k*(x*y*z)^2

theorem rigidity (a b c d e f k : Int)
    (diag : ∀ x y, sextic a b c d e f k x y y = 0) (r g t : Int) :
    sextic a b c d e f k r g t = c*V r g t := by
  have h0 := diag (1) 0
  have h1 := diag (0) 1
  have h2 := diag (1) 1
  have h3 := diag (-1) 1
  have h4 := diag (2) 1
  have h5 := diag (-2) 1
  have h6 := diag (3) 1
  have eq : a=0 ∧ b=0 ∧ d= -2*c ∧ e= -2*c ∧ f=2*c ∧ k= -6*c := by
    simp only [sextic, Int.reducePow, Int.reduceAdd, Int.reduceMul, Int.reduceNeg] at *
    omega
  obtain ⟨ha,hb,hd,he,hf,hk⟩ := eq
  rw [ha,hb,hd,he,hf,hk]
  unfold sextic V
  grind

theorem uniqueness (a b c d e f k : Int)
    (diag : ∀ x y, sextic a b c d e f k x y y = 0)
    (extra : sextic a b c d e f k 1 2 (-3) = 0) (r g t : Int) :
    sextic a b c d e f k r g t = 0 := by
  rw [rigidity a b c d e f k diag] at extra ⊢
  rw [show V (1:Int) 2 (-3) = 400 by decide] at extra
  rw [show c=0 by omega, Int.zero_mul]

#print axioms uniqueness
end Ramsey17.Pure
