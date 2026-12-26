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

def du (q : Q) (i : Color) : K := (U q i).1 - (U q i).2
def dv (q : Q) (i : Color) : K := (Vg q i).1 - (Vg q i).2
def dw (q : Q) (i : Color) : K := (W q i).1 - (W q i).2
def atom (q : Q) (i j k : Color) : K := du q i * dv q j * dw q k

def twice (r g b : K) : Avg (Color × Color) K :=
  fun f => draw r g b fun i => draw r g b fun j => f (i,j)

theorem twiceL (r g b : K) : Linear (twice r g b) := by
  have l := drawLinear r g b
  constructor <;> intros <;> simp only [twice,l.sub,l.mul]

theorem separate {α : Type} (e : Avg α K) (h : Linear e) (u v w : α → K)
    (hu : e u = 0) (hv : e v = 0) :
    e (fun a => e fun b => (u a + u b)*(v a - v b)*(w a - w b)) =
      2*(e (fun _ => 1)*e (fun x => u x*v x*w x) - e (fun x => u x*v x)*e w) := by
  have pull (f g : α → K) :
      e (fun a => e fun b => f a*g b) = e f * e g := by
    simp only [h.mul]
    rw [show (fun a => f a*e g) = (fun a => e g*f a) by funext; grind, h.mul]
    grind
  have add (f g : α → α → K) :
      e (fun a => e fun b => f a b + g a b) =
      e (fun a => e (f a)) + e (fun a => e (g a)) := by simp only [h.add]
  have sub (f g : α → α → K) :
      e (fun a => e fun b => f a b - g a b) =
      e (fun a => e (f a)) - e (fun a => e (g a)) := by simp only [h.sub]
  have alg (a b : α) :
      (u a + u b)*(v a - v b)*(w a - w b) =
      (u a*v a*w a)*1 - (u a*v a)*w b - (u a*w a)*v b + u a*(v b*w b)
      + (v a*w a)*u b - v a*(u b*w b) - w a*(u b*v b) + 1*(u b*v b*w b) := by grind
  simp only [alg,add,sub,pull,hu,hv]
  grind

def raw3 (r g b : K) (f j k : V K) : K :=
  let e := draw r g b
  let s := r+g+b
  s^2*e (fun i => f i*j i*k i) -
    s*(e (fun i => f i*j i)*e k + e (fun i => f i*k i)*e j + e (fun i => j i*k i)*e f) +
    2*e f*e j*e k

def subV (f : V K) (a : Color × Color) := f a.1 - f a.2
def addV (f : V K) (a : Color × Color) := f a.1 + f a.2

theorem diff_zero (r g b : K) (f : V K) : twice r g b (subV f) = 0 := by
  simp only [twice,subV,draw]; grind

theorem walsh (r g b : K) (f j k : V K) :
    twice r g b (fun a => twice r g b fun b' =>
      (subV f a + subV f b')*(subV j a - subV j b')*(addV k a - addV k b')) =
      4*(r+g+b)*raw3 r g b f j k := by
  rw [separate _ (twiceL r g b) _ _ _ (diff_zero r g b f) (diff_zero r g b j)]
  simp only [raw3,twice,subV,addV,draw]
  grind

def tensor (r g b : K) (i j k : Color) : K := raw3 r g b (mark i) (mark j) (mark k)

theorem localThird (r g b : K) (i j k : Color) :
    block r g b (fun q => atom q i j k) = 4*(r+g+b)*tensor r g b i j k := by
  rw [tensor,← walsh]
  unfold block four twice
  apply congrArg (draw r g b); funext a
  apply congrArg (draw r g b); funext x
  apply congrArg (draw r g b); funext y
  apply congrArg (draw r g b); funext z
  simp only [atom,du,dv,dw,U,Vg,W,halves,plus,Y,subV,addV]
  grind
#print axioms localThird
end Ramsey17.Parity
