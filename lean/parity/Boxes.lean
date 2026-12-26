import Model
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

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Q := Quad Color
abbrev Board := Quad Q
abbrev V (K : Type) := Color → K
abbrev Avg (α K : Type) := (α → K) → K

def draw (r g b : K) : Avg Color K := fun f => r*f R + g*f G + b*f B
def four {α : Type} (e : Avg α K) : Avg (Quad α) K :=
  fun f => e fun i => e fun j => e fun k => e fun l => f ⟨i,j,k,l⟩
def block (r g b : K) := four (draw r g b)
def mean (r g b : K) := four (block r g b)

variable {α β : Type}
structure Linear (e : Avg α K) : Prop where
  sub : ∀ f g, e (fun i => f i - g i) = e f - e g
  mul : ∀ (c : K) f, e (fun i => c * f i) = c * e f

theorem drawLinear (r g b : K) : Linear (draw r g b) := by
  constructor <;> intros <;> unfold draw <;> grind

theorem Linear.fourL {e : Avg α K} (h : Linear e) : Linear (four e) := by
  constructor <;> intros <;> simp only [four,h.sub,h.mul]

theorem meanLinear (r g b : K) : Linear (mean r g b) :=
  (drawLinear r g b).fourL.fourL

theorem Linear.zero {e : Avg α K} (h : Linear e) : e (fun _ => 0) = 0 := by
  have t := h.sub (fun _ => (0:K)) (fun _ => 0)
  rw [show (0:K)-0=0 by grind] at t
  grind

theorem Linear.add {e : Avg α K} (h : Linear e) (f g : α → K) :
    e (fun i => f i + g i) = e f + e g := by
  have t := h.sub (fun i => f i + g i) g
  rw [show (fun i => f i + g i - g i) = f by funext; grind] at t
  grind

theorem Linear.neg {e : Avg α K} (h : Linear e) (f : α → K) :
    e (fun i => -f i) = -e f := by
  simpa only [show ∀ z : K, 0-z= -z by intro; grind,h.zero] using h.sub (fun _ => 0) f

theorem exchange (r g b : K) (f : Color → Color → K) :
    draw r g b (fun i => draw r g b (f i)) =
    draw r g b (fun j => draw r g b fun i => f i j) := by
  unfold draw; grind

def X {α : Type} (q : Quad α) : Quad α := ⟨q.b,q.a,q.d,q.c⟩
def Y {α : Type} (q : Quad α) : Quad α := ⟨q.c,q.d,q.a,q.b⟩
def Z {α : Type} (q : Quad α) : Quad α := ⟨q.d,q.c,q.b,q.a⟩

def Inv (e : Avg α K) (t : α → α) := ∀ f, e (fun i => f (t i)) = e f
theorem invX (r g b : K) : Inv (block r g b) X := by
  intro f
  unfold block four X
  rw [exchange r g b (fun i j => draw r g b fun k => draw r g b fun l => f ⟨j,i,l,k⟩)]
  apply congrArg (draw r g b); funext i
  apply congrArg (draw r g b); funext j
  exact exchange r g b (fun k l => f ⟨i,j,l,k⟩)
theorem invY (r g b : K) : Inv (block r g b) Y := by
  intro f
  let e := draw r g b
  change e (fun i => e fun j => e fun k => e fun l => f ⟨k,l,i,j⟩) =
    e (fun i => e fun j => e fun k => e fun l => f ⟨i,j,k,l⟩)
  have move (u : Color → Color → Color → K) :
      e (fun i => e fun j => e fun k => u i j k) =
      e (fun k => e fun i => e fun j => u i j k) := by
    refine Eq.trans (b := e (fun i => e fun k => e fun j => u i j k)) ?_ ?_
    · apply congrArg e; funext i; exact exchange r g b (u i)
    · exact exchange r g b (fun i k => e fun j => u i j k)
  rw [move (fun i j k => e fun l => f ⟨k,l,i,j⟩)]
  apply congrArg e; funext k
  exact move (fun i j l => f ⟨k,l,i,j⟩)

theorem invZ (r g b : K) : Inv (block r g b) Z := by
  intro f
  exact (invX r g b (fun q => f (Y q))).trans (invY r g b f)

def atA (t : Q → Q) (x : Board) : Board := { x with a := t x.a }
def atB (t : Q → Q) (x : Board) : Board := { x with b := t x.b }
def atC (t : Q → Q) (x : Board) : Board := { x with c := t x.c }
def atD (t : Q → Q) (x : Board) : Board := { x with d := t x.d }
theorem liftA {r g b : K} {t : Q → Q} (h : Inv (block r g b) t) :
    Inv (mean r g b) (atA t) := by
  intro f
  unfold mean four atA
  exact h (fun a0 => block r g b fun b0 => block r g b fun c0 => block r g b fun d0 => f ⟨a0,b0,c0,d0⟩)
theorem liftB {r g b : K} {t : Q → Q} (h : Inv (block r g b) t) :
    Inv (mean r g b) (atB t) := by
  intro f
  unfold mean four atB
  apply congrArg (block r g b); funext a0
  exact h (fun b0 => block r g b fun c0 => block r g b fun d0 => f ⟨a0,b0,c0,d0⟩)
theorem liftC {r g b : K} {t : Q → Q} (h : Inv (block r g b) t) :
    Inv (mean r g b) (atC t) := by
  intro f
  unfold mean four atC
  apply congrArg (block r g b); funext a0
  apply congrArg (block r g b); funext b0
  exact h (fun c0 => block r g b fun d0 => f ⟨a0,b0,c0,d0⟩)
theorem liftD {r g b : K} {t : Q → Q} (h : Inv (block r g b) t) :
    Inv (mean r g b) (atD t) := by
  intro f
  unfold mean four atD
  apply congrArg (block r g b); funext a0
  apply congrArg (block r g b); funext b0
  apply congrArg (block r g b); funext c0
  exact h (fun d0 => f ⟨a0,b0,c0,d0⟩)
end Ramsey17.Parity
