import Weighted
open Lean.Grind
namespace Ramsey17.Analytic
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]
def total (f : Vec K) := f R + f G + f B
theorem left (u : K) (f : Vec K) : u*total f = total (fun i => u*f i) := by unfold total; grind
theorem right (f : Vec K) (u : K) : total f*u = total (fun i => f i*u) := by unfold total; grind
theorem flip (p : Vec K) (f : Color → Vec K) :
    total (fun a => dot p (f a)) = dot p (fun i => total (fun a => f a i)) := by
  unfold total dot
  grind
theorem scale (p f : Vec K) (u : K) : u*dot p f = dot p (fun i => u*f i) := by unfold dot; grind
theorem post (p f : Vec K) (u : K) : dot p f*u = dot p (fun i => f i*u) := by unfold dot; grind

def cubic (p : Vec K) (s : K) (a b c : Color) :=
  dot p fun i => center p s i a * center p s i b * center p s i c
def core (D : Tensor K) (p : Vec K) (s : K) :=
  total fun a => total fun b => total fun c => total fun d => total fun e => total fun f =>
    D a b c d e f * (cubic p s a b c * cubic p s a d e * cubic p s b d f * cubic p s c e f)

theorem vertex (D : Tensor K) (p : Vec K) (s : K) (a b c d e f : Color) :
    D a b c d e f * (cubic p s a b c * cubic p s a d e * cubic p s b d f * cubic p s c e f) =
    dot p (fun i => dot p fun j => dot p fun k => dot p fun l =>
      link p s i j a * (link p s i k b * (link p s i l c * (link p s j k d *
      (link p s j l e * (link p s k l f * D a b c d e f)))))) := by
  rw [show ∀ u v w z : K, u*v*w*z = z*w*v*u by intros; grind]
  simp only [cubic, post, scale]
  apply congrArg (dot p)
  funext i
  apply congrArg (dot p)
  funext j
  apply congrArg (dot p)
  funext k
  apply congrArg (dot p)
  funext l
  unfold link
  grind

theorem sum_dot (p f : Vec K) :
    total (fun i => p i * f i) = dot p f := by rfl

theorem eval_total (D : Tensor K) (a b c d e f : Vec K) :
    eval D a b c d e f =
    total (fun i => total fun j => total fun k => total fun l => total fun m => total fun n =>
      a i * (b j * (c k * (d l * (e m * (f n * D i j k l m n)))))) := by
  unfold eval
  simp only [← sum_dot, left]

theorem contraction {D : Tensor K} {h : K} (q : Rules D h)
    (cancel : ∀ u : K, 2*u=0 → u=0) (p : Vec K) (s : K) :
    core D p s = h * mix p s := by
  simp only [core, vertex, flip, mix, scale]
  apply congrArg (dot p)
  funext i
  apply congrArg (dot p)
  funext j
  apply congrArg (dot p)
  funext k
  apply congrArg (dot p)
  funext l
  unfold pattern
  rw [← expansion q cancel, eval_total]
theorem core_formula {D : Tensor K} {h : K} (q : Rules D h)
    (cancel : ∀ u : K, 2*u=0 → u=0) (r g b : K) :
    core D (prob r g b) (r+g+b) =
    h*(24*(r+g+b)^4*(r*g*b)^2*Pure.product r g b) := by
  rw [contraction q cancel, group, poly]
#print axioms core_formula
