import Std
open Lean.Grind
namespace Ramsey17.Parity
attribute [local instance] Semiring.natCast
variable {K : Type} [CommRing K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- The leading coefficient is scaled by n!, so no division is needed.
def lead : Nat → (K → K) → K → Prop
  | 0, f, c => ∀ z, f z = c
  | n+1, f, c => ∀ a b, lead n (fun z => f (z+a) - f (z+b)) ((a-b)*c)

theorem lin {n : Nat} {f g : K → K} {a b : K} (u : lead n f a) (v : lead n g b)
    (r s : K) : lead n (fun x => r*f x + s*g x) (r*a+s*b) := by
  induction n generalizing f g a b with
  | zero => simp only [lead] at *; intro; rw [u,v]
  | succ n ih =>
    rw [lead] at u v ⊢
    intro x y
    rw [show (fun z => r*f (z+x)+s*g (z+x)-(r*f (z+y)+s*g (z+y))) =
      (fun z => r*(f (z+x)-f (z+y))+s*(g (z+x)-g (z+y))) by funext; grind,
      show (x-y)*(r*a+s*b) = r*((x-y)*a)+s*((x-y)*b) by grind]
    exact ih (u x y) (v x y)

theorem translate {n : Nat} {f : K → K} {a : K} (u : lead n f a) (d : K) :
    lead n (fun x => f (x+d)) a := by
  induction n generalizing f a with
  | zero => simp only [lead] at *; exact fun x => u _
  | succ n ih =>
    rw [lead] at u ⊢
    intro x y
    rw [show (fun z => f (z+x+d)-f (z+y+d)) =
      (fun z => f (z+d+x)-f (z+d+y)) by funext z; rw [show z+x+d=z+d+x by grind,
        show z+y+d=z+d+y by grind]]
    exact ih (u x y)

theorem mulX {n : Nat} {f : K → K} {a : K} (u : lead n f a) :
    lead (n+1) (fun x => x*f x) ((Nat.cast (n+1):K)*a) := by
  induction n generalizing f a with
  | zero =>
    simp only [lead] at *
    intro x y z
    rw [u,u,Semiring.natCast_one]
    grind
  | succ n ih =>
    rw [lead]
    intro x y
    have h := lin (translate u x) (translate u y) x (-y)
    rw [lead] at u
    have t := lin (ih (u x y)) h 1 1
    rw [show (fun z => (z+x)*f (z+x)-(z+y)*f (z+y)) =
        (fun z => 1*(z*(f (z+x)-f (z+y)))+1*(x*f (z+x)+ -y*f (z+y))) by funext; grind,
        show (x-y)*((Nat.cast (n+1+1):K)*a) =
          1*((Nat.cast (n+1):K)*((x-y)*a))+1*(x*a+ -y*a) by
            rw [Semiring.natCast_add (n+1) 1,Semiring.natCast_one]; grind]
    exact t

def fac : Nat → K
  | 0 => 1
  | n+1 => (Nat.cast (n+1):K) * fac n

theorem powers (n : Nat) : lead n (fun x : K => x^n) (fac n) := by
  induction n with
  | zero => intro z; exact Semiring.pow_zero z
  | succ n ih =>
    rw [show (fun x : K => x^(n+1)) = (fun x => x*x^n) by
      funext x; rw [Semiring.pow_succ]; grind]
    exact mulX ih

abbrev Pair (K : Type) := K × K
def diff : List (Pair K) → (K → K) → K → K
  | [], f, z => f z
  | p::ps, f, z => diff ps f (z+p.1) - diff ps f (z+p.2)
def gaps : List (Pair K) → K
  | [] => 1
  | p::ps => (p.1-p.2) * gaps ps

theorem diff_shift (ps : List (Pair K)) (f : K → K) (a b z : K) :
    diff ps f (z+a) - diff ps f (z+b) = diff ps (fun x => f (x+a)-f (x+b)) z := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    simp only [diff, ← ih]
    rw [show z+a+p.1=z+p.1+a by grind,show z+a+p.2=z+p.2+a by grind,
      show z+b+p.1=z+p.1+b by grind,show z+b+p.2=z+p.2+b by grind]
    grind

theorem diff_top (ps : List (Pair K)) {f : K → K} {c : K}
    (h : lead ps.length f c) (z : K) : diff ps f z = gaps ps * c := by
  induction ps generalizing f c with
  | nil => rw [diff,gaps,Semiring.one_mul]; exact h z
  | cons p ps ih =>
    rw [List.length_cons,lead] at h
    rw [diff,diff_shift,ih (h p.1 p.2),gaps]
    grind

theorem diff_low (ps : List (Pair K)) (k : Nat) (hk : k < ps.length) {f : K → K} {c : K}
    (h : lead k f c) (z : K) : diff ps f z = 0 := by
  induction ps generalizing k f c z with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [List.length_cons] at hk
    rw [diff]
    by_cases he : k = ps.length
    · subst k; rw [diff_top ps h,diff_top ps h]; grind
    · rw [ih k (by omega) h,ih k (by omega) h]; grind

theorem fac_six : (fac 6 : K) = 720 := by
  simp only [fac]
  grind

#print axioms diff_top
#print axioms diff_low
end Ramsey17.Parity
