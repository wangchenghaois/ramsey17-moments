import Model
open Lean.Grind
namespace Ramsey17.Block
variable {A K : Type} [CommRing K]
set_option maxHeartbeats 1800000

-- Each position goes either to the head block or to the remainder.
def cuts : List A → (List A → List A → K) → K
  | [], F => F [] []
  | x::xs, F => cuts xs (fun a b => F (x::a) b) + cuts xs (fun a b => F a (x::b))

theorem congrCuts (xs : List A) (F G : List A → List A → K)
    (h : ∀ a b, a.length+b.length=xs.length → F a b = G a b) :
    cuts xs F = cuts xs G := by
  induction xs generalizing F G with
  | nil => exact h [] [] rfl
  | cons x xs ih =>
    rw [cuts, cuts]
    congr 1 <;> apply ih <;> intro a b hab <;> apply h <;> simp only [List.length_cons] <;> omega

theorem scale (xs : List A) (F : List A → List A → K) (t : K) :
    cuts xs (fun a b => F a b*t) = cuts xs F*t := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [cuts,cuts,ih (fun a b => F (x::a) b),ih (fun a b => F a (x::b))]
    grind

theorem full (xs : List A) (F : List A → List A → K) :
    cuts xs F = F xs [] + cuts xs (fun a b => if b.isEmpty then 0 else F a b) := by
  induction xs generalizing F with
  | nil => simp [cuts,Semiring.add_zero]
  | cons x xs ih =>
    rw [cuts, cuts, ih (fun a b => F (x::a) b)]
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
    grind

def cumulant (m : List A → K) : List A → K
  | [] => 0
  | x::xs => m (x::xs) - cuts xs (fun a b =>
      if _ : a.length < xs.length then cumulant m (x::a) * m b else 0)
termination_by xs => xs.length
decreasing_by simp; omega

theorem moment_block (m : List A → K) (unit : m [] = 1) (x : A) (xs : List A) :
    m (x::xs) = cuts xs (fun a b => cumulant m (x::a) * m b) := by
  rw [full, unit, Semiring.mul_one]
  conv => rhs; lhs; rw [cumulant]
  have eq : cuts xs (fun a b => if _ : a.length < xs.length then cumulant m (x::a) * m b else 0) =
      cuts xs (fun a b => if b.isEmpty then 0 else cumulant m (x::a) * m b) := by
    apply congrCuts
    intro a b hab
    cases b with
    | nil => simp [show ¬ a.length < xs.length by simp at hab; omega]
    | cons y ys => simp [show a.length < xs.length by simp at hab; omega]
  rw [eq]
  grind

-- The site is the original vertex. Different blocks may use the same site.
def localCuts (P : A → Bool) : List A → (List A → List A → K) → K
  | [], F => F [] []
  | x::xs, F => (if P x then localCuts P xs (fun a b => F (x::a) b) else 0) +
    localCuts P xs (fun a b => F a (x::b))

theorem restrictCuts (P : A → Bool) (xs : List A) (F : List A → List A → K) :
    localCuts P xs (fun a b => F a (b.filter P)) = cuts (xs.filter P) F := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    cases h : P x <;> simp only [localCuts,List.filter_cons,h,Bool.false_eq_true,if_false,if_true,cuts]
    · rw [ih]; grind
    · rw [ih (fun a b => F (x::a) b), ih (fun a b => F a (x::b))]

theorem replaceRest (P : A → Bool) (xs : List A) (F G : List A → List A → K)
    (h : ∀ a b, b.length ≤ xs.length → b.filter (fun x => !(P x)) =
        xs.filter (fun x => !(P x)) → F a b = G a b) :
    localCuts P xs F = localCuts P xs G := by
  induction xs generalizing F G with
  | nil => exact h [] [] (by simp) rfl
  | cons x xs ih =>
    rw [localCuts,localCuts]
    congr 1
    · split
      · apply ih
        intro a b hb he
        apply h
        · simp; omega
        · simp_all
      · rfl
    · apply ih
      intro a b hb he
      apply h
      · simp; omega
      · simp only [List.filter_cons, he]

def same (site : A → Nat) (x y : A) := site x == site y
def partitions (site : A → Nat) (m : List A → K) : Nat → List A → K
  | 0, _ => 1
  | _+1, [] => 1
  | n+1, x::xs => localCuts (same site x) xs
      (fun a b => cumulant m (x::a) * partitions site m n b)

-- Independence expressed as a factorization of joint moments at any chosen site.
def Independent (site : A → Nat) (m J : List A → K) : Prop :=
  ∀ x xs, J xs = m (xs.filter (same site x)) * J (xs.filter (fun y => !(same site x y)))

theorem iid_partition (site : A → Nat) (m J : List A → K)
    (unit : m [] = 1) (base : J [] = 1) (indep : Independent site m J)
    (n : Nat) (xs : List A) (bound : xs.length ≤ n) :
    partitions site m n xs = J xs := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using bound
    rw [this, base, partitions]
  | succ n ih =>
    cases xs with
    | nil => rw [base, partitions]
    | cons x xs =>
      let P := same site x
      let rest := J (xs.filter (fun y => !(P y)))
      rw [partitions, indep x (x::xs)]
      have h : same site x x = true := by simp [same]
      simp only [List.filter_cons,h,if_true,Bool.not_true,Bool.false_eq_true,if_false]
      rw [moment_block m unit, ← scale, ← restrictCuts]
      apply replaceRest
      intro a b hb he
      rw [ih b (by simp at bound; omega), indep x b, he]
      grind
#print axioms iid_partition
