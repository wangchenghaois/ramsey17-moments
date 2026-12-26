import Model
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Ramsey17
open Color
set_option maxHeartbeats 1500000
variable {R : Type} [CommRing R]

-- The specification does not use a histogram. Each edge is tested when
-- the label at its later endpoint is chosen, exactly once.
def momentFrom (r g b : R) (k : Nat) : Graph → List Color → Nat → R
  | [], _, t => (Nat.cast t : R)^k
  | row::rest, past, t =>
    r * momentFrom r g b k rest (red::past) (t+hits red row past) +
    g * momentFrom r g b k rest (green::past) (t+hits green row past) +
    b * momentFrom r g b k rest (blue::past) (t+hits blue row past)

def moment (twist : Bool) (k : Nat) (r g b : R) :=
  momentFrom r g b k (graph twist) [] 0

def capacity : Graph → Nat
  | [] => 0
  | row::rest => row.length + capacity rest

theorem hits_le (c : Color) (row past : List Color) : hits c row past ≤ row.length := by
  induction row generalizing past with
  | nil => simp [hits]
  | cons x xs ih =>
    cases past with
    | nil => simp [hits]
    | cons y ys =>
      have := ih ys
      simp only [hits, List.length_cons]
      split <;> omega

theorem collect_size (G : Graph) (past : List Color) (i j t : Nat) (a : Hist) :
    (collect G past i j t a).size = a.size := by
  induction G generalizing past i j t a <;> simp_all [collect]

theorem sum_congr {n : Nat} (f g : Nat → R) (h : ∀ i, i < n → f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) : sumN (fun _ => (0:R)) n = 0 := by
  induction n <;> simp_all [sumN, Semiring.add_zero]

theorem sum_plus (f g : Nat → R) (n : Nat) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => simp [sumN, Semiring.add_zero]
  | succ n ih => rw [sumN, sumN, sumN, ih]; grind

theorem sum_minus (f g : Nat → R) (n : Nat) :
    sumN (fun i => f i - g i) n = sumN f n - sumN g n := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ n ih => rw [sumN, sumN, sumN, ih]; grind

theorem bump (f g : Nat → R) (d : R) (j n : Nat)
    (h : ∀ i, i < n → g i = f i + if j = i then d else 0) :
    sumN g n = sumN f n + if j < n then d else 0 := by
  induction n with
  | zero => simp [sumN, Semiring.add_zero]
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]
    grind

def mon (r g b : R) (i j : Nat) := r^i * g^j * b^(16-i-j)
def weigh (r g b : R) (k : Nat) (a : Hist) : R :=
  sumN (fun i => sumN (fun j => (Nat.cast (raw a k i j) : R) * mon r g b i j) 17) 17

theorem bumpNat (f g : Nat → Nat) (d j n : Nat)
    (h : ∀ i, i < n → g i = f i + if j = i then d else 0) :
    sumN g n = sumN f n + if j < n then d else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]
    split <;> split <;> split <;> omega

theorem raw_leaf (k i j t u v : Nat) (past : List Color) (a : Hist)
    (ha : a.size = 17*17*121) (hij : i+j ≤ 16) (ht : t ≤ 120)
    (hu : u < 17) (hv : v < 17) :
    raw (collect [] past i j t a) k u v =
    raw a k u v + if i=u ∧ j=v then t^k else 0 := by
  unfold raw
  have hb : slot i j t < a.size := by unfold slot; omega
  refine (bumpNat (fun z => a.getD (slot u v z) 0 * z^k) _ (if i=u ∧ j=v then t^k else 0) t 121 ?_).trans ?_
  · intro z hz
    simp only [collect, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hb, if_true]
    by_cases e : slot i j t = slot u v z
    · have h : i=u ∧ j=v ∧ t=z := by unfold slot at e; omega
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [Nat.add_mul]
    · simp only [e, if_false]
      unfold slot at e
      grind
  · rw [if_pos (by omega : t < 121)]

theorem weigh_leaf (r g b : R) (k i j t : Nat) (past : List Color) (a : Hist)
    (ha : a.size = 17*17*121) (hij : i+j ≤ 16) (ht : t ≤ 120) :
    weigh r g b k (collect [] past i j t a) =
    weigh r g b k a + (Nat.cast t : R)^k * mon r g b i j := by
  unfold weigh
  refine (bump (fun u => sumN (fun v => (Nat.cast (raw a k u v) : R) * mon r g b u v) 17) _ ((Nat.cast t : R)^k * mon r g b i j) i 17 ?_).trans ?_
  · intro u hu
    refine (bump (fun v => (Nat.cast (raw a k u v) : R) * mon r g b u v) _ (if i=u then (Nat.cast t : R)^k * mon r g b i j else 0) j 17 ?_).trans ?_
    · intro v hv
      rw [raw_leaf k i j t u v past a ha hij ht hu hv, Semiring.natCast_add]
      by_cases ei : i=u <;> by_cases ej : j=v <;>
        simp [ei,ej,Semiring.natCast_pow,Semiring.natCast_zero,Semiring.add_zero] <;> grind
    · rw [if_pos (by omega : j < 17)]
  · rw [if_pos (by omega : i < 17)]

theorem weigh_collect (r g b : R) (k : Nat) (G : Graph) (past : List Color)
    (i j t : Nat) (a : Hist) (ha : a.size = 17*17*121)

    (hcount : i+j ≤ past.length) (hlen : past.length+G.length=16)
    (ht : t + capacity G ≤ 120) :
    weigh r g b k (collect G past i j t a) =
    weigh r g b k a + momentFrom r g b k G past t * (r^i * g^j * b^(past.length-i-j)) := by
  induction G generalizing past i j t a with
  | nil =>
    simp only [capacity,List.length_nil] at *
    rw [show past.length = 16 by omega]
    exact weigh_leaf r g b k i j t past a ha (by omega) (by omega)
  | cons row rest ih =>
    simp only [List.length_cons, capacity] at hlen ht
    have hr := hits_le red row past
    have hg := hits_le green row past
    have hb := hits_le blue row past
    rw [collect, momentFrom]
    rw [ih (blue::past) i j _ _ (by simp [collect_size,ha])
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)]
    rw [ih (green::past) i (j+1) _ _ (by simp [collect_size,ha])
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)]
    rw [ih (red::past) (i+1) j _ _ ha
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) (by omega)]
    simp only [List.length_cons]
    rw [show past.length+1-(i+1)-j=past.length-i-j by omega,
      show past.length+1-i-(j+1)=past.length-i-j by omega,
      show past.length+1-i-j=past.length-i-j+1 by omega,
      Semiring.pow_succ r i, Semiring.pow_succ g j, Semiring.pow_succ b (past.length-i-j)]
    grind
theorem weigh_hist (tw : Bool) (k : Nat) (r g b : R) :
    weigh r g b k (hist tw) = moment tw k r g b := by
  have h := weigh_collect r g b k (graph tw) [] 0 0 0 blank
    (by simp [blank]) (by decide) (by simp [graph]) (by cases tw <;> decide)
  have e (u v : Nat) : raw blank k u v = 0 := by
    have aux (t : Nat) : blank.getD t 0 = 0 := by
      by_cases ht : t < blank.size
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht]
        simp [blank]
      · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : blank.size ≤ t)]
    have z (m : Nat) : sumN (fun _ => 0) m = (0:Nat) := by
      induction m <;> simp_all only [sumN,Nat.add_zero]
    simp [raw,aux,z]
  have w : weigh r g b k blank = 0 := by
    simp only [weigh,e,Semiring.natCast_zero,Semiring.zero_mul,sum_zero]
  rw [w] at h
  unfold hist moment
  rw [h]
  simp only [List.length_nil,Nat.zero_sub,Semiring.pow_zero,Semiring.mul_one]
  grind

def evalTable (r g b : R) (xs : List (List Int)) : R :=
  sumN (fun i => sumN (fun j =>
    (Int.cast (((xs[i]?.getD [])[j]?).getD 0) : R) * mon r g b i j) 17) 17

theorem eval_delta (k : Nat) (r g b : R) (x y : Hist) :
    weigh r g b k y - weigh r g b k x = evalTable r g b (table k x y) := by
  unfold weigh evalTable
  rw [← sum_minus]
  apply sum_congr
  intro i hi
  rw [← sum_minus]
  apply sum_congr
  intro j hj
  simp only [table,List.getElem?_map,List.getElem?_range hi,List.getElem?_range hj,
    Option.map_some,Option.getD_some,diffs,Int.ofNat_eq_natCast,
    Ring.intCast_sub,Ring.intCast_natCast]
  grind

theorem bridge (k : Nat) (r g b : R) :
    moment true k r g b - moment false k r g b =
    evalTable r g b (table k (hist false) (hist true)) :=
  by
    rw [← weigh_hist true k, ← weigh_hist false k]
    exact eval_delta k r g b (hist false) (hist true)
#print axioms bridge
end Ramsey17
