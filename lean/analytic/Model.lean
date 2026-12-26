import Std
namespace Ramsey17

inductive Color where
  | red | green | blue
  deriving BEq, DecidableEq, Repr
open Color
abbrev Graph := List (List Color)

-- Position j has group number j/4 and two binary coordinates (j/2 % 2, j%2).
-- The ordering here is by group, not by the legacy vertex labels.
def edge (twist : Bool) (i j : Nat) : Color :=
  let x := i / 4
  let y := j / 4
  let a := (i / 2 % 2 != j / 2 % 2)
  let b := (i % 2 != j % 2)
  match x ^^^ y with
  | 0 => if a then (if b then green else blue) else red
  | 1 => if b then green else red
  | 2 => if a != b then blue else red
  | _ => if a != (twist && (x == 0 || y == 0)) then green else blue

-- Both the row and the previous labels run from the most recent vertex to 0.
def graph (twist : Bool) : Graph :=
  (List.range 16).map fun i => (List.range i).reverse.map (edge twist i)

def noOld (twist : Bool) : Bool :=
  (List.range 16).all fun i => (List.range i).all fun j =>
    (List.range j).all fun l =>
      !(edge twist i j == edge twist i l && edge twist i l == edge twist j l)

def hits (c : Color) : List Color → List Color → Nat
  | x::xs, y::ys => (if c == x && c == y then 1 else 0) + hits c xs ys
  | _, _ => 0

def slot (i j t : Nat) := (i*17+j)*121+t
abbrev Hist := Array Nat
def blank : Hist := Array.replicate (17*17*121) 0

def collect : Graph → List Color → Nat → Nat → Nat → Hist → Hist
  | [], _, i, j, t, a =>
    let k := slot i j t
    a.setIfInBounds k (a.getD k 0 + 1)
  | row::rest, past, i, j, t, a =>
    let a := collect rest (red::past) (i+1) j (t+hits red row past) a
    let a := collect rest (green::past) i (j+1) (t+hits green row past) a
    collect rest (blue::past) i j (t+hits blue row past) a

def hist (twist : Bool) := collect (graph twist) [] 0 0 0 blank
def sumN {R : Type} [OfNat R 0] [Add R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sumN f n + f n

def raw (a : Hist) (k i j : Nat) : Nat :=
  sumN (fun t => a.getD (slot i j t) 0 * t^k) 121

def diffs (a b : Hist) (k i j : Nat) : Int :=
  Int.ofNat (raw b k i j) - Int.ofNat (raw a k i j)

def table (k : Nat) (a b : Hist) : List (List Int) :=
  (List.range 17).map fun i => (List.range 17).map fun j => diffs a b k i j

def tables : List (List (List Int)) :=
  let a := hist false
  let b := hist true
  (List.range 7).map fun k => table k a b
end Ramsey17
