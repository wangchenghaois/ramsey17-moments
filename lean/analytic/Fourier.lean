import Expansion
open Lean.Grind
namespace Ramsey17.Analytic
open Color
local notation "R" => Color.red
local notation "G" => Color.green
local notation "B" => Color.blue
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]

def pos (w : K) : Vec K | R => 1 | G => w | B => -1-w
def neg (w : K) : Vec K | R => 1 | G => -1-w | B => w
variable {w : K}
theorem mixed (hw : w^2+w+1=0) (a : Color) : pos w a * neg w a = 1 := by
  cases a <;> simp only [pos,neg] <;> grind

def phase (w : K) (i : Bool) := if i then pos w else neg w
def weight (a b : K) (i j k : Bool) := if i == j && j == k then a else b
def signs (f : Bool → K) := f true + f false

def fourier (D : Tensor K) (w a b : K) :=
  signs fun a0 => signs fun b0 => signs fun c0 => signs fun d0 => signs fun e0 => signs fun f0 =>
    eval D (phase w a0) (phase w b0) (phase w c0) (phase w d0) (phase w e0) (phase w f0) *
    weight a b a0 b0 c0 * weight a b a0 d0 e0 * weight a b b0 d0 f0 * weight a b c0 e0 f0
theorem freqGGGGGG (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (neg w) (neg w) (neg w) = 324 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGGGGR (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (neg w) (neg w) (pos w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGGGRG (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (neg w) (pos w) (neg w) = 0 := by
  rw [sym1 (neg w) (neg w) (neg w) (neg w) (pos w) (neg w), freqGGGGGR hw]
theorem freqGGGGRR (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (neg w) (pos w) (pos w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGGRGG (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (pos w) (neg w) (neg w) = 0 := by
  rw [sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (neg w) (neg w) (pos w) (neg w), freqGGGGGR hw]
theorem freqGGGRGR (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (pos w) (neg w) (pos w) = 0 := by
  rw [sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGGGRRG (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (pos w) (pos w) (neg w) = 0 := by
  rw [sym1 (neg w) (neg w) (neg w) (pos w) (pos w) (neg w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGGGRRR (hw : w^2+w+1=0) : form (neg w) (neg w) (neg w) (pos w) (pos w) (pos w) = -324 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGRGGG (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (neg w), sym1 (neg w) (neg w) (neg w) (neg w) (pos w) (neg w), freqGGGGGR hw]
theorem freqGGRGGR (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (neg w) (neg w) (pos w) = 0 := by
  rw [sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGGRGRG (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (neg w) (pos w) (neg w) = 0 := by
  rw [sym1 (neg w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGGRGRR (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (neg w) (pos w) (pos w) = -324 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGRRGG (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (pos w) (neg w) (neg w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGRRGR (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (pos w) (neg w) (pos w) = 162 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGGRRRG (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (pos w) (pos w) (neg w) = 162 := by
  rw [sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqGGRRRR (hw : w^2+w+1=0) : form (neg w) (neg w) (pos w) (pos w) (pos w) (pos w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGRGGGG (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym0 (neg w) (pos w) (neg w) (neg w) (neg w) (neg w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (neg w) (neg w) (pos w) (neg w), freqGGGGGR hw]
theorem freqGRGGGR (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (neg w) (neg w) (pos w) = 0 := by
  rw [sym0 (neg w) (pos w) (neg w) (neg w) (neg w) (pos w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGRGGRG (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (neg w) (pos w) (neg w) = 0 := by
  rw [sym0 (neg w) (pos w) (neg w) (neg w) (pos w) (neg w), freqGGRRGG hw]
theorem freqGRGGRR (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (neg w) (pos w) (pos w) = 162 := by
  rw [sym0 (neg w) (pos w) (neg w) (neg w) (pos w) (pos w), freqGGRRGR hw]
theorem freqGRGRGG (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (pos w) (neg w) (neg w) = 0 := by
  rw [sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGRGRGR (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (pos w) (neg w) (pos w) = -324 := by
  rw [sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (pos w), freqGGRGRR hw]
theorem freqGRGRRG (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (pos w) (pos w) (neg w) = 162 := by
  rw [sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqGRGRRR (hw : w^2+w+1=0) : form (neg w) (pos w) (neg w) (pos w) (pos w) (pos w) = 0 := by
  rw [sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqGRRGGG (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym0 (neg w) (pos w) (pos w) (neg w) (neg w) (neg w), sym1 (neg w) (neg w) (neg w) (pos w) (pos w) (neg w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqGRRGGR (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (neg w) (neg w) (pos w) = -324 := by
  rw [sym0 (neg w) (pos w) (pos w) (neg w) (neg w) (pos w), freqGGGRRR hw]
theorem freqGRRGRG (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (neg w) (pos w) (neg w) = 162 := by
  rw [sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqGRRGRR (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (neg w) (pos w) (pos w) = 0 := by
  rw [sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (pos w), freqGGRRRR hw]
theorem freqGRRRGG (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (pos w) (neg w) (neg w) = 162 := by
  rw [sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqGRRRGR (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (pos w) (neg w) (pos w) = 0 := by
  rw [sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqGRRRRG (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (pos w) (pos w) (neg w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqGRRRRR (hw : w^2+w+1=0) : form (neg w) (pos w) (pos w) (pos w) (pos w) (pos w) = 0 := by
  simp only [form,x,y,pos,neg]
  grind
theorem freqRGGGGG (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym1 (pos w) (neg w) (neg w) (neg w) (neg w) (neg w), sym0 (neg w) (pos w) (neg w) (neg w) (neg w) (neg w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (neg w) (neg w) (pos w) (neg w), freqGGGGGR hw]
theorem freqRGGGGR (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (neg w) (neg w) (pos w) = 0 := by
  rw [sym1 (pos w) (neg w) (neg w) (neg w) (neg w) (pos w), sym0 (neg w) (pos w) (neg w) (neg w) (pos w) (neg w), freqGGRRGG hw]
theorem freqRGGGRG (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (neg w) (pos w) (neg w) = 0 := by
  rw [sym1 (pos w) (neg w) (neg w) (neg w) (pos w) (neg w), sym0 (neg w) (pos w) (neg w) (neg w) (neg w) (pos w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqRGGGRR (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (neg w) (pos w) (pos w) = 162 := by
  rw [sym1 (pos w) (neg w) (neg w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (neg w) (neg w) (pos w) (pos w), freqGGRRGR hw]
theorem freqRGGRGG (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (pos w) (neg w) (neg w) = 0 := by
  rw [sym1 (pos w) (neg w) (neg w) (pos w) (neg w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (pos w), freqGGGGRR hw]
theorem freqRGGRGR (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (pos w) (neg w) (pos w) = 162 := by
  rw [sym1 (pos w) (neg w) (neg w) (pos w) (neg w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqRGGRRG (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (pos w) (pos w) (neg w) = -324 := by
  rw [sym1 (pos w) (neg w) (neg w) (pos w) (pos w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (pos w), freqGGRGRR hw]
theorem freqRGGRRR (hw : w^2+w+1=0) : form (pos w) (neg w) (neg w) (pos w) (pos w) (pos w) = 0 := by
  rw [sym1 (pos w) (neg w) (neg w) (pos w) (pos w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRGRGGG (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym0 (pos w) (neg w) (pos w) (neg w) (neg w) (neg w), sym1 (pos w) (neg w) (neg w) (neg w) (pos w) (neg w), sym0 (neg w) (pos w) (neg w) (neg w) (neg w) (pos w), sym2 (neg w) (neg w) (neg w) (pos w) (neg w) (pos w), freqGGGGRR hw]
theorem freqRGRGGR (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (neg w) (neg w) (pos w) = 162 := by
  rw [sym0 (pos w) (neg w) (pos w) (neg w) (neg w) (pos w), sym1 (pos w) (neg w) (neg w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (neg w) (neg w) (pos w) (pos w), freqGGRRGR hw]
theorem freqRGRGRG (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (neg w) (pos w) (neg w) = -324 := by
  rw [sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (pos w) (pos w) (neg w) (neg w) (pos w), freqGGGRRR hw]
theorem freqRGRGRR (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (neg w) (pos w) (pos w) = 0 := by
  rw [sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRGRRGG (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (pos w) (neg w) (neg w) = 162 := by
  rw [sym1 (pos w) (neg w) (pos w) (pos w) (neg w) (neg w), sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqRGRRGR (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (pos w) (neg w) (pos w) = 0 := by
  rw [sym1 (pos w) (neg w) (pos w) (pos w) (neg w) (pos w), freqGRRRRG hw]
theorem freqRGRRRG (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (pos w) (pos w) (neg w) = 0 := by
  rw [sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (neg w), sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRGRRRR (hw : w^2+w+1=0) : form (pos w) (neg w) (pos w) (pos w) (pos w) (pos w) = 0 := by
  rw [sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (pos w), freqGRRRRR hw]
theorem freqRRGGGG (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (neg w) (neg w) (neg w) = 0 := by
  rw [sym0 (pos w) (pos w) (neg w) (neg w) (neg w) (neg w), sym1 (pos w) (neg w) (neg w) (pos w) (neg w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (neg w), sym1 (neg w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (neg w) (pos w) (neg w) (neg w) (pos w), freqGGGGRR hw]
theorem freqRRGGGR (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (neg w) (neg w) (pos w) = 162 := by
  rw [sym0 (pos w) (pos w) (neg w) (neg w) (neg w) (pos w), sym1 (pos w) (neg w) (neg w) (pos w) (neg w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqRRGGRG (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (neg w) (pos w) (neg w) = 162 := by
  rw [sym0 (pos w) (pos w) (neg w) (neg w) (pos w) (neg w), sym1 (pos w) (neg w) (pos w) (pos w) (neg w) (neg w), sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (neg w), sym1 (neg w) (neg w) (pos w) (pos w) (pos w) (neg w), freqGGRRGR hw]
theorem freqRRGGRR (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (neg w) (pos w) (pos w) = 0 := by
  rw [sym0 (pos w) (pos w) (neg w) (neg w) (pos w) (pos w), sym1 (pos w) (neg w) (pos w) (pos w) (neg w) (pos w), freqGRRRRG hw]
theorem freqRRGRGG (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (pos w) (neg w) (neg w) = -324 := by
  rw [sym2 (pos w) (pos w) (neg w) (pos w) (neg w) (neg w), sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (neg w), sym0 (neg w) (pos w) (pos w) (neg w) (neg w) (pos w), freqGGGRRR hw]
theorem freqRRGRGR (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (pos w) (neg w) (pos w) = 0 := by
  rw [sym2 (pos w) (pos w) (neg w) (pos w) (neg w) (pos w), sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRRGRRG (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (pos w) (pos w) (neg w) = 0 := by
  rw [sym1 (pos w) (pos w) (neg w) (pos w) (pos w) (neg w), sym2 (pos w) (pos w) (neg w) (pos w) (neg w) (pos w), sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRRGRRR (hw : w^2+w+1=0) : form (pos w) (pos w) (neg w) (pos w) (pos w) (pos w) = 0 := by
  rw [sym2 (pos w) (pos w) (neg w) (pos w) (pos w) (pos w), sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (pos w), freqGRRRRR hw]
theorem freqRRRGGG (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (neg w) (neg w) (neg w) = -324 := by
  rw [sym0 (pos w) (pos w) (pos w) (neg w) (neg w) (neg w), sym1 (pos w) (neg w) (neg w) (pos w) (pos w) (neg w), sym2 (neg w) (pos w) (neg w) (pos w) (neg w) (pos w), freqGGRGRR hw]
theorem freqRRRGGR (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (neg w) (neg w) (pos w) = 0 := by
  rw [sym0 (pos w) (pos w) (pos w) (neg w) (neg w) (pos w), sym1 (pos w) (neg w) (neg w) (pos w) (pos w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRRRGRG (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (neg w) (pos w) (neg w) = 0 := by
  rw [sym0 (pos w) (pos w) (pos w) (neg w) (pos w) (neg w), sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (neg w), sym0 (neg w) (pos w) (pos w) (pos w) (neg w) (pos w), sym2 (neg w) (pos w) (neg w) (pos w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRRRGRR (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (neg w) (pos w) (pos w) = 0 := by
  rw [sym0 (pos w) (pos w) (pos w) (neg w) (pos w) (pos w), sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (pos w), freqGRRRRR hw]
theorem freqRRRRGG (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (pos w) (neg w) (neg w) = 0 := by
  rw [sym0 (pos w) (pos w) (pos w) (pos w) (neg w) (neg w), sym1 (pos w) (pos w) (neg w) (pos w) (pos w) (neg w), sym2 (pos w) (pos w) (neg w) (pos w) (neg w) (pos w), sym1 (pos w) (neg w) (pos w) (neg w) (pos w) (pos w), sym0 (neg w) (pos w) (pos w) (neg w) (pos w) (pos w), freqGGRRRR hw]
theorem freqRRRRGR (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (pos w) (neg w) (pos w) = 0 := by
  rw [sym0 (pos w) (pos w) (pos w) (pos w) (neg w) (pos w), sym2 (pos w) (pos w) (neg w) (pos w) (pos w) (pos w), sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (pos w), freqGRRRRR hw]
theorem freqRRRRRG (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (pos w) (pos w) (neg w) = 0 := by
  rw [sym1 (pos w) (pos w) (pos w) (pos w) (pos w) (neg w), sym0 (pos w) (pos w) (pos w) (pos w) (neg w) (pos w), sym2 (pos w) (pos w) (neg w) (pos w) (pos w) (pos w), sym1 (pos w) (neg w) (pos w) (pos w) (pos w) (pos w), freqGRRRRR hw]
theorem freqRRRRRR (hw : w^2+w+1=0) : form (pos w) (pos w) (pos w) (pos w) (pos w) (pos w) = 324 := by
  simp only [form,x,y,pos,neg]
  grind

theorem fourier_sum {D : Tensor K} {h : K} (q : Rules D h)
    (cancel : ∀ u : K, 2*u=0 → u=0) (hw : w^2+w+1=0) (a b : K) :
    fourier D w a b = 648*h*(a-b)^2*((a+b)^2+2*b^2) := by
  simp only [fourier, signs, expansion q cancel, phase, weight, Bool.and_true, Bool.and_false, beq_self_eq_true,
    show (true == false) = false from rfl, show (false == true) = false from rfl, if_true, Bool.false_eq_true, if_false,
    freqGGGGGG hw, freqGGGGGR hw, freqGGGGRG hw, freqGGGGRR hw, freqGGGRGG hw, freqGGGRGR hw, freqGGGRRG hw, freqGGGRRR hw, freqGGRGGG hw, freqGGRGGR hw, freqGGRGRG hw, freqGGRGRR hw, freqGGRRGG hw, freqGGRRGR hw, freqGGRRRG hw, freqGGRRRR hw, freqGRGGGG hw, freqGRGGGR hw, freqGRGGRG hw, freqGRGGRR hw, freqGRGRGG hw, freqGRGRGR hw, freqGRGRRG hw, freqGRGRRR hw, freqGRRGGG hw, freqGRRGGR hw, freqGRRGRG hw, freqGRRGRR hw, freqGRRRGG hw, freqGRRRGR hw, freqGRRRRG hw, freqGRRRRR hw, freqRGGGGG hw, freqRGGGGR hw, freqRGGGRG hw, freqRGGGRR hw, freqRGGRGG hw, freqRGGRGR hw, freqRGGRRG hw, freqRGGRRR hw, freqRGRGGG hw, freqRGRGGR hw, freqRGRGRG hw, freqRGRGRR hw, freqRGRRGG hw, freqRGRRGR hw, freqRGRRRG hw, freqRGRRRR hw, freqRRGGGG hw, freqRRGGGR hw, freqRRGGRG hw, freqRRGGRR hw, freqRRGRGG hw, freqRRGRGR hw, freqRRGRRG hw, freqRRGRRR hw, freqRRRGGG hw, freqRRRGGR hw, freqRRRGRG hw, freqRRRGRR hw, freqRRRRGG hw, freqRRRRGR hw, freqRRRRRG hw, freqRRRRRR hw]
  grind
#print axioms fourier_sum
