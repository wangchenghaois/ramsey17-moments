import LocalTriple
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

-- i,j,k are the colours of edges 01,02,03. The opposite colours are l,m,n.
def pick (a b : Color) (f : Color → K) := f a - f b
abbrev SixFn (K : Type) := Color → Color → Color → Color → Color → Color → K
abbrev Three (K : Type) := Color → Color → Color → K
def signs (f : SixFn K) : K :=
  pick R G fun i => pick R B fun j => pick B G fun k =>
  pick R G fun l => pick R B fun m => pick B G fun n => f i j k l m n

def join (f : Three K) (i j k l m n : Color) :=
  f i j k * f i m n * f l j n * f l m k

def network (f : Three K) := signs (join f)

def nodes (x : Board) (i j k l m n : Color) : K :=
  atom x.a i j k * atom x.b i m n * atom x.c l j n * atom x.d l m k

theorem pick_shift {α : Type} {e : Avg α K} (h : Linear e)
    (i j : Color) (f : α → Color → K) :
    e (fun a => pick i j (f a)) = pick i j (fun c => e fun a => f a c) := by
  unfold pick; rw [h.sub]

theorem interchange {α : Type} {e : Avg α K} (h : Linear e)
    (f : α → SixFn K) :
    e (fun a => signs (f a)) =
      signs (fun i j k l m n => e fun a => f a i j k l m n) := by
  simp only [signs,pick_shift h]

theorem prodSigns (a b c d e f : V K) :
    signs (fun i j k l m n => a i*(b j*(c k*(d l*(e m*f n))))) =
    pick R G a * (pick R B b * (pick B G c * (pick R G d * (pick R B e * pick B G f)))) := by
  have mul (i j : Color) (x : K) (u : V K) :
      pick i j (fun t => x*u t) = x*pick i j u := by unfold pick; grind
  have post (i j : Color) (x : K) (u : V K) :
      pick i j (fun t => u t*x) = pick i j u*x := by unfold pick; grind
  simp only [signs,mul,post]

theorem sides (d : Q → Color → Pair K) (i j : Color) (x y : Q) :
    (pairScore d i j x y).1 - (pairScore d i j x y).2 =
    pick i j (fun c => ((d x c).1-(d x c).2) * ((d y c).1-(d y c).2)) := by
  simp only [pairScore,eqSide,neSide,pick]
  grind

theorem oneBoard (x : Board) :
    (gaps [p5 x,p4 x,p3 x,p2 x,p1 x,p0 x] : K) = signs (nodes x) := by
  let a : V K := fun t => du x.a t * du x.b t
  let b : V K := fun t => dv x.a t * dv x.c t
  let c : V K := fun t => dw x.a t * dw x.d t
  let d : V K := fun t => du x.c t * du x.d t
  let e : V K := fun t => dv x.b t * dv x.d t
  let f : V K := fun t => dw x.b t * dw x.c t
  have prod : (nodes x : SixFn K) = fun i j k l m n =>
      a i*(b j*(c k*(d l*(e m*f n)))) := by
    funext i j k l m n
    unfold a b c d e f nodes atom
    grind
  rw [prod,prodSigns]
  simp only [gaps,p0,p1,p2,p3,p4,p5,u,v,w,sides,a,b,c,d,e,f,du,dv,dw]
  grind

theorem post {α : Type} {e : Avg α K} (h : Linear e) (f : α → K) (c : K) :
    e (fun a => f a * c) = e f * c := by
  rw [show (fun a => f a*c) = (fun a => c*f a) by funext; grind,h.mul]
  grind

theorem productMean (r g b : K) (f g' h i : Q → K) :
    mean r g b (fun x => f x.a*g' x.b*h x.c*i x.d) =
    block r g b f * block r g b g' * block r g b h * block r g b i := by
  have lin : Linear (block r g b) := (drawLinear r g b).fourL
  simp only [mean,four,lin.mul,post lin]

theorem byVertex (r g b : K) (i j k l m n : Color) :
    mean r g b (fun x => nodes x i j k l m n) =
    (4*(r+g+b))^4 * join (tensor r g b) i j k l m n := by
  unfold nodes join
  rw [productMean r g b (fun a => atom a i j k) (fun a => atom a i m n)
    (fun a => atom a l j n) (fun a => atom a l m k)]
  simp only [localThird]
  grind

theorem factor (r g b : K) :
    mean r g b (fun x => gaps [p5 x,p4 x,p3 x,p2 x,p1 x,p0 x]) =
      (4*(r+g+b))^4 * network (tensor r g b) := by
  simp only [oneBoard]
  rw [interchange (meanLinear r g b) nodes]
  have scale (i j : Color) (s : K) (f : V K) :
      pick i j (fun t => s*f t) = s*pick i j f := by unfold pick; grind
  simp only [byVertex,network,signs,scale]
#print axioms factor
end Ramsey17.Parity
