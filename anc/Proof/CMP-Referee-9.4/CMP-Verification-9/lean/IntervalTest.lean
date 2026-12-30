import GapGrid
open CMP8
namespace CMP9
set_option maxRecDepth 8000
def g := 31415
def speed (a X q : ℕ) := decide (q^2*X^2 ≤ g^2*X^2+q^2*a*(a+1)*10000^2)
def stepOK (a i : ℕ) := let u := lower a i
                        let v := lower a (i+1)
                        decide (u<v) && speed a v (v-u)
def gridOK (a : ℕ) := decide (0<lo a ∧ lower a 0=lo a) && runs (stepOK a) 0 40
def gap (a X : ℕ) := if speed a X 33600 then 33600 else g
def r (a X i : ℕ) := X-lower a i
def w (a X p j : ℕ) := max (g*j) (lower a (p+1+j)-X)
def K := 100000000
structure Fr where
  n : ℕ
  d : ℕ
def Fr.mul (f e : Fr) : Fr := ⟨f.n*e.n,f.d*e.d⟩
def Fr.cap (f : Fr) := f.n*K/f.d+1
def many (f : ℕ → Fr) : ℕ → Fr
  | 0 => ⟨1,1⟩
  | k+1 => (many f k).mul (f k)
def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addUp f k+f k
def nf (a X c i j : ℕ) : Fr :=
  ⟨r a X i*(c+r a X j),gap a X*((i-j)+(j-i))*c⟩
def pf (a X Y p i j : ℕ) : Fr :=
  ⟨r a X i*(3*Y+2*w a X p j),3*Y*(r a X i+w a X p j)⟩
def cf (X Y c d h : ℕ) : Fr :=
  let u := (2*c+3*X)*d
  let v := 2*(3*Y-2*d)*c
  if h=0 then ⟨1,1⟩ else ⟨u^h,(u+v)*(u+2*v)^(h-1)⟩
def column (a b X Y p i : ℕ) : Fr :=
  let k := Audit.l b
  let c := w a X p k
  ((many (fun j => nf a X c i (Audit.omitAt i j)) p).mul
    (many (pf a X Y p i) k)).mul (cf X Y c (r a X i) (b-1-p-k))
def massCap (X Y t c : ℕ) :=
  let d := X-t
  let v := t+Y
  (Fr.mk (d^3*(X*(2*g+c)+2*c*(g+c))) (t*(2*g*c^3))).cap+
    (Fr.mk (d^3*(g+v)) (t*(g*v^2))).cap
def block (a b X Y p : ℕ) :=
  let k := Audit.l b
  let c := w a X p k
  decide (p+1+k ≤ b ∧ p+1+k ≤ 40 ∧
    massCap X Y (lo a) c*(addUp (fun i => (column a b X Y p i).cap) (p+1))^2 < K^3)
def scan (a b X Y : ℕ) : ℕ → Bool
  | 0 => decide (X ≤ lower a 0)
  | i+1 => decide (X ≤ lower a (i+1)) &&
      runs (fun p => block a b X Y p) 0 (i+1)
def bound (a X : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if lower a i < X then i+1 else bound a X i
def verify (a b : ℕ) :=
  let X := hi (a+b)
  let Y := lo (a+b)
  decide (0<Y ∧ 2*(X-lo a) ≤ Y) && scan a b X Y (bound a X 21)
def pair (a b : ℕ) := fits a b || verify a b
def row (m : ℕ) := runs (fun b => pair (m-b) b) 2 (m/2-1)
end CMP9
