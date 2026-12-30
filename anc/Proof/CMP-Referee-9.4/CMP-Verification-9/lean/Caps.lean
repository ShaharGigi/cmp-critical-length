import Init
/- Standalone natural-number certificates. See the interpolation proof for the
   correspondence of the products and sums with the real bounds. -/
namespace CMP.Caps
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * fac i
def linearProd (a h : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (a+h*j)*linearProd a h j
def downProd (a h : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (a-h*j)*downProd a h j
-- Sum in reverse order with the binomial coefficients updated exactly.
def fsum (p w : Nat) : Nat → Nat → Nat
  | 0, c => c*w^p
  | i+1,c => c*(w-5000*(i+1))^p + fsum p w i (c*(i+1)/(p-i))
def valid (b : Nat) : Bool :=
  let u := 17*b
  let v := if b ≤ 30 then 67 else if b ≤ 62 then 83 else 89
  let w := u*v
  let p := w/5000
  let l := (3*b+9)/10
  let h := b-1-p-l
  let nf := fsum p w p 1
  let df := 5000^p*fac p
  let na := linearProd (3*u) (if b ≤ 10 then 10 else 50) l
  let da := linearProd (3*u) 150 l
  let nb := downProd ((u+50*l)*v) 5000 p
  let db := (50*l*v)^p
  let dt := 2^(h+1)
  let nt := max dt ((if b ≤ 10 then 9 else 7)^h)
  let ns := if b ≤ 10 then 630*u^3*(l+2)+126*u^2*50*l*(l+1)+44*u*50^2*l^3 else 3*b
  let ds := if b ≤ 10 then 2*7*81*(50*l)^3 else 1
  decide (p+l+1 ≤ b ∧ 0 < nf*na*nb*dt ∧
    5*ns*(nf*na*nb*dt)^2 < 4*ds*(df*da*db*nt)^2)

def block (a : Nat) : Nat → Bool
  | 0 => true
  | i+1 => valid (a+i) && block a i

theorem covers (a n : Nat) (s : block a n = true) (i : Nat) (lo : a ≤ i)
    (hi : i < a+n) : valid i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at s
    by_cases h : i=a+n
    · exact h.symm ▸ s.1
    exact ih s.2 (by omega)

theorem rate : (93*79)^303 * 11^150 * 2^397 * 100^500 <
    (25*50)^303 * 16^150 * 7^397 * 97^500 := by decide +kernel
theorem start : 2700*500*97^500 < 100^500 := by decide +kernel

theorem run2 : block 2 48 = true := by decide +kernel
theorem run50 : block 50 50 = true := by decide +kernel
theorem run100 : block 100 50 = true := by decide +kernel
theorem run150 : block 150 50 = true := by decide +kernel
theorem run200 : block 200 50 = true := by decide +kernel
theorem run250 : block 250 50 = true := by decide +kernel
theorem run300 : block 300 50 = true := by decide +kernel
theorem run350 : block 350 50 = true := by decide +kernel
theorem run400 : block 400 50 = true := by decide +kernel
theorem run450 : block 450 50 = true := by decide +kernel

theorem finite_range (b : Nat) (lo : 2 ≤ b) (hi : b < 500) : valid b = true := by
  by_cases h2 : b < 50
  · exact covers 2 48 run2 b (by omega) h2
  by_cases h50 : b < 100
  · exact covers 50 50 run50 b (by omega) h50
  by_cases h100 : b < 150
  · exact covers 100 50 run100 b (by omega) h100
  by_cases h150 : b < 200
  · exact covers 150 50 run150 b (by omega) h150
  by_cases h200 : b < 250
  · exact covers 200 50 run200 b (by omega) h200
  by_cases h250 : b < 300
  · exact covers 250 50 run250 b (by omega) h250
  by_cases h300 : b < 350
  · exact covers 300 50 run300 b (by omega) h300
  by_cases h350 : b < 400
  · exact covers 350 50 run350 b (by omega) h350
  by_cases h400 : b < 450
  · exact covers 400 50 run400 b (by omega) h400
  exact covers 450 50 run450 b (by omega) hi
end CMP.Caps
