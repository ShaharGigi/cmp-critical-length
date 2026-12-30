import Edge
/- Exact integer certificate for the compact part of the main slit.
   Each term is an upper bound in millionths. No floating point or native_decide. -/
namespace Next75
namespace Grid
def D : Nat := 40
def S : Nat := 39*D^4
def W : Nat := 30*D^6
def cost (i j : Nat) : Nat :=
  let p := 2*D+i+1
  if 9*p^2*(D^3-i*j^2) < 16*D^5 then 0 else
  let u := p*(S/D)
  let b := max (4*S/3) (3*(p-1)*(13*D^3-9*(i+1)*(j+1)^2))
  let z := max (633*(W/10)) (64*W-(10*D+p)*(j+1)*(3*D^4)+20*j^3*D^3) + 12*i*j^5
  let num := u^2*(u+b-2*S)*(2*j+1)*(64*W)^64
  let den := S*b*(u+b)*2*D^2*z^64
  1+1000000*num/den
def total (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total i j + cost i j
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def rows : Nat → List Nat
  | 0 => []
  | k+1 => total k 80 :: rows k
theorem compact_rows : rows 40 = [2033735, 1990193, 2073935, 2028864, 1983925, 2058082, 2011997, 2078231, 2030481, 2088855, 2140610, 2090753, 2134822, 2172811, 2121176, 2151911, 2176923, 2196128, 2210081, 2219191, 2223685, 2223847, 2219992, 2212483, 2239018, 2222164, 2230872, 2229630, 2235916, 2217357, 2202881, 2185365, 2161938, 2132395, 2101581, 2072841, 2046702, 2023415, 2003147, 1986108] := by decide +kernel
theorem compact_bound : ∀ x ∈ rows 40, x < 2250000 := by
  rw [compact_rows]
  decide +kernel
end Grid
end Next75
