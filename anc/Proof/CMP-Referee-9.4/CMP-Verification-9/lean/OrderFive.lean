import Imports
noncomputable section
namespace SplitTest
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
-- d=2m-1, k=m-1, v_i=d^(i+1) [z^i] R(z)/d, v_0=1.
def v1 (m X : ℝ) := (2*m-1)^2-2*(m-1)*(2*m-1)+X
def v2 (m X : ℝ) := ((2-2*(m-1))*(2*m-1)*v1 m X + 2*(m-1)*(2*m-1)^2+
  2*X*v1 m X)/2
def v3 (m X : ℝ) := ((4-2*(m-1))*(2*m-1)*v2 m X + (2*m-3)*(2*m-1)^2*v1 m X+
  X*(2*v2 m X+(v1 m X)^2))/3
def v4 (m X : ℝ) := ((6-2*(m-1))*(2*m-1)*v3 m X + (2*m-4)*(2*m-1)^2*v2 m X+
  X*(2*v3 m X+2*v1 m X*v2 m X))/4
def poly (m X : ℝ) := 4*X*(X-m^2)^2+(37*m-15)*X*(X-m^2)+
    (9*m^3+70*m^2-54*m+9)*X+m^3*(24*m-60)+m*(78*m-45)+9

theorem order_five_identity (m X : ℝ) :
    18*(v2 m X*v4 m X-(v3 m X)^2) =
    -(X*(m-2)*(2*m-1)^3*poly m X) := by
  unfold v4 v3 v2 v1 poly
  ring

theorem order_five (m X : ℝ) (hm : 4 ≤ m) (hx : m^2 ≤ X) :
    v2 m X*v4 m X-(v3 m X)^2 < 0 := by
  have hp : 0 < m := by linarith
  have ha : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hq : 0 ≤ X-m^2 := by linarith
  have hb : 0 < 37*m-15 := by linarith
  have hd : 0 < 24*m-60 := by linarith
  have he : 0 < 78*m-45 := by linarith
  have hf : 0 < 9*m^3+70*m^2-54*m+9 := by nlinarith [show 0 < m^3 by positivity]
  have hP : 0 < poly m X := by unfold poly; positivity
  have hg : 0 < m-2 := by linarith
  have hh : 0 < 2*m-1 := by linarith
  have ht : 0 < X*(m-2)*(2*m-1)^3*poly m X := by positivity
  linarith [order_five_identity m X]
theorem scalar_shortcut_fails (X : ℝ) : 0 < v2 4 X := by
  unfold v2 v1
  nlinarith [sq_nonneg (X-7/2)]
end SplitTest
