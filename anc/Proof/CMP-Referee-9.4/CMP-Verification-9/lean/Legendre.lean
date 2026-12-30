import Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
open Complex MeasureTheory intervalIntegral
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 800000

def P : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | n+2 => fun x => ((2*(n:ℂ)+3)*x*P (n+1) x - (n+1:ℂ)*P n x)/(n+2:ℂ)

def dP : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun x => x*dP n x+(n+1:ℂ)*P n x

theorem nc (n : ℕ) : (n+2:ℂ) ≠ 0 := by
  exact_mod_cast (show n+2 ≠ 0 by omega)

theorem dstep (n : ℕ) (x : ℝ) :
    (x:ℂ)*dP (n+1) x-dP n x=(n+1:ℂ)*P (n+1) x := by
  induction n with
  | zero => simp [P,dP]
  | succ n ih =>
    rw [show n.succ+1=n+2 from rfl,P,dP]
    push_cast
    have hn := nc n
    rw [show (n:ℂ)+1+1=n+2 by ring,mul_div_cancel₀ _ hn]
    rw [dP] at ih ⊢
    linear_combination (x:ℂ)*ih

theorem deriv_gap (n : ℕ) (x : ℝ) :
    dP (n+2) x-dP n x=(2*(n:ℂ)+3)*P (n+1) x := by
  rw [dP]
  push_cast
  linear_combination dstep n x

theorem deriv_cast (x : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
  simpa using ofRealCLM.hasDerivAt (x:=x)

theorem hasP (n : ℕ) (x : ℝ) : HasDerivAt (P n) (dP n x) x := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const x 1
  | one => simpa [P,dP] using deriv_cast x
  | more n h0 h1 =>
    have hh := ((((deriv_cast x).const_mul (2*(n:ℂ)+3)).mul h1).sub
      (h0.const_mul (n+1:ℂ))).div_const (n+2:ℂ)
    rw [P]
    convert hh using 1
    rw [eq_div_iff (nc n)]
    linear_combination (n+2:ℂ)*deriv_gap n x - (2*(n:ℂ)+3)*dstep n x

theorem contP (n : ℕ) : Continuous (P n) :=
  continuous_iff_continuousAt.mpr (fun x => (hasP n x).continuousAt)

theorem edge (n : ℕ) (x : ℝ) (hx : (x:ℂ)^2=1) : P n x=(x:ℂ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h0 h1 =>
    rw [P];dsimp only;rw [h0,h1,div_eq_iff (nc n),pow_add (x:ℂ) n 2,pow_succ,hx]
    linear_combination (2*(n:ℂ)+3)*(x:ℂ)^n*hx

def primitive (q : ℝ → ℂ) (v : ℝ) := ∫ u in (-1:ℝ)..v, q u
def moment (n : ℕ) (q : ℝ → ℂ) := ∫ u in (-1:ℝ)..1, P n u*q u
theorem prim_deriv {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) :
    HasDerivAt (primitive q) (q x) x :=
  integral_hasDerivAt_right (hq.intervalIntegrable _ _) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
theorem prim_cont {q : ℝ → ℂ} (hq : Continuous q) : Continuous (primitive q) :=
  continuous_iff_continuousAt.mpr (fun x => (prim_deriv hq x).continuousAt)

-- The primitive of q produces just two adjacent Legendre modes.
theorem primitive_moment {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) :
    (2*(n:ℂ)+3)*moment (n+1) (primitive q)=moment n q-moment (n+2) q := by
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=fun x => P (n+2) x - P n x) (u':=fun x => (2*(n:ℂ)+3)*P (n+1) x)
    (v:=primitive q) (v':=q) ((contP _).sub (contP _)).continuousOn
    (prim_cont hq).continuousOn
    (fun x _ => by dsimp only;rw [←deriv_gap];exact (hasP _ x).sub (hasP _ x)) (fun x _ => prim_deriv hq x)
    ((continuous_const.mul (contP _)).intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  have ha (x : ℝ) (hx : (x:ℂ)^2=1) : P (n+2) x-P n x=0 := by
    rw [edge _ _ hx,edge _ _ hx,pow_add,hx,mul_one,sub_self]
  dsimp only at h
  rw [ha 1 (by norm_num),ha (-1) (by norm_num),zero_mul,zero_mul,sub_zero,zero_sub] at h
  simp_rw [sub_mul,mul_assoc] at h
  rw [integral_sub (((contP _).mul hq).intervalIntegrable _ _)
    (((contP _).mul hq).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at h
  unfold moment
  linear_combination h
end CMP6.Fourier
