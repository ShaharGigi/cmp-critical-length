import OscMinor
import OscODE
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix CMP6
variable {m r : ℕ} {x : ℝ}

/-- Reverse the jet polynomials to test their determinant at zero. -/
def S (m : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | 2 => 2*(m:ℤ[X])
  | k+3 => (2*(m:ℤ[X])-((k:ℤ[X])+1))*S m (k+2) -
      X^2*(S m (k+1)+((k:ℤ[X])+1)*S m k)

def val (x : ℝ) : ℤ[X] →+* ℂ := (aeval (x:ℂ)).toRingHom

theorem valX (x : ℝ) : val x X = (x:ℂ) := aeval_X _

theorem at_zero (m j : ℕ) (hj : j ≤ 2*m) :
    (2*(m:ℂ)+1) * val 0 (S m j) =
      if j=0 then 0 else ((2*m+1).descFactorial j : ℂ) := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have e : val 0 (S m (j+1)) =
        if j=0 then 1 else (2*(m:ℂ)+1-j)*val 0 (S m j) := by
      match j with
      | 0 => simp [S]
      | 1 => simp [S,map_ofNat]
      | k+2 =>
        rw [show k+2+1=k+3 by omega,S,map_sub,map_mul,map_mul,map_pow,valX,ofReal_zero]
        simp only [map_sub,map_add,map_natCast,map_mul,map_one,map_ofNat,Nat.cast_add]
        rw [if_neg (by omega),zero_pow (by decide : 2≠0),zero_mul,sub_zero]
        push_cast
        ring
    rw [e,if_neg (Nat.succ_ne_zero j)]
    by_cases hj0 : j=0
    · subst j;simp
    rw [if_neg hj0,mul_left_comm,ih (by omega),if_neg hj0,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_sub (by omega : j ≤ 2*m+1)]
    push_cast
    rfl

def symbolic (m r : ℕ) : Matrix (Fin r) (Fin r) ℤ[X] :=
  fun i j => S m (i.val+j.val)

theorem det_nonzero (hr : 2 ≤ r) (hm : r ≤ m+1) : (symbolic m r).det ≠ 0 := by
  let A := (val 0).mapMatrix (symbolic m r)
  have hn := changedEntry hr hm ((2*(m:ℂ)+1) • A)
    (fun i j => at_zero m (i.val+j.val) (by omega))
  rw [det_smul,show A.det=val 0 (symbolic m r).det from ((val 0).map_det _).symm] at hn
  intro hz
  rw [hz,map_zero,mul_zero] at hn
  exact hn rfl

theorem scaled (hx : 0<x) (hz : sph x m=0) (n : ℕ) :
    (x:ℂ)^n * iteratedDeriv n (phi m) x =
      ((x:ℂ)*deriv (phi m) x) * val x (S m n) := by
  have h0 : phi m x = 0 := by rw [phi_eval _ hx,hz,ofReal_zero,mul_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [S,h0]
    | 1 => simp [S,iteratedDeriv_succ]
    | 2 =>
      have hh := recurrence m 0 hx
      simp only [iteratedDeriv_zero,lin,h0,mul_zero,sub_zero,Nat.cast_zero] at hh
      rw [S,map_mul,map_ofNat,map_natCast,sq,mul_assoc,hh]
      rw [iteratedDeriv_succ (n:=0),iteratedDeriv_zero]
      ring
    | k+3 =>
      have h2 := ih (k+2) (by omega)
      have h1 := ih (k+1) (by omega)
      have hk := ih k (by omega)
      rw [S]
      simp only [map_sub,map_mul,map_ofNat,map_natCast,map_add,map_one,map_pow,valX]
      linear_combination
        (x:ℂ)^(k+2) * jetR m k hx +
        (2*(m:ℂ)-(k+1)) * h2 - (x:ℂ)^2 * h1 - (x:ℂ)^2 * (k+1:ℂ) * hk

theorem scaled_det (hx : 0<x) (hz : sph x m=0)
    (r : ℕ) : (x:ℂ)^(r*(r-1)) * tau m r x =
      ((x:ℂ)*deriv (phi m) x)^r * val x (symbolic m r).det := by
  let T : Sq r := of fun i j => iteratedDeriv (i.val+j.val) (phi m) x
  let e (i : Fin r) := (x:ℂ)^i.val
  have eq : (of fun i j => e i * (of fun k l => e l * T k l) i j) =
      ((x:ℂ)*deriv (phi m) x) • ((val x).mapMatrix (symbolic m r)) := by
    ext i j
    change (x:ℂ)^i.val*((x:ℂ)^j.val*iteratedDeriv (i.val+j.val) (phi m) x) =
      ((x:ℂ)*deriv (phi m) x)*val x (S m (i.val+j.val))
    rw [←mul_assoc,←pow_add,scaled hx hz]
  rw [RingHom.map_det]
  have h := congrArg Matrix.det eq
  rw [det_mul_column,det_mul_row,det_smul] at h
  have hsum : (∑ i : Fin r, i.val) + (∑ i : Fin r, i.val) = r*(r-1) := by
    have hrev := Equiv.sum_comp (Fin.revPerm (n:=r)) (fun i : Fin r => i.val)
    change (∑ i : Fin r, i.rev.val) = _ at hrev
    conv_lhs => rhs; rw [← hrev]
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, (r-1) := Finset.sum_congr rfl (fun i _ => by rw [Fin.val_rev];omega)
      _ = _ := by simp
  rw [show T.det = tau m r x from rfl, ← mul_assoc, show (∏ i, e i) * (∏ i, e i) = (x:ℂ)^(r*(r-1)) by
    simp only [e,Finset.prod_pow_eq_pow_sum,←pow_add,hsum], Fintype.card_fin] at h
  exact h

theorem tau_of_value (hx : 0<x) (hz : sph x m=0)
    (hn : val x (symbolic m r).det ≠ 0) : tau m r x ≠ 0 := by
  have h := scaled_det hx hz r
  intro he
  rw [he,mul_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr hx.ne')
    (simple m hx hz))) hn) h.symm
end Osc
