import OscWeight
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix
variable {m r s a : ℕ}

def moments (a r : ℕ) (x : ℝ) : Sq r :=
  fun i j => ∫ t in (-1:ℝ)..1, kernel x t * ((1-(t:ℂ)^2)^a * (t:ℂ)^(i.val+j.val))

def D (a r : ℕ) (x : ℝ) : ℂ := (moments a r x).det

def ctr (m r s : ℕ) : ℂ :=
  (block (frame m r) s 0).det / scale s r

theorem ctr_ne (he : s+r=2*m+2) : ctr m r s ≠ 0 :=
  div_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (frameH he))) (scale_ne _ _)

def cols (a r : ℕ) (j : Fin r) := four a j.val

theorem colC (a r : ℕ) (j : Fin r) : ContDiff ℝ ∞ (cols a r j) :=
  t_smooth (pc _)

theorem colDet (a r : ℕ) (x : ℝ) :
    (block (cols a r) 0 x).det = (∏ i : Fin r, I^i.val) * D a r x := by
  rw [D,←det_mul_column (fun i : Fin r => I^i.val)]
  congr 1
  ext i j
  simp only [block,cols,four,zero_add,transform_jet (pc _),of_apply,moments,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [freq,Pev,eval_mul,eval_pow,eval_X,W,eval_sub,eval_one,mul_pow,pow_add]
  ring

theorem dictionary_cross (hm : a+r=m+1) (he : s+r=2*m+2) (x : ℝ) :
    tau m r x * D a r 0 = ctr m r s * (x:ℂ)^(r*s) * D a r x := by
  let v := fun j : Fin r => weight 0 s (cols a r j)
  have hl (j : Fin r) : vanish s 0 (v j) := by
    rw [show v j = weight 0 s (cols a r j) by rfl,
        cancel_weight (colC a r j),if_pos rfl,Nat.sub_self]
    exact fun _ h => by omega
  have h := bridge he v (memberG hm he) hl x
  unfold v at h
  rw [highDet (colC a r),weightDet (colC a r),colDet,colDet] at h
  have hp : (∏ i : Fin r, I^i.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ I_ne_zero)
  unfold ctr
  apply mul_left_cancel₀ hp
  field_simp [scale_ne]
  linear_combination h

theorem D_ne_before (hm : a+r=m+1) (hr : 2 ≤ r) {x : ℝ}
    (hx : 0<x) (hu : x ≤ xi m) (h0 : D a r 0 ≠ 0) : D a r x ≠ 0 := by
  intro hz
  have h := dictionary_cross hm (s:=2*m+2-r) (by omega) x
  rw [hz,mul_zero] at h
  exact (mul_ne_zero (noncollision_first (by omega) hr hx hu) h0) h
end Osc
