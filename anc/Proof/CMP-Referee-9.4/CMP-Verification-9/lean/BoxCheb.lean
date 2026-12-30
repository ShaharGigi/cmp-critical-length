import BoxBounds
open CMP6 CMP7 CMP8 Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP9
set_option maxHeartbeats 1800000
variable {a b p i j X Y : ℕ} {x : ℝ}

theorem geometric (z : ℝ) (hz : 1 ≤ z) (k : ℕ) :
    z*(2*z-1)^k ≤ Audit.C z (k+1) := by
  induction k with
  | zero => simp [Audit.C]
  | succ k ih =>
    have hm := (Audit.growth z z hz le_rfl k).2.1
    rw [pow_succ,←mul_assoc,Audit.C]
    linarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 2*z-1 by linarith)]

def arg (X Y c u : ℕ) : ℝ :=
  1+2*(1/3-(1-(Y:ℝ)/u))/(2/3+(X:ℝ)/c)

theorem eval_cf {c u h : ℕ} (hc : (0:ℝ)<c) (hd : (0:ℝ)<u) (hr : 2*(u:ℝ) ≤ Y) :
    1 / Audit.C (arg X Y c u) h ≤ (cf X Y c u h).val := by
  let A := ((2:ℝ)*c+3*X)*u
  let B := (2:ℝ)*(3*Y-2*u)*c
  have ha : 0 < A := by unfold A;positivity
  have hb : 0 ≤ B := by
    unfold B
    have : (0:ℝ) ≤ 3*Y-2*u := by linarith
    positivity
  have e1 : arg X Y c u=(A+B)/A := by
    unfold arg A B
    field_simp
    ring
  have ho : 1 ≤ arg X Y c u := by rw [e1,le_div_iff₀ ha];linarith
  cases h with
  | zero => simp [cf,Fr.val,Audit.C]
  | succ k =>
    have he : 2*arg X Y c u-1=(A+2*B)/A := by rw [e1];field_simp;ring
    have hp : 0 < arg X Y c u*(2*arg X Y c u-1)^k :=
      mul_pos (by linarith) (pow_pos (by linarith) _)
    apply (div_le_div_of_nonneg_left zero_le_one hp (geometric _ ho k)).trans
    rw [he,e1,cf,if_neg (by omega),Fr.val]
    have hsub : 2*u ≤ 3*Y := by exact_mod_cast (show 2*(u:ℝ)≤3*Y by linarith)
    push_cast [Nat.cast_sub hsub]
    change 1/((A+B)/A*((A+2*B)/A)^k) ≤ A^(k+1)/((A+B)*(A+2*B)^k)
    rw [div_pow,div_mul_div_comm,one_div,inv_div,pow_succ']

namespace Frame
variable (F : Frame a b p X Y x)
include F

theorem positive_box (hi : i ≤ p) (hj : j < Audit.l b) {s : ℝ}
    (hs : Survives a b p X x s) :
    |(pos a p x j-s)/(pos a p x j-neg a x i)| ≤ (pf a X Y p i j).val := by
  have hx := F.xp
  have hd := F.dist hi
  have he := F.ep j
  have hr := F.rp hi
  have hy := F.yp
  have hden : 0 < pos a p x j-neg a x i := sub_pos.mpr ((F.below hi).trans (F.above _))
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hs.2.2 j hj)) hden.le),pos,neg,
    CMP.positive_cross _ _ _ _ hx hd he]
  let u := (r a X i:ℝ)
  let v := (w a X p j:ℝ)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hu : 0 < u := hr
  have h1 : v/u ≤ e a p x j/d a x i :=
    div_le_div₀ he.le (F.wp hj.le) hd (F.radius hi)
  have h2 : (2/3:ℝ)*u/Y ≤ 1 := by rw [div_le_iff₀ hy];unfold u;linarith [F.size hi]
  calc
    _ ≤ (1+(2/3*u/Y)*(e a p x j/d a x i))/(1+e a p x j/d a x i) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply add_le_add le_rfl
      rw [mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
      have h3 : (1-s)*d a x i ≤ (2/3)*u := mul_le_mul (by linarith [hs.1]) (F.radius hi) hd.le (by norm_num)
      rw [div_le_div_iff₀ hx hd]
      have h4 := mul_le_mul_of_nonneg_right F.range.1 (show 0 ≤ 2/3*u*e a p x j by positivity)
      field_simp
      rw [le_div_iff₀ (by positivity)]
      linarith only [h4,mul_le_mul_of_nonneg_right h3 (show 0 ≤ e a p x j*Y by positivity)]
    _ ≤ (1+(2/3*u/Y)*(v/u))/(1+v/u) :=
      CMP.positive_factor _ _ _ h2 (div_nonneg hv hu.le) h1
    _ = _ := by
      rw [pf,Fr.val]
      push_cast
      change _ = u*(3*Y+2*v)/(3*Y*(u+v))
      field_simp
      ring

theorem arg_lower (hi : i ≤ p) :
    1 ≤ arg X Y (cut a b X p) (r a X i) ∧
    arg X Y (cut a b X p) (r a X i) ≤ Audit.χ x (cut a b X p) (neg a x i) := by
  have hr := F.rp hi
  have hx := F.xp
  have hc := F.cp
  have h1 : (1:ℝ) ≤ (Y:ℝ)/r a X i := by rw [le_div_iff₀ hr];linarith [F.size hi]
  have h2 := div_le_div₀ hx.le F.range.1 (F.dist hi) (F.radius hi)
  rw [arg,Audit.χ,neg]
  have h3 : 0 ≤ 2*(1/3-(1-(Y:ℝ)/r a X i)) := by linarith
  constructor
  · exact le_add_of_nonneg_right (div_nonneg h3 (by positivity))
  exact add_le_add le_rfl (div_le_div₀ (by linarith : 0 ≤ 2*(1/3-(1-x/d a x i))) (by linarith) (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right F.range.2 hc.le)))

theorem cheb_box (hi : i ≤ p) (h : ℕ) {s : ℝ} (hs : Survives a b p X x s) :
    |Audit.C (Audit.χ x (cut a b X p) s) h / Audit.C (Audit.χ x (cut a b X p) (neg a x i)) h|
    ≤ (cf X Y (cut a b X p) (r a X i) h).val := by
  obtain ⟨ho,hl⟩ := F.arg_lower hi
  have hg := Audit.growth _ _ ho hl h
  have hx := F.xp
  have hc := F.cp
  have hh : 0 < 2/3+x/(cut a b X p:ℝ) := by positivity
  have h1 : -1 ≤ Audit.χ x (cut a b X p) s := by
    rw [Audit.χ,←sub_le_iff_le_add',le_div_iff₀ hh];linarith [hs.2.1]
  have h2 : Audit.χ x (cut a b X p) s ≤ 1 := by
    rw [Audit.χ,add_le_iff_nonpos_right]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) hh.le
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le (hg.1.trans hg.2.2.1))]
  exact (div_le_div₀ zero_le_one (Audit.unit _ h1 h2 _) (zero_lt_one.trans_le hg.1)
    hg.2.2.1).trans (eval_cf hc (F.rp hi) (F.size hi))
end Frame
end CMP9
