import RootOrder
open Real Set Filter Topology CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000
variable {a m : ℕ}

theorem F_zero (n : ℕ) : F n 0=1/odd n := by
  rw [F,(coeff_sum 0 n).tsum_eq_zero_add]
  simp [coeff]

theorem before (n : ℕ) {t : ℝ} (ht : 0 < t) (hl : t < xi n) : 0 < sph t n := by
  have hp := one_div_pos.mpr (odd_pos n)
  have hc : Continuous (F n) := continuous_iff_continuousAt.mpr fun s => (F_d n s).continuousAt
  have hu : 0 < F n t := by
    by_contra! h
    obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' ht.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (F n t) (F n 0) from ⟨h,by rw [F_zero];exact hp.le⟩)
    have hn : 0 < s := lt_of_le_of_ne hs.1 (fun e => by rw [←e,F_zero] at hz;exact hp.ne' hz)
    have hs0 : sph s n=0 := by rw [sph,show (∑' i, coeff s n i)=0 from hz,mul_zero]
    exact (not_le.mpr (hs.2.trans_lt hl)) ((first n).2 ⟨hn,hs0⟩)
  exact mul_pos (pow_pos ht n) hu

-- An integrating factor avoids any comparison theorem at the singular endpoint.
theorem order_step (n : ℕ) {t : ℝ} (ht : 0 < t) (hl : t ≤ xi n) :
    0 < sph t (n+1) := by
  let f (s : ℝ) := s^(n+1)*U (n+1) s
  have hc : Continuous f :=
    (continuous_id'.pow _).mul (continuous_iff_continuousAt.mpr fun s => (U_d (n+1) s).continuousAt)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt f (s^(n+1)*U n s) s := by
    convert ((hasDerivAt_id' s).pow (n+1)).mul (U_d (n+1) s) using 1
    rw [V_next n hs.1,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    have hp := hs.1
    field_simp
    ring
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f (fun u => u^(n+1)*U n u) ht hc.continuousOn hD
  have hu := mul_pos (pow_pos hs.1 (n+1)) (mul_pos hs.1 (before n hs.1 (hs.2.trans_le hl)))
  have hh : 0 < (f t-f 0)/(t-0) := lt_of_lt_of_eq hu he
  rw [show f 0=0 by simp [f,U],sub_zero,sub_zero,lt_div_iff₀ ht,zero_mul] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (pow_pos ht _).le) ht.le

theorem xi_mono : StrictMono xi := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_contra! h
  exact (order_step n (root_pos _ _) h).ne' (root_zero _ _)

def y (n i : ℕ) := sph (xi n) (n+i)
theorem y0 (n : ℕ) : y n 0=0 := root_zero _ _
theorem yp (n i : ℕ) : 0 < y n (i+1) := before _ (root_pos n 0) (xi_mono (by omega))
theorem ylim (n : ℕ) : Tendsto (y n) atTop (𝓝 0) := by
  exact ((sph_zero (xi n)).comp (tendsto_add_atTop_nat n)).congr' (Eventually.of_forall fun i => by simp [y,Nat.add_comm])
theorem yrec (n i : ℕ) :
    y n i+y n (i+2)=(D n+2*i)/xi n*y n (i+1) := by
  have h := rec_sph (xi n) (n+i)
  rw [div_mul_eq_mul_div,eq_div_iff (root_pos _ _).ne']
  simp only [y,←Nat.add_assoc,D]
  push_cast at h
  linear_combination h

def wr (a m i : ℕ) := y a (i+1)*y m i-y a i*y m (i+1)
theorem wr_step (a m i : ℕ) : wr a m (i+1)-wr a m i =
    ((D a+2*i)/xi a-(D m+2*i)/xi m)*y a (i+1)*y m (i+1) := by
  unfold wr
  linear_combination y m (i+1)*yrec a i - y a (i+1)*yrec m i

theorem ratio (h : a < m) : D a / D m < xi a / xi m := by
  have ha : 0 < xi a := root_pos _ _
  have hm : 0 < xi m := root_pos _ _
  by_contra! hr
  rw [div_le_div_iff₀ hm (dp m)] at hr
  have hstep (i : ℕ) : wr a m i ≤ wr a m (i+1) := by
    apply sub_nonneg.mp
    rw [wr_step]
    refine mul_nonneg (mul_nonneg (sub_nonneg.mpr ?_) (yp a i).le) (yp m i).le
    rw [div_le_div_iff₀ hm ha]
    nlinarith [mul_le_mul_of_nonneg_left (xi_mono h).le (Nat.cast_nonneg (α:=ℝ) i)]
  have h1 : wr a m 1 < wr a m 2 := by
    apply sub_pos.mp
    rw [wr_step]
    refine mul_pos (mul_pos (sub_pos.mpr ?_) (yp a 1)) (yp m 1)
    rw [div_lt_div_iff₀ hm ha,Nat.cast_one]
    linarith [xi_mono h]
  have zero : wr a m 0=0 := by simp [wr,y0]
  have lim : Tendsto (wr a m) atTop (𝓝 0) := by
    have hh := (((ylim a).comp (tendsto_add_atTop_nat 1)).mul (ylim m)).sub
      ((ylim a).mul ((ylim m).comp (tendsto_add_atTop_nat 1)))
    simpa only [Function.comp_def,Pi.sub_apply,Pi.mul_apply,zero_mul,sub_zero,wr] using hh
  have le : wr a m 2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim
    ((eventually_ge_atTop 2).mono fun i hi => monotone_nat_of_le_succ hstep hi)
  linarith [hstep 0]
end CMP7
