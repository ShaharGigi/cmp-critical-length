import BesselTransform
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open scoped ComplexInnerProductSpace
variable {y : ℝ} {m : ℕ}

theorem pure_coeff (c : Idx (m+1) 0 → ℂ) (h : Jet m (dens y c)) (i : Fin (m+1))
    (hi : i.val < m) : c (.inl i) = 0 := by
  have hv := h i hi
  rw [←ip_leg (dens_cont _),dens_L2,Fintype.sum_sum_type] at hv
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hv
  change ⟪lift2 (leg i),∑ j : Fin (m+1), c (.inl j) • lift2 (leg j)⟫=0 at hv
  let d (j : Fin (m+1)) := c (.inl j)/sc j
  have hd (j : Fin (m+1)) : c (.inl j) • lift2 (leg j) = d j • unitP j := by
    rw [unitP,smul_smul,show d j*sc j=c (.inl j) from div_mul_cancel₀ _
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')]
  have hh : ⟪unitP i,∑ j : Fin (m+1), c (.inl j) • lift2 (leg j)⟫=0 := by
    rw [unitP,inner_smul_left,hv,mul_zero]
  simp_rw [hd,inner_sum,inner_smul_right,orthonormal_iff_ite.mp unit_orth] at hh
  have hz : d i=0 := by simpa [Fin.val_inj] using hh
  exact (div_eq_zero_iff.mp hz).resolve_right
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

theorem pure_test (hy : 0<y) (hroot : CMP6.sph y m ≠ 0) : Test (m+1) 0 m 1 y := by
  intro c h h'
  have hz : transform (dens y c) y=0 := by simpa [transform,moment,P,shift] using h' 0 (by decide)
  rw [dens_transform,Fintype.sum_sum_type] at hz
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hz
  have hl (i : Fin (m+1)) (hn : i ≠ Fin.last m) : c (.inl i)=0 :=
    pure_coeff c h i (by have := Fin.val_ne_of_ne hn;rw [Fin.val_last] at this;omega)
  rw [Finset.sum_eq_single (Fin.last m) (fun i _ hi => by rw [hl i hi,zero_mul])
    (by simp)] at hz
  change c (.inl (Fin.last m))*transform (P m) y=0 at hz
  rw [trans_bessel m hy] at hz
  have hm := (mul_eq_zero.mp hz).resolve_right
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ I_ne_zero)) (ofReal_ne_zero.mpr hroot))
  funext i
  cases i with
  | inl j =>
    by_cases he : j=Fin.last m
    · subst j;exact hm
    exact hl j he
  | inr j => exact Fin.elim0 j

theorem pure_free (hy : 0<y) (hroot : CMP6.sph y m ≠ 0) : Free (m+1) (2*m+1) 1 y := by
  have h := hermite_of_test hy (pure_test hy hroot)
  convert h using 1; omega

theorem pure_at_root (hy : 0<y) (hz : CMP6.sph y m=0) :
    ∃ p q, low (m+1) p ∧ low (m+1) q ∧ wave p q ≠ 0 ∧ both (2*m+1) 1 y (wave p q) := by
  obtain ⟨p,q,hp,hq,he⟩ := wave_exists 0 (low_leg m)
  rw [leg_zero] at he
  refine ⟨p,q,hp,hq,?_⟩
  rw [←he]
  constructor
  · intro h
    have hs : 0 < xi m := (first m).1.1
    have ht : 0 < xi m / 2 := by positivity
    have hh := congrFun h (xi m/2)
    rw [weight,trans_bessel m ht] at hh
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (ofReal_injective.ne ht.ne')))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ I_ne_zero))
       (ofReal_ne_zero.mpr (before m ht (by linarith)).ne'))) hh
  refine ⟨?_,?_⟩
  · rw [cancel_weight (t_smooth (contP _)),if_pos rfl,show 2*m+1-(m+1)=m by omega]
    exact pure_vanish _
  rw [cancel_weight (t_smooth (contP _)),if_neg hy.ne']
  intro j hj
  rw [show j=0 by omega,iteratedDeriv_zero,trans_bessel m hy,hz,ofReal_zero,mul_zero]

theorem pure_iff (m : ℕ) (hy : 0<y) :
    Free (m+1) (2*m+1) 1 y ↔ CMP6.sph y m ≠ 0 := by
  refine ⟨fun h hz => ?_,pure_free hy⟩
  obtain ⟨p,q,hp,hq,hn,hb⟩ := pure_at_root hy hz
  obtain ⟨rfl,rfl⟩ := h p q hp hq hb
  exact hn zero_wave
end CMP8
