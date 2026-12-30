import FirstRoots
open Real CMP6 Filter Topology
noncomputable section
namespace CMP7
set_option maxHeartbeats 1000000
variable {a : ℕ} {x : ℝ}

theorem no_adj (hx : 0 < x) (hz : sph x (a+1)=0) : sph x a ≠ 0 :=
  fun h => adjacent x hx.ne' a h hz
theorem flux_eq (a : ℕ) (x : ℝ) :
    flux x a = U (a+1) x ^2+U a x ^2-2*((a:ℝ)+1)*sph x a*U (a+1) x := by
  unfold flux U
  linear_combination -x*sph x a * rec_sph x a

theorem flux_at (hz : sph x (a+1)=0) : flux x a=U a x^2 := by
  rw [flux_eq,show U (a+1) x=0 by simp [U,hz]]
  ring

theorem flux_d (hx : 0 < x) (hz : sph x (a+1)=0) :
    HasDerivAt (fun t => flux t a) 0 x := by
  have h0 : U (a+1) x=0 := by simp [U,hz]
  have hv : V a x=((a:ℝ)+1)/x*U a x := by rw [V_eq _ hx,h0,sub_zero]
  have hw : V (a+1) x=U a x := by rw [V_next a hx,h0,mul_zero,sub_zero]
  have he : (fun t => flux t a) =ᶠ[𝓝 x]
      fun t => U (a+1) t^2+U a t^2-2*((a:ℝ)+1)*(U a t/t)*U (a+1) t := by
    apply (eventually_gt_nhds hx).mono
    intro t ht
    dsimp only
    rw [flux_eq,show U a t/t=sph t a by rw [U,mul_div_cancel_left₀ _ ht.ne']]
  have hd := (((U_d (a+1) x).pow 2).add ((U_d a x).pow 2)).sub
    ((((U_d a x).div (hasDerivAt_id' x) hx.ne').const_mul (2*((a:ℝ)+1))).mul (U_d (a+1) x))
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  rw [hv,hw,h0]
  norm_num
  ring

theorem regular_cubic (a : ℕ) : Regular a (xi (a+1)) := by
  intro z he
  exact no_adj (root_pos (a+1) 0) (root_zero (a+1) 0) (by change sph (xi (a+1)) a=0;rw [←he];exact z.property.2)

-- The first two roots of order a bracket the first root of order a+1.
theorem bracket (a : ℕ) : xi a < xi (a+1) ∧ xi (a+1) < root a 1 := by
  refine ⟨xi_mono (by omega),?_⟩
  have hv : Continuous (F a) := continuous_iff_continuousAt.mpr fun s => (F_d a s).continuousAt
  have hz (i : ℕ) : F a (root a i) = 0 := (mul_eq_zero.mp (show
      root a i^a*F a (root a i)=0 from root_zero _ _)).resolve_left (pow_ne_zero _ (root_pos _ _).ne')
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (F a) (fun t => -t*F (a+1) t)
    ((root_mono a) (Nat.zero_lt_one)) hv.continuousOn (fun t _ => F_d a t)
  rw [hz,hz,sub_self,zero_div] at he
  have hp := (root_pos a 0).trans hs.1
  have hf := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hp.ne')
  have hh : sph s (a+1)=0 := by change s^(a+1)*F (a+1) s=0;rw [hf,mul_zero]
  exact ((first (a+1)).2 ⟨hp,hh⟩).trans_lt hs.2
end CMP7
