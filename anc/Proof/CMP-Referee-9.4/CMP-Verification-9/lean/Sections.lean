import Resolution
open Real Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def link (a i : ℕ) := 1/(W (a+i)*W (a+i+1))
theorem lp0 (a i : ℕ) : 0 < link a i := one_div_pos.mpr (mul_pos (wp _) (wp _))
theorem link_sq (a i : ℕ) :
    link a i^2 = -(1/(2*D (a+(i+1)))) - -(1/(2*D (a+i))) := by
  rw [link,div_pow,mul_pow,ws,ws,←Nat.add_assoc,D,D]
  push_cast
  field_simp
  ring

theorem link_tail (a n m : ℕ) (hn : n ≤ m) :
    ∑ i ∈ Ico n m, link a i^2 ≤ 1/(2*D (a+n)) := by
  simp_rw [link_sq]
  rw [sum_Ico_sub (fun i => -(1/(2*D (a+i)))) hn]
  have hd := dp (a+m)
  linarith [show (0:ℝ) ≤ 1/(2*D (a+m)) by positivity]

def rank (u v : H) := (innerSL ℝ u).smulRight v
theorem rank_apply (u v x : H) : rank u v x=⟪u,x⟫ • v := rfl
theorem rank_compact (u v : H) : IsCompactOperator (rank u v) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact (rank u v).toLinearMap zero_lt_one).mpr
  refine ⟨(fun r : ℝ => r • v) '' Set.Icc (-‖u‖) ‖u‖,
    isCompact_Icc.image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  exact ⟨⟪u,x⟫,abs_le.mp ((abs_real_inner_le_norm u x).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)),rfl⟩

def part (u v : ℕ → H) (a n : ℕ) := ∑ i ∈ range n, link a i • rank (u i) (v i)
theorem part_compact (u v : ℕ → H) (a n : ℕ) : IsCompactOperator (part u v a n) := by
  induction n with
  | zero => simpa only [part,range_zero,sum_empty,ContinuousLinearMap.coe_zero] using
      (isCompactOperator_zero (M₁:=H) (M₂:=H))
  | succ n ih =>
    rw [part,sum_range_succ]
    exact ih.add ((rank_compact _ _).smul (link a n))

theorem part_tail (u v : ℕ → H) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (a n m : ℕ) (hn : n ≤ m) :
    ‖part u v a m-part u v a n‖ ≤ √(1/(2*D (a+n))) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  unfold part
  rw [←sum_Ico_eq_sub _ hn,ContinuousLinearMap.sum_apply]
  have hs := sum_mul_sq_le_sq_mul_sq (Ico n m) (link a) (fun i => ‖⟪u i,x⟫‖)
  calc
    _ ≤ ∑ i ∈ Ico n m, link a i*‖⟪u i,x⟫‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      rw [ContinuousLinearMap.smul_apply,rank_apply,norm_smul,norm_smul,hv.1 i,
        mul_one,Real.norm_of_nonneg (lp0 a i).le]
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      have h := dp (a+n)
      rw [mul_pow,sq_sqrt (by positivity)]
      exact hs.trans (mul_le_mul (link_tail a n m hn)
        (hu.sum_inner_products_le x) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem part_cauchy (u v : ℕ → H) (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (a : ℕ) : CauchySeq (part u v a) := by
  have h : Tendsto (fun n => D (a+n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    unfold D; push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) n]
  have ht : Tendsto (fun n => √(1/(2*D (a+n)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
      (h.const_mul_atTop (by norm_num : (0:ℝ) < 2))).sqrt
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨n,fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (part_tail u v hu hv a n m hm) hn

def sect (e : HilbertBasis ℕ ℝ H) (a n : ℕ) :=
  part e (fun j => e (j+1)) a n + part (fun j => e (j+1)) e a n

theorem sect_sym (e : HilbertBasis ℕ ℝ H) (a n : ℕ) (x y : H) :
    ⟪sect e a n x,y⟫=⟪x,sect e a n y⟫ := by
  simp only [sect,part,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    inner_add_left,inner_add_right,inner_sum,sum_inner,ContinuousLinearMap.smul_apply,
    rank_apply,real_inner_smul_left,real_inner_smul_right,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm (e i) x,real_inner_comm (e (i+1)) x]
  ring

theorem sect_row (e : HilbertBasis ℕ ℝ H) (a n i : ℕ) (hi : i+1 < n) (x : H) :
    ⟪e (i+1),sect e a n x⟫ = link a i*⟪e i,x⟫+link a (i+1)*⟪e (i+2),x⟫ := by
  simp only [sect,part,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    inner_add_right,inner_sum,ContinuousLinearMap.smul_apply,rank_apply,
    real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,Nat.add_right_cancel_iff,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,if_pos hi,if_pos (show i < n by omega)]

theorem sect_first (e : HilbertBasis ℕ ℝ H) (a n : ℕ) (hn : 0 < n) (x : H) :
    ⟪e 0,sect e a n x⟫ = link a 0*⟪e 1,x⟫ := by
  simp only [sect,part,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    inner_add_right,inner_sum,ContinuousLinearMap.smul_apply,rank_apply,
    real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal,Nat.zero_ne_add_one,
    ite_false,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,if_pos hn,sum_const_zero,zero_add]

theorem construct [CompleteSpace H] (e : HilbertBasis ℕ ℝ H) (a : ℕ) :
    ∃ A : Jacobi a H, A.e=e ∧ IsCompactOperator A.J := by
  have h0 := e.orthonormal
  have h1 := h0.comp (fun i => i+1) (fun _ _ he => Nat.add_right_cancel he)
  obtain ⟨J,hJ⟩ := cauchySeq_tendsto_of_complete
    ((part_cauchy _ _ h0 h1 a).add (part_cauchy _ _ h1 h0 a))
  change Tendsto (sect e a) atTop (𝓝 J) at hJ
  have hc : IsCompactOperator J := by
    apply isCompactOperator_of_tendsto hJ
    exact Eventually.of_forall fun n => (part_compact e (fun j => e (j+1)) a n).add
      (part_compact (fun j => e (j+1)) e a n)
  have hp (x : H) : Tendsto (fun n => sect e a n x) atTop (𝓝 (J x)) :=
    ((ContinuousLinearMap.apply ℝ H x).continuous.tendsto J).comp hJ
  refine ⟨⟨e,J,?_,?_,?_⟩,rfl,hc⟩
  · intro u v
    exact tendsto_nhds_unique_of_eventuallyEq ((hp u).inner tendsto_const_nhds)
      (tendsto_const_nhds.inner (hp v)) (Eventually.of_forall fun n => sect_sym e a n u v)
  · intro u
    have he : ⟪e 0,J u⟫=link a 0*⟪e 1,u⟫ :=
      tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner (hp u)) tendsto_const_nhds
        ((eventually_gt_atTop 0).mono fun n hn => sect_first e a n hn u)
    rw [he,link,Nat.add_zero]
    have ha := wp a
    have hb := wp (a+1)
    field_simp
    ring
  intro u i
  have he : ⟪e (i+1),J u⟫=link a i*⟪e i,u⟫+link a (i+1)*⟪e (i+2),u⟫ :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner (hp u)) tendsto_const_nhds
      ((eventually_gt_atTop (i+1)).mono fun n hn => sect_row e a n i hn u)
  rw [he,link,link,←Nat.add_assoc]
  have ha := wp (a+i)
  have hb := wp (a+i+1)
  have hd := wp (a+i+2)
  field_simp
  ring
end CMP6
