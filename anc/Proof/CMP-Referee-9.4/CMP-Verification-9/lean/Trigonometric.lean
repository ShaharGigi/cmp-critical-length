import CriticalWindow
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

variable {n m : ℕ} {f : RF}
def Trig (m : ℕ) (f : RF) : Prop :=
  ∃ p q : ℝ[X], p.degree < ↑(m+1) ∧ q.degree < ↑(m+1) ∧
    ∀ t : ℝ, f t = p.eval t*Real.cos t + q.eval t*Real.sin t

theorem of_trig (h : Trig m f) : RealMem (m+1) f := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  let P := p.map ofRealHom
  let Q := q.map ofRealHom
  have hP : low (m+1) P := lt_of_le_of_lt degree_map_le hp
  have hQ : low (m+1) Q := lt_of_le_of_lt degree_map_le hq
  let a := C ((2:ℂ)⁻¹)
  have hu : low (m+1) (a*(P-C I*Q)) :=
    low_const (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hP (low_const hQ _))) _
  have hv : low (m+1) (a*(P+C I*Q)) :=
    low_const (lt_of_le_of_lt (degree_add_le _ _) (max_lt hP (low_const hQ _))) _
  refine ⟨_,_,hu,hv,?_⟩
  funext t
  have h1 (r : ℝ[X]) : (r.map ofRealHom).eval (t:ℂ) = ↑(r.eval t) := by
    rw [eval_map];exact eval₂_at_apply ofRealHom t
  change wave _ _ t=Complex.ofReal (f t)
  simp only [wave,Pi.add_apply,term,(kernel_pair t).1,(kernel_pair t).2,Pev,
    P,Q,a,eval_mul,eval_add,eval_sub,eval_C,h1,he,ofReal_add,ofReal_mul]
  linear_combination -(Complex.ofReal (q.eval t))*(Real.sin t:ℂ)*I_sq

theorem project_poly (A : ℂ →L[ℝ] ℝ) (p : ℂ[X]) (hp : low n p) :
    ∃ r : ℝ[X], r.degree < ↑n ∧ ∀ t : ℝ, r.eval t=A (Pev p t) := by
  let c := degreeLTEquiv ℂ n ⟨p,mem_degreeLT.mpr hp⟩
  let r := (degreeLTEquiv ℝ n).symm (fun i => A (c i))
  refine ⟨r.val,mem_degreeLT.mp r.property,fun t => ?_⟩
  rw [eval_eq_sum_degreeLTEquiv r.property,Pev,eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hp),map_sum]
  have he : degreeLTEquiv ℝ n r = fun i => A (c i) := LinearEquiv.apply_symm_apply _ _
  apply Finset.sum_congr rfl
  intro i _
  change (degreeLTEquiv ℝ n r) i * t^i.val=A (c i * (t:ℂ)^i.val)
  rw [he,mul_comm (c i),←ofReal_pow,←real_smul,map_smul,smul_eq_mul,mul_comm]

theorem to_trig (h : RealMem (m+1) f) : Trig m f := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := project_poly reCLM (p+q) (n:=m+1)
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt hp hq))
  obtain ⟨b,hb,hb'⟩ := project_poly imCLM (q-p) (n:=m+1)
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hq hp))
  refine ⟨a,b,ha,hb,fun t => ?_⟩
  have hh : f t=(wave p q t).re := (congrArg Complex.re (congrFun he t)).symm
  rw [hh,ha',hb']
  change _=(Pev (p+q) t).re * _ + (Pev (q-p) t).im * _
  simp only [wave,Pi.add_apply,term,(kernel_pair t).1,(kernel_pair t).2,Pev,eval_add,eval_sub,
    mul_re,mul_im,add_re,add_im,sub_im,sub_re,ofReal_re,ofReal_im,I_re,I_im]
  ring

theorem trig_iff : Trig m f ↔ RealMem (m+1) f := ⟨of_trig,to_trig⟩

def GoodLength (m : ℕ) (L : ℝ) := 0<L ∧
  ∀ (a : ℝ) (f : RF), Trig m f → Zeros f (Set.Icc a (a+L)) (2*m+2) → f=0
def lengthCMP (m : ℕ) := sSup {L | GoodLength m L}
theorem length_set (H : Admissible m) (L : ℝ) :
    GoodLength m L ↔ 0<L ∧ L<xi m := by
  rw [←good_iff H]
  simp only [GoodLength,Good,trig_iff,show 2*m+2=2*(m+1) by omega]

theorem trig_cmp (H : Admissible m) : lengthCMP m=xi m := by
  rw [lengthCMP,show {L | GoodLength m L}=Set.Ioo 0 (xi m) from Set.ext (length_set H)]
  exact csSup_Ioo (first m).1.1
end CMP8
