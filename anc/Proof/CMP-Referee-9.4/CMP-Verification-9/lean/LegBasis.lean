import LegNorm
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.l2Space
open Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 1100000

attribute [local instance] Measure.Subtype.measureSpace
abbrev seg := Set.Icc (-1:ℝ) 1
abbrev Space := ↥(Lp ℂ 2 (volume : Measure ↥seg))
instance segFin : IsFiniteMeasure (volume : Measure ↥seg) := by
  constructor;rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; exact measure_Icc_lt_top
def lift2 : C(↥seg,ℂ) →L[ℂ] Space := ContinuousMap.toLp 2 volume ℂ
def cut (q : ℝ → ℂ) (h : Continuous q) : C(↥seg,ℂ) := ⟨fun x => q x,h.comp continuous_subtype_val⟩
def leg (n : ℕ) := cut (P n) (contP n)
def sc (n : ℕ) : ℂ := ↑(Real.sqrt ((2*(n:ℝ)+1)/2))
def unitP (n : ℕ) := sc n • lift2 (leg n)

theorem sc_sq (n : ℕ) : sc n ^ 2=(2*(n:ℂ)+1)/2 := by
  rw [sc,←ofReal_pow,Real.sq_sqrt (by positivity)];push_cast;rfl

theorem ip {q r : ℝ → ℂ} (hq : Continuous q) (hr : Continuous r) :
    ⟪lift2 (cut q hq), lift2 (cut r hr)⟫ =
      ∫ u in (-1:ℝ)..1, r u * conj (q u) := by
  rw [lift2,MeasureTheory.ContinuousMap.inner_toLp,integral_of_le (by norm_num),
    ←integral_Icc_eq_integral_Ioc,←integral_subtype measurableSet_Icc]
  rfl

theorem ip_leg {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) :
    ⟪lift2 (leg n),lift2 (cut q hq)⟫=moment n q := by
  rw [leg,ip,moment];simp_rw [realP,mul_comm (q _)]

theorem ip_unit {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) :
    ⟪unitP n,lift2 (cut q hq)⟫=sc n*moment n q := by
  rw [unitP,inner_smul_left,ip_leg,sc,conj_ofReal]

theorem unit_orth : Orthonormal ℂ unitP := by
  have h (n m : ℕ) : ⟪unitP n,unitP m⟫=sc m*(sc n*moment n (P m)) := by
    change ⟪unitP n,sc m • lift2 (cut (P m) (contP m))⟫=_
    rw [inner_smul_right,ip_unit]
  rw [orthonormal_iff_ite]
  intro n m
  split
  · rename_i he;subst m
    rw [h,←mul_assoc,←sq,sc_sq,div_mul_eq_mul_div,normP];norm_num
  · rename_i hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · rw [←inner_conj_symm,h,off_diag _ _ hl,mul_zero,mul_zero,map_zero]
    rw [h,off_diag _ _ hl,mul_zero,mul_zero]
end CMP6.Fourier
