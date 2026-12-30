import FactorJets
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

def low (n : ℕ) (p : ℂ[X]) : Prop := p.degree < (n:WithBot ℕ)
def term (a : ℝ) (p : ℂ[X]) (t : ℝ) := kernel a t * Pev p t
def wave (p q : ℂ[X]) := term 1 p + term (-1) q
variable {p q : ℂ[X]} {r s n : ℕ} {y : ℝ} {f g : Fn}

theorem low_zero (n : ℕ) : low n 0 := by rw [low,degree_zero]; exact WithBot.bot_lt_coe _
theorem low_end (h : low 0 p) : p=0 := by
  ext i
  exact ((degree_lt_iff_coeff_zero p 0).mp h i (Nat.zero_le _)).trans (coeff_zero _).symm

theorem low_le (h : low (n+1) p) : p.degree ≤ n := by
  apply (degree_le_iff_coeff_zero p n).mpr
  intro i hi
  exact (degree_lt_iff_coeff_zero p _).mp h i (WithBot.coe_lt_coe.mp hi)

theorem low_deriv (h : low (n+1) p) : low n (derivative p) := by
  by_cases he : p=0
  · rw [he,map_zero];exact low_zero _
  exact (degree_derivative_lt he).trans_le (low_le h)

theorem low_div (a : ℝ) (h : low (n+1) ((X-C (a:ℂ))*p)) : low n p := by
  unfold low at *
  rw [degree_mul,degree_X_sub_C,Nat.cast_add,Nat.cast_one,add_comm (n:WithBot ℕ)] at h
  exact (WithBot.add_lt_add_iff_left (by simp : (1:WithBot ℕ) ≠ ⊥)).mp h

theorem smooth_pev (p : ℂ[X]) : ContDiff ℝ ∞ (Pev p) := by
  unfold Pev
  induction p using Polynomial.induction_on' with
  | add p q h g =>
    simpa only [eval_add] using h.add g
  | monomial n a =>
    simp only [eval_monomial]
    exact contDiff_const.mul (ofRealCLM.contDiff.pow n)

theorem smooth_term (a : ℝ) (p : ℂ[X]) : ContDiff ℝ ∞ (term a p) :=
  (contDiff_const.mul ofRealCLM.contDiff).cexp.mul (smooth_pev p)

theorem term_div (a t : ℝ) (h : term a p t=0) : ∃ q : ℂ[X], p=(X-C (t:ℂ))*q := by
  exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp h).resolve_left (exp_ne_zero _))

theorem peel (a t : ℝ) (p : ℂ[X]) :
    term a ((X-C (t:ℂ))*p)=lin t (term a p) := by
  funext z
  simp only [term,Pev,eval_mul,eval_sub,eval_X,eval_C,lin]
  ring

theorem one_phase (a t : ℝ) (h : low n p) (hv : vanish n t (term a p)) : p=0 := by
  induction n generalizing p with
  | zero => exact low_end h
  | succ n ih =>
    obtain ⟨q,rfl⟩ := term_div a t (by simpa using hv 0 (Nat.zero_lt_succ n) : term a p t = 0)
    rw [peel,cancel_lin (smooth_term _ _),if_pos rfl] at hv
    rw [ih (low_div t h) hv,mul_zero]

theorem lone (hy : y ≠ 0) (a : ℝ) (h : low (r+s) p) (hv : both r s y (term a p)) : p=0 := by
  induction r generalizing p with
  | zero => rw [zero_add] at h;exact one_phase a y h hv.2
  | succ r ih =>
    obtain ⟨q,rfl⟩ := term_div a 0 (by simpa using hv.1 0 (Nat.zero_lt_succ r) : term a p 0 = 0)
    rw [Nat.succ_add] at h
    rw [both,peel,cancel_lin (smooth_term _ _),cancel_lin (smooth_term _ _),
      if_pos rfl,if_neg hy] at hv
    rw [ih (low_div 0 h) hv,mul_zero]

theorem both_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : both r s y f) (k : both r s y g) : both r s y (f-g) := by
  have u (i : ℕ) (t : ℝ) := iteratedDeriv_sub (x:=t) (hf.of_le (ltInf i).le).contDiffAt
    (hg.of_le (ltInf i).le).contDiffAt
  exact ⟨fun i hi => by rw [u,h.1 i hi,k.1 i hi,sub_zero],
    fun i hi => by rw [u,h.2 i hi,k.2 i hi,sub_zero]⟩

theorem wave_smooth (p q : ℂ[X]) : ContDiff ℝ ∞ (wave p q) :=
  (smooth_term _ _).add (smooth_term _ _)

-- Among functions with the base jets, the positive-frequency polynomial determines both.
theorem unique_wave (hy : y ≠ 0) {q' : ℂ[X]} (hq : low (r+s) q) (hq' : low (r+s) q')
    (h : both r s y (wave p q)) (h' : both r s y (wave p q')) : q=q' := by
  have H := both_sub (wave_smooth _ _) (wave_smooth _ _) h h'
  rw [show wave p q-wave p q'=term (-1) (q-q') by
    funext z;simp only [Pi.sub_apply,Pi.add_apply,wave,term,Pev,eval_sub];ring] at H
  exact sub_eq_zero.mp (lone hy (-1) (lt_of_le_of_lt (degree_sub_le q q') (max_lt hq hq')) H)
end CMP8
