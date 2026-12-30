import RowTest
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Module
variable {r s u v n : ℕ} {y : ℝ} {p q : ℂ[X]}

theorem val_low (p : Poly n) : low n p.val := mem_degreeLT.mp p.property
theorem zero_wave : wave 0 0 = 0 := by funext z;simp [wave,term,Pev]

theorem vanish_zero (n : ℕ) (t : ℝ) : vanish n t 0 := by
  intro j _
  have h (k : ℕ) : iteratedDeriv k (0:Fn)=0 := by
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (hasDerivAt_const x (0:ℂ)).deriv
  rw [h];rfl

theorem base_bijective (hy : 0<y)
    (A B : (Idx r s → ℂ) →ₗ[ℂ] Poly (r+s))
    (h : ∀ c, clearJet r s y (transform (dens y c))=wave (A c).val (B c).val) :
    Function.Bijective A := by
  have hinj : Function.Injective A := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    have he := h c
    rw [hc,Submodule.coe_zero] at he
    have hb : both r s y (wave 0 (B c).val) := he ▸
      has_base hy.ne' (t_smooth (dens_cont c))
    have hz : both r s y (wave 0 0) := by
      rw [zero_wave];exact ⟨vanish_zero _ _,vanish_zero _ _⟩
    have hq := unique_wave hy.ne' (val_low _) (low_zero _) hb hz
    apply test_apply (gram_test (Equiv.refl _) (even_det r s hy)) hy.ne' c
    rw [he,hq,zero_wave]
    exact ⟨vanish_zero _ _,vanish_zero _ _⟩
  let e := degreeLTEquiv ℂ (r+s)
  letI : FiniteDimensional ℂ (Poly (r+s)) := e.symm.finiteDimensional
  refine ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [e.finrank_eq,finrank_pi,finrank_pi]
  simp [Idx]

theorem hermite_image (hy : 0<y) (hp : low (r+s) p) (hq : low (r+s) q)
    (hb : both r s y (wave p q)) :
    ∃ c : Idx r s → ℂ, clearJet r s y (transform (dens y c))=wave p q := by
  obtain ⟨A,B,h⟩ := combo_rep y r s
  obtain ⟨c,hc⟩ := (base_bijective hy A B h).2 ⟨p,mem_degreeLT.mpr hp⟩
  have he := h c
  rw [hc] at he
  change clearJet r s y (transform (dens y c))=wave p (B c).val at he
  have hh : both r s y (wave p (B c).val) := by
    rw [←he];exact has_base hy.ne' (t_smooth (dens_cont c))
  exact ⟨c,he.trans (congrArg (wave p) (unique_wave hy.ne' (val_low _) hq hh hb))⟩

def Free (n L R : ℕ) (y : ℝ) : Prop :=
  ∀ p q, low n p → low n q → both L R y (wave p q) → p=0 ∧ q=0

theorem hermite_of_test (hy : 0<y) (H : Test r s u v y) :
    Free (r+s) (r+u) (s+v) y := by
  intro p q hp hq h
  have h0 : both r s y (wave p q) :=
    ⟨fun i hi => h.1 i (by omega),fun i hi => h.2 i (by omega)⟩
  obtain ⟨c,hc⟩ := hermite_image hy hp hq h0
  rw [←hc] at h
  have hz := test_apply H hy.ne' c h
  obtain ⟨A,B,hAB⟩ := combo_rep y r s
  have hE := (hAB c).symm.trans hc
  rw [hz,map_zero,map_zero,Submodule.coe_zero,zero_wave] at hE
  have hp0 : p=0 := by
    have hg (t : ℝ) : Pev p t+kernel (-2) t*Pev q t=0 := by
      have hh := congrFun hE.symm t
      simp only [wave,Pi.add_apply,term,Pi.zero_apply] at hh
      apply mul_left_cancel₀ (show kernel 1 t ≠ 0 from exp_ne_zero _)
      have hmul : kernel 1 t*kernel (-2) t=kernel (-1) t := by
        rw [kernel,kernel,kernel,←exp_add]
        push_cast;congr 1;ring
      rw [mul_add,←mul_assoc,hmul,mul_zero,hh]
    exact (separate (by norm_num : (-2:ℝ) ≠ 0) p q (fun t _ => hg t)).1
  subst p
  exact ⟨rfl,unique_wave hy.ne' hq (low_zero _) h0 (by
    rw [zero_wave];exact ⟨vanish_zero _ _,vanish_zero _ _⟩)⟩

theorem even_free (r s : ℕ) (hy : 0<y) : Free (r+s) (2*r) (2*s) y := by
  rw [two_mul,two_mul]
  exact hermite_of_test hy (gram_test (Equiv.refl _) (even_det r s hy))

theorem mixed_free {a b m : ℕ} (hm : 161 ≤ m ∨ b=1) (hb : 1 ≤ b)
    (hs : a+b=m) (hab : b ≤ a) (hy : 0<y) (hl : y ≤ xi m) :
    Free (m+1) (2*a+1) (2*b+1) y := by
  have h := hermite_of_test hy (gram_test (rowOrder a b) (mixed_det hm hb hs hab hy hl))
  convert h using 1 <;> omega

theorem mixed_all (H : SmallOrders) {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a)
    (hy : 0<y) (hl : y ≤ xi (a+b)) :
    Free (a+b+1) (2*a+1) (2*b+1) y := by
  have h := hermite_of_test hy (gram_test (rowOrder a b) (all_mixed_of_small H hb hab hy hl))
  convert h using 1 <;> omega
end CMP8
