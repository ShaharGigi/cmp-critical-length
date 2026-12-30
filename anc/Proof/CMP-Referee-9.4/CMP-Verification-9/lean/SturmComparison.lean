import BesselODE
open Real Set CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 850000
variable {x y : ℝ}
structure Sol (x y : ℝ) (f d p : ℝ → ℝ) : Prop where
  first : ∀ z ∈ Icc x y, HasDerivAt f (d z) z
  second : ∀ z ∈ Icc x y, HasDerivAt d (-p z*f z) z
variable {f d p g e q : ℝ → ℝ}

theorem Sol.neg (h : Sol x y f d p) : Sol x y (-f) (-d) p := by
  refine ⟨fun z hz => (h.first z hz).neg,fun z hz => ?_⟩
  simpa only [Pi.neg_apply,mul_neg] using (h.second z hz).neg

theorem Sol.cont (h : Sol x y f d p) : ContinuousOn f (Icc x y) :=
  fun z hz => (h.first z hz).continuousAt.continuousWithinAt

theorem orient {s : Set ℝ} (hc : IsPreconnected s) (hs : s.Nonempty)
    (hf : ContinuousOn f s) (hn : ∀ t ∈ s, f t ≠ 0) :
    (∀ t ∈ s, 0 < f t) ∨ (∀ t ∈ s, f t < 0) := by
  obtain ⟨a,ha⟩ := hs
  have no (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) (hu' : f u ≤ 0) (hv' : 0 ≤ f v) : False := by
    obtain ⟨t,ht,h0⟩ := hc.intermediate_value hu hv hf (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨hu',hv'⟩)
    exact hn t ht h0
  rcases lt_or_gt_of_ne (hn _ ha) with h|h
  · exact Or.inr fun t ht => lt_of_not_ge (no a t ha ht h.le)
  exact Or.inl fun t ht => lt_of_not_ge fun hh => no t a ht ha hh h.le

-- Two mean-value steps give opposite signs of the Wronskian.
-- Its derivative forbids that transition.
theorem comparison (hxy : x < y) (hf : Sol x y f d p) (hg : Sol x y g e q)
    (h0 : f x=0) (h1 : f y=0) (fp : ∀ t ∈ Ioo x y, 0 < f t)
    (gp : ∀ t ∈ Icc x y, 0 < g t) (hp : ∀ t ∈ Ioo x y, p t ≤ q t) : False := by
  let w (t : ℝ) := d t*g t-f t*e t
  let r (t : ℝ) := f t/g t
  have dr (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt r (w z/(g z)^2) z :=
    (hf.first z hz).div (hg.first z hz) (gp z hz).ne'
  have dw (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt w ((q z-p z)*f z*g z) z := by
    convert ((hf.second z hz).mul (hg.first z hz)).sub ((hf.first z hz).mul (hg.second z hz)) using 1
    ring
  have rc : ContinuousOn r (Icc x y) := fun z hz => (dr z hz).continuousAt.continuousWithinAt
  have wc : ContinuousOn w (Icc x y) := fun z hz => (dw z hz).continuousAt.continuousWithinAt
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have rz : 0 < r z := div_pos (fp z ⟨hxz,hzy⟩) (gp z ⟨hxz.le,hzy.le⟩)
  have rx : r x=0 := by simp [r,h0]
  have ry : r y=0 := by simp [r,h1]
  have hL : Icc x z ⊆ Icc x y := Icc_subset_Icc le_rfl hzy.le
  have hR : Icc z y ⊆ Icc x y := Icc_subset_Icc hxz.le le_rfl
  obtain ⟨a,ha,hu⟩ := exists_hasDerivAt_eq_slope r (fun t => w t/(g t)^2) hxz
    (rc.mono hL) (fun _ ht => dr _ (hL (Ioo_subset_Icc_self ht)))
  obtain ⟨b,hb,hv⟩ := exists_hasDerivAt_eq_slope r (fun t => w t/(g t)^2) hzy
    (rc.mono hR) (fun _ ht => dr _ (hR (Ioo_subset_Icc_self ht)))
  have hwa : 0 < w a := by
    rw [rx,sub_zero] at hu
    have hh : 0 < w a/(g a)^2 := (div_pos rz (sub_pos.mpr hxz)).trans_eq hu.symm
    exact lt_of_not_ge fun hw => (not_le.mpr hh) (div_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _))
  have hwb : w b < 0 := by
    rw [ry,zero_sub] at hv
    have hh : w b/(g b)^2 < 0 := hv.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos rz) (sub_pos.mpr hzy))
    exact lt_of_not_ge fun hw => (not_le.mpr hh) (div_nonneg hw (sq_nonneg _))
  have hab := ha.2.trans hb.1
  have hsub : Icc a b ⊆ Icc x y := Icc_subset_Icc ha.1.le hb.2.le
  obtain ⟨u,hs,he⟩ := exists_hasDerivAt_eq_slope w (fun t => (q t-p t)*f t*g t) hab
    (wc.mono hsub) (fun _ ht => dw _ (hsub (Ioo_subset_Icc_self ht)))
  have ht : u ∈ Ioo x y := ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩
  have non := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp u ht)) (fp u ht).le)
    (gp u (Ioo_subset_Icc_self ht)).le
  rw [he] at non
  exact (not_le.mpr (div_neg_of_neg_of_pos (sub_neg.mpr (hwb.trans hwa)) (sub_pos.mpr hab))) non

theorem u_sol (n : ℕ) (hx : 0 < x) : Sol x y (U n) (V n) (pot n) :=
  ⟨fun t _ => U_d n t,fun _ hz => V_d n (hx.trans_le hz.1)⟩

theorem sine_sol (r c : ℝ) : Sol x y (fun t => sin (r*t+c))
    (fun t => cos (r*t+c)*r) (fun _ => r^2) := by
  have hv (z : ℝ) : HasDerivAt (fun t => r*t+c) r z := by
    simpa using (((hasDerivAt_id' z).const_mul r).add_const c)
  refine ⟨fun z _ => (hv z).sin, fun z _ => ?_⟩
  convert (hv z).cos.mul_const r using 1
  ring
end CMP7
