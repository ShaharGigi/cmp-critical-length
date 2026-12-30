import Products
open Finset Real
noncomputable section
namespace Audit
set_option maxHeartbeats 1800000

def a₃ (b : ℕ) := g b^3/(1-sig b)
def a₂ (b : ℕ) := sig b*g b^2/(1-sig b)
def mirror (b : ℕ) := 22*g b/7*(sig b/(1-sig b))^2
def potential (a c x : ℝ) :=
  a*(1/x^3+1/(2*x^2))+c*(1/x^2+1/x)

theorem telescope (a c x : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 < x) :
    a/x^3+c/x^2 ≤ potential a c x - potential a c (x+1) := by
  have he : potential a c x - potential a c (x+1) - (a/x^3+c/x^2) =
      a*(3*x+1)/(2*x^2*(x+1)^3)+c/(x*(x+1)^2) := by
    unfold potential;field_simp;ring
  rw [←sub_nonneg,he]
  positivity

theorem series (a c r : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 < r)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (cap : ∀ j, f j ≤ a/(r+j)^3+c/(r+j)^2) :
    Summable f ∧ (∑' j, f j) ≤ potential a c r := by
  have partials (n : ℕ) : ∑ j ∈ range n, f j ≤ potential a c r := by
    let v (j : ℕ) := potential a c (r+j)
    have hv : 0 ≤ v n := by unfold v potential;positivity
    have he : v 0 = potential a c r := by simp [v]
    calc
      _ ≤ ∑ j ∈ range n, (v j-v (j+1)) := by
        apply sum_le_sum
        intro j _
        unfold v
        rw [Nat.cast_succ,←add_assoc]
        exact (cap j).trans (telescope _ _ _ ha hc (by positivity))
      _ ≤ _ := by rw [sum_range_sub',he];linarith
  have hs := summable_of_sum_range_le hf partials
  exact ⟨hs,hs.tsum_le_of_sum_range_le partials⟩

theorem S_dominates (b : ℕ) (hb : 2 ≤ b) : S₀ b ≤ S b := by
  unfold S
  split
  · exact le_rfl
  rename_i hbig
  have hl : 0 < l b := by unfold l; omega
  have hg := gp hb
  have hu : g b/(l b:ℝ) ≤ 17/15 := by
    rw [div_le_iff₀ (by positivity),g_eq]
    linarith [lmin b]
  have hy : 0 ≤ g b/(l b:ℝ) := by positivity
  have h₂ := pow_le_pow_left₀ hy hu 2
  have h₃ := pow_le_pow_left₀ hy hu 3
  have he : S₀ b = 2*(g b/(l b:ℝ))^3+(g b/(l b:ℝ))^2+
      g b*((g b/(l b:ℝ))^2+g b/(l b:ℝ)+22/7) := by
    rw [S₀,sig,if_neg hbig]
    field_simp
    ring
  rw [he]
  have hw := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ hu) (le_refl (22/7:ℝ))) hg.le
  have hb' : (11:ℝ) ≤ b := by exact_mod_cast (show 11 ≤ b by omega)
  linarith [g_eq b]

theorem mass (b : ℕ) (hb : 2 ≤ b) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (cap : ∀ i, f i ≤ a₃ b/((l b:ℝ)+i)^3+a₂ b/((l b:ℝ)+i)^2)
    (m : ℝ) (hm : m ≤ mirror b) :
    Summable f ∧ (∑' i, f i)+m ≤ S b := by
  have hg := gp hb
  have hs := sigbounds b
  have hd : 0 < 1-sig b := by linarith [hs.2]
  have hl : 0 < l b := by unfold l;omega
  have hz := hs.1
  have hq := series (a₃ b) (a₂ b) (l b) (by unfold a₃;positivity) (by unfold a₂;positivity)
    (by positivity) f hf cap
  exact ⟨hq.1,(add_le_add hq.2 hm).trans (S_dominates b hb)⟩

-- Normalized positive-root mass at x+Δ, assuming x/t₁ and D/t₁ are bounded.
theorem root_mass (b : ℕ)  (x D t δ r : ℝ)
    (hd : 0 < D) (ht : 0 < t) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : D ≤ sig b*x) (he : t=x-D) (hh : D*r ≤ g b*δ) :
    (x/δ^3+1/δ^2)*(D^3/t) ≤ a₃ b/r^3+a₂ b/r^2 := by
  have hs := sigbounds b
  have hu : 0 < 1-sig b := by linarith [hs.2]
  have hw : x/t ≤ 1/(1-sig b) := by rw [div_le_div_iff₀ ht hu];linarith
  have hv : D/t ≤ sig b/(1-sig b) := by rw [div_le_div_iff₀ ht hu,he];linarith
  have hz : D/δ ≤ g b/r := by rw [div_le_div_iff₀ hδ hr]; exact hh
  have hm := hs.1
  calc
    _ = (x/t)*(D/δ)^3+(D/t)*(D/δ)^2 := by field_simp;ring
    _ ≤ 1/(1-sig b)*(g b/r)^3+sig b/(1-sig b)*(g b/r)^2 :=
      add_le_add (mul_le_mul hw (pow_le_pow_left₀ (by positivity) hz 3) (by positivity) (by positivity))
        (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hz 2) (by positivity) (by positivity))
    _ = _ := by unfold a₃ a₂;field_simp
end Audit
