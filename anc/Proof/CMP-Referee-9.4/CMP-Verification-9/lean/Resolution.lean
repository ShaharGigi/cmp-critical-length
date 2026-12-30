import Jacobi
open Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 650000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℕ}

abbrev Roots (a : ℕ) := { t : ℝ // t ≠ 0 ∧ sph t a = 0 }
namespace Jacobi
variable (A : Jacobi a H)

def V (t : Roots a) : H := ((t:ℝ)*sph t (a+1))⁻¹ • wave A.e a t

theorem V_norm (t : Roots a) : ‖A.V t‖ = 1 := by
  have hn := adjacent _ t.property.1 a t.property.2
  have ht := t.property.1
  have hw : ‖wave A.e a t‖=|(t:ℝ)*sph t (a+1)| := by
    rw [←Real.sqrt_sq (norm_nonneg _),wave_norm,zero_norm a _ t.property.2,
      ←mul_pow,Real.sqrt_sq_eq_abs]
  rw [V,norm_smul,hw,norm_inv,Real.norm_eq_abs,inv_mul_cancel₀ (abs_ne_zero.mpr (mul_ne_zero ht hn))]

theorem V_entry (t : Roots a) : ⟪A.e 0,A.V t⟫=W a/(t:ℝ) := by
  have hn := adjacent _ t.property.1 a t.property.2
  have ht := t.property.1
  rw [V,real_inner_smul_right,wave_entry,component,Nat.add_zero]
  field_simp
  ring

theorem eigen (t : Roots a) : A.J (A.V t)=(t:ℝ)⁻¹ • A.V t := by
  have h := A.forced t
  rw [apply_L,t.property.2,mul_zero,zero_div,zero_smul,sub_eq_zero] at h
  have hh := congrArg (fun u : H => (t:ℝ)⁻¹ • u) h
  dsimp only at hh
  rw [inv_smul_smul₀ t.property.1] at hh
  rw [V,map_smul,←hh,smul_comm]

theorem orth : Orthonormal ℝ A.V := by
  refine ⟨A.V_norm,?_⟩
  intro t u htu
  have he := A.sym (A.V t) (A.V u)
  rw [eigen,eigen,real_inner_smul_left,real_inner_smul_right] at he
  have hd : (t:ℝ)⁻¹ ≠ (u:ℝ)⁻¹ := fun h => htu (Subtype.ext (inv_injective h))
  exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] :
    ((t:ℝ)⁻¹-(u:ℝ)⁻¹)*⟪A.V t,A.V u⟫=0)).resolve_left (sub_ne_zero.mpr hd)

theorem same_mode (t : Roots a) (u : H) (hu : A.J u=(t:ℝ)⁻¹ • u) :
    ∃ r : ℝ, u=r • A.V t := by
  let r := ⟪A.e 0,u⟫ / ⟪A.e 0,A.V t⟫
  have hp : ⟪A.e 0,A.V t⟫ ≠ 0 := by rw [V_entry];exact div_ne_zero (wp _).ne' t.property.1
  refine ⟨r,sub_eq_zero.mp (A.cyclic _ (t:ℝ)⁻¹ ?_ ?_)⟩
  · rw [map_sub,map_smul,hu,eigen,smul_sub,smul_comm r]
  rw [inner_sub_right,real_inner_smul_right,show r*⟪A.e 0,A.V t⟫=⟪A.e 0,u⟫ from
    div_mul_cancel₀ _ hp,sub_self]

theorem complete (hc : IsCompactOperator A.J) :
    (Submodule.span ℝ (Set.range A.V))ᗮ = ⊥ := by
  let K := Submodule.span ℝ (Set.range A.V)
  have stable (u : H) (hu : u ∈ Kᗮ) : A.J u ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro v hv
    rw [←A.sym]
    apply (K.mem_orthogonal u).mp hu
    have hk : K ≤ K.comap A.J.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      change A.J (A.V t) ∈ K
      rw [eigen]
      exact K.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    exact hk hv
  apply eq_bot_iff.mpr
  intro w hw
  change w=0
  by_contra h
  obtain ⟨v,hv,hne,r,hr,he⟩ := mode A.J hc A.sym Kᗮ K.isClosed_orthogonal
    stable w hw (fun h0 => h (A.trivial_kernel w h0))
  let t : Roots a := ⟨r⁻¹,inv_ne_zero hr,A.pole_of_mode v hne r hr he⟩
  have ht : (t:ℝ)⁻¹=r := inv_inv r
  obtain ⟨c,hc'⟩ := A.same_mode t v (by rw [ht];exact he)
  have hK : v ∈ K := by
    rw [hc']
    exact K.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  exact hne (inner_self_eq_zero.mp ((K.mem_orthogonal v).mp hv v hK))

theorem parseval [CompleteSpace H] (hc : IsCompactOperator A.J) (u v : H) :
    HasSum (fun t : Roots a => ⟪u,A.V t⟫*⟪A.V t,v⟫) ⟪u,v⟫ := by
  have h := (HilbertBasis.mkOfOrthogonalEqBot A.orth (A.complete hc)).hasSum_inner_mul_inner u v
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  exact h

theorem mass_sum [CompleteSpace H] (hc : IsCompactOperator A.J) :
    HasSum (fun t : Roots a => D a/(t:ℝ)^2) 1 := by
  have h := A.parseval hc (A.e 0) (A.e 0)
  simp_rw [real_inner_comm (A.e 0) (A.V _),V_entry,←sq,div_pow,ws] at h
  rw [real_inner_self_eq_norm_sq,A.e.orthonormal.1,one_pow] at h
  exact h
end Jacobi
end CMP6
