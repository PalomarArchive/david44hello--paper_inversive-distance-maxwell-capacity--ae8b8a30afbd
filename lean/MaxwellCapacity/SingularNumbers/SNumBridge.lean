/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.SingularNumbers.SNumRules
public import MaxwellCapacity.TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-! Singular numbers as approximation numbers of Tau Ceti: coercive subspaces and determinants. -/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace MaxwellCapacity

section
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem snum_eq_singularValue (T : E →L[𝕜] F) (n : ℕ) : snum T n = (T.singularValue n : ℝ) := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have h0 : (0 : ℝ) ≤ snum T n := snum_nonneg T n
    have h1 : T.singularValue n < (⟨snum T n, h0⟩ : ℝ≥0) := by exact_mod_cast h
    obtain ⟨R, hR, hlt⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt h1
    have h2 : ‖T - R‖ < snum T n := by exact_mod_cast hlt
    exact absurd (snum_le_of_rank T R n hR) (not_le.mpr h2)
  · unfold snum
    refine le_csInf ⟨_, 0, by simp, rfl⟩ ?_
    rintro c ⟨R, hR, rfl⟩
    exact_mod_cast T.singularValue_le_nnnorm_sub hR

/-- Below the `n`-th singular number the operator is coercive on a space of dimension `n + 1`. -/
theorem exists_subspace_of_lt_snum [CompleteSpace E] (T : E →L[𝕜] F) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (h : r < snum T n) :
    ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = n + 1 ∧ ∀ x ∈ V, r * ‖x‖ ≤ ‖T x‖ := by
  rw [snum_eq_singularValue] at h
  obtain ⟨s, hs, v, hv, hc⟩ := TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E) (F := F) T n hr h
  refine ⟨Submodule.span 𝕜 (Set.range v), FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v), ?_, ?_⟩
  · rw [finrank_span_eq_card hv, Fintype.card_fin]
  · intro x hx
    exact (mul_le_mul_of_nonneg_right hs.le (norm_nonneg x)).trans (hc x hx)

/-- Every determinant of `T` between orthonormal frames is at most the product of the singular numbers. -/
theorem norm_det_frameMatrix_le_prod [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) {n : ℕ} {u : Fin n → F}
    {v : Fin n → E} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    ‖(frameMatrix T u v).det‖ ≤ ∏ j ∈ Finset.range n, snum T j := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  have hfu : Orthonormal 𝕜 ((b.toBasis.constr 𝕜 u : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] F) ∘ b.toBasis) := by
    have : ((b.toBasis.constr 𝕜 u : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] F) ∘ b.toBasis) = u := by
      funext i; simp
    rwa [this]
  have hfv : Orthonormal 𝕜 ((b.toBasis.constr 𝕜 v : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] E) ∘ b.toBasis) := by
    have : ((b.toBasis.constr 𝕜 v : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] E) ∘ b.toBasis) = v := by
      funext i; simp
    rwa [this]
  have hb : Orthonormal 𝕜 b.toBasis := by simp
  let U : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] F := (b.toBasis.constr 𝕜 u).isometryOfOrthonormal hb hfu
  let V : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] E := (b.toBasis.constr 𝕜 v).isometryOfOrthonormal hb hfv
  have hU : ∀ i, U (b i) = u i := fun i => by
    have := b.toBasis.constr_basis 𝕜 u i
    simpa [U] using this
  have hV : ∀ i, V (b i) = v i := fun i => by
    have := b.toBasis.constr_basis 𝕜 v i
    simpa [V] using this
  let A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    ContinuousLinearMap.adjoint U.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap
  have hmat : (A : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)).toMatrix b.toBasis b.toBasis =
      frameMatrix T u v := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (A (b.toBasis j)) i = ⟪u i, T (v j)⟫_𝕜
    rw [b.repr_apply_apply]
    change ⟪b i, ContinuousLinearMap.adjoint U.toContinuousLinearMap (T (V (b.toBasis j)))⟫_𝕜 = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : V (b.toBasis j) = v j := by simpa using hV j
    have h2 : U.toContinuousLinearMap (b i) = u i := hU i
    rw [h1, h2]
  have hdet : ‖(frameMatrix T u v).det‖ = ∏ j ∈ Finset.range n, snum A j := by
    rw [← hmat, ← LinearMap.normDet_eq_norm_det_toMatrix, LinearMap.normDet_eq_prod_singularValues]
    have : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
    rw [this]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [snum_eq_singularValue, ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
  have h1 : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
  have h2 : ‖V.toContinuousLinearMap‖ ≤ 1 := V.norm_toContinuousLinearMap_le
  have key : ∀ j, snum A j ≤ snum T j := fun j =>
    calc snum A j ≤ ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ * snum T j * ‖V.toContinuousLinearMap‖ :=
          snum_comp_comp_le _ _ _ _
      _ ≤ 1 * snum T j * 1 := by
          have h0 := snum_nonneg T j
          gcongr
      _ = snum T j := by ring
  exact hdet.trans_le (Finset.prod_le_prod₀ (fun j _ => snum_nonneg A j) fun j _ => key j)

end

end MaxwellCapacity
