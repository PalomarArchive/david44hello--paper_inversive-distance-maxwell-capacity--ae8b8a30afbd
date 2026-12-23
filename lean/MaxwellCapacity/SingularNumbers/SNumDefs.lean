/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MaxwellCapacity.Defs

/-! Matrices and determinants of an operator between finite families. The singular numbers `snum` are in `MaxwellCapacity.Defs`. -/

@[expose] public section

open scoped InnerProductSpace

namespace MaxwellCapacity

/-- The matrix of `T` between two finite families. -/
noncomputable def frameMatrix {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →L[𝕜] F) {n : ℕ} (u : Fin n → F) (v : Fin n → E) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j => ⟪u i, T (v j)⟫_𝕜

/-- The largest modulus of an `n × n` determinant of `T` between orthonormal frames. -/
noncomputable def frameDet {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ (v : Fin n → E) (u : Fin n → F), Orthonormal 𝕜 v ∧ Orthonormal 𝕜 u ∧
    c = ‖(frameMatrix T u v).det‖}

end MaxwellCapacity
