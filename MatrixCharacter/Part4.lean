import MatrixCharacter.Part3

namespace MatrixChar

open Submodule

variable {n : ℕ}

/-- Part (4): two nonzero subspaces can be made to meet nontrivially by an
automorphism of the ambient vector space.  The assumptions that the subspaces
are proper are included to match the exercise, although nonzeroness alone is
enough for this conclusion. -/
theorem exists_linearEquiv_image_inf_ne_bot
    (V₁ V₂ : Submodule ℂ (Fin n → ℂ))
    (hV₁0 : V₁ ≠ ⊥) (_hV₁top : V₁ ≠ ⊤)
    (hV₂0 : V₂ ≠ ⊥) (_hV₂top : V₂ ≠ ⊤) :
    ∃ φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      V₁.map φ.toLinearMap ⊓ V₂ ≠ ⊥ := by
  obtain ⟨x, hxV₁, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₁0
  obtain ⟨y, hyV₂, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₂0
  obtain ⟨φ, hφ⟩ :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq
      (R := ℂ) (V := Fin n → ℂ) hx0 hy0
  refine ⟨φ.toLinearEquiv, ?_⟩
  rw [Submodule.ne_bot_iff]
  refine ⟨y, ?_, hy0⟩
  constructor
  · exact ⟨x, hxV₁, hφ⟩
  · exact hyV₂

end MatrixChar
