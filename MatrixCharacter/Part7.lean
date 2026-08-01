import MatrixCharacter.Part6

namespace MatrixChar

variable {n : ℕ}

theorem scalarCharacter_zero
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hnotone : ∃ X : Mat n, f X ≠ 1)
    (hn : 0 < n) :
    scalarCharacter f hn 0 = 0 := by
  rw [scalarCharacter]
  apply map_eq_zero_of_not_isUnit f hmul hnonzero hnotone
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [coordinateDiagonal, Matrix.det_diagonal,
    Finset.prod_update_of_mem]

/-- Part (7), in the same existential form as the paper exercise:
`f` is a multiplicative scalar function evaluated at the determinant. -/
theorem exists_scalarCharacter_map_eq_det
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hnotone : ∃ X : Mat n, f X ≠ 1)
    (hn : 0 < n) :
    ∃ g : ℂ → ℂ,
      g 0 = 0 ∧
      (∀ a b : ℂ, g (a * b) = g a * g b) ∧
      ∀ A : Mat n, f A = g A.det := by
  refine ⟨scalarCharacter f hn, ?_, ?_, ?_⟩
  · exact scalarCharacter_zero f hmul hnonzero hnotone hn
  · exact scalarCharacter_mul f hmul hn
  · exact map_eq_scalarCharacter_det f hmul hnonzero hn

/-- The explicit final formula. -/
theorem final_formula
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) (A : Mat n) :
    f A = scalarCharacter f hn A.det :=
  map_eq_scalarCharacter_det f hmul hnonzero hn A

end MatrixChar
