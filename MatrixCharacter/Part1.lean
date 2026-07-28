import MatrixCharacter.Def

namespace MatrixChar

variable {n : ℕ}
variable (f : Mat n → ℂ)

/-- If a multiplicative map is nonzero, it maps the identity matrix to `1`. -/
theorem map_one_eq_one
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ A : Mat n, f A ≠ 0) :
    f (1 : Mat n) = 1 := by
  obtain ⟨A, hA⟩ := hnonzero
  have h := hmul A (1 : Mat n)
  simp only [Matrix.mul_one] at h
  apply mul_left_cancel₀ hA
  calc
    f A * f (1 : Mat n) = f A := h.symm
    _ = f A * 1 := (mul_one _).symm

/-- A multiplicative map which is not constantly `1` maps the zero matrix to `0`. -/
theorem map_zero_eq_zero
    (hmul : IsMultiplicative f)
    (hnotone : ∃ A : Mat n, f A ≠ 1) :
    f (0 : Mat n) = 0 := by
  obtain ⟨A, hA⟩ := hnotone
  by_contra h0
  apply hA
  have h := hmul (0 : Mat n) A
  simp only [Matrix.zero_mul] at h
  apply mul_left_cancel₀ h0
  calc
    f (0 : Mat n) * f A = f (0 : Mat n) := h.symm
    _ = f (0 : Mat n) * 1 := (mul_one _).symm

end MatrixChar
