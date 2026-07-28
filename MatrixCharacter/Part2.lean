import MatrixCharacter.Part1

namespace MatrixChar

variable {n : ℕ}
variable (f : Mat n → ℂ)

theorem map_ne_zero_of_isUnit
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    {A : Mat n}
    (hA : IsUnit A) :
    f A ≠ 0 := by
      obtain ⟨u, rfl⟩ := hA
      intro hfu
      have hone : f (1 : Mat n) = 1 :=
        map_one_eq_one f hmul hnonzero
      have hprod := hmul (↑u : Mat n) (↑(u⁻¹) : Mat n)
      have hu : (↑u : Mat n) * (↑(u⁻¹) : Mat n) = 1 := by
        simp
      rw [hu, hone, hfu, zero_mul] at hprod
      exact one_ne_zero hprod
end MatrixChar
