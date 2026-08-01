import MatrixCharacter.RankBlock
namespace MatrixChar

variable {n : ℕ}
variable (f : Mat n → ℂ)

theorem map_pow
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (A : Mat n) :
    ∀ k : ℕ, f (A ^ k) = (f A) ^ k := by
      intro k
      induction k with
      | zero =>
        simpa using map_one_eq_one f hmul hnonzero
      | succ k ih =>
        rw [pow_succ, hmul, ih, pow_succ]

theorem map_eq_zero_of_isNilpotent
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hnotone : ∃ X : Mat n, f X ≠ 1)
    {A : Mat n}
    (hA : IsNilpotent A) :
    f A = 0 := by
      obtain ⟨k, hk⟩ := hA
      have hpowzero : (f A) ^ k = 0 := by
        rw [← map_pow f hmul hnonzero A k, hk]
        exact map_zero_eq_zero f hmul hnotone
      exact eq_zero_of_pow_eq_zero hpowzero

theorem map_eq_zero_of_unit_sandwich
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    {V A U : Mat n}
    (hV : IsUnit V)
    (hU : IsUnit U)
    (hVAU : f (V * A * U) = 0) :
    f A = 0 := by
  have hfV : f V ≠ 0 :=
    map_ne_zero_of_isUnit f hmul hnonzero hV
  have hfU : f U ≠ 0 :=
    map_ne_zero_of_isUnit f hmul hnonzero hU
  have h := hmul (V * A) U
  rw [hVAU, hmul V A] at h
  have hleft : f V * f A = 0 :=
    (mul_eq_zero.mp h.symm).resolve_right hfU
  exact (mul_eq_zero.mp hleft).resolve_left hfV

theorem map_eq_zero_of_unit_sandwich_eq_nilpotent_mul
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hnotone : ∃ X : Mat n, f X ≠ 1)
    {A V U N T : Mat n}
    (hV : IsUnit V)
    (hU : IsUnit U)
    (hN : IsNilpotent N)
    (hfactor : V * A * U = N * T) :
    f A = 0 := by
  apply map_eq_zero_of_unit_sandwich f hmul hnonzero hV hU
  rw [hfactor, hmul]
  rw [map_eq_zero_of_isNilpotent f hmul hnonzero hnotone hN]
  simp

-- 下面是由codex生成的代码（RankBlock.lean难度较大，先不学习）

theorem map_eq_zero_of_not_isUnit
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hnotone : ∃ X : Mat n, f X ≠ 1)
    {A : Mat n}
    (hA : ¬ IsUnit A) :
    f A = 0 := by
  obtain ⟨V, U, e, hV, hU, hnormal⟩ :=
    Matrix.exists_rank_normal_form A
  let E : Mat n :=
    (Matrix.fromBlocks
      (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ)
      0 0 0).submatrix e e
  have hE : V * A * U = E := by
    simpa [E] using hnormal
  have hEnotunit : ¬ IsUnit E := by
    intro hEunit
    apply hA
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdetA
    have hdetE : E.det ≠ 0 :=
      isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det E).mp hEunit)
    apply hdetE
    rw [← hE, Matrix.det_mul, Matrix.det_mul, hdetA]
    simp
  have hcorank : 0 < Fintype.card (Fin n) - A.rank := by
    by_contra h
    have hz : Fintype.card (Fin n) - A.rank = 0 :=
      Nat.eq_zero_of_not_pos h
    haveI : IsEmpty (Fin (Fintype.card (Fin n) - A.rank)) :=
      Fintype.card_eq_zero_iff.mp (by simpa using hz)
    have hblock :
        (Matrix.fromBlocks
          (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ)
          0 0 0 :
          Matrix
            (Fin A.rank ⊕ Fin (Fintype.card (Fin n) - A.rank))
            (Fin A.rank ⊕ Fin (Fintype.card (Fin n) - A.rank)) ℂ) = 1 := by
      ext i j
      rcases i with i | i
      · rcases j with j | j
        · simp [Matrix.one_apply]
        · exact isEmptyElim j
      · exact isEmptyElim i
    apply hEnotunit
    have hEone : E = 1 := by
      dsimp [E]
      rw [hblock, Matrix.submatrix_one_equiv]
    rw [hEone]
    exact isUnit_one
  obtain ⟨N, T, hN, hfactor⟩ :=
    rankBlock_exists_nilpotent_factor_fintype hcorank e
  exact map_eq_zero_of_unit_sandwich_eq_nilpotent_mul
    f hmul hnonzero hnotone hV hU hN
    (hE.trans hfactor)

end MatrixChar
