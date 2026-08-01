import MatrixCharacter.Part5

namespace MatrixChar

open Matrix
open scoped BigOperators

variable {n : ℕ}

lemma scale_transvection
    (i j : Fin n) (hij : i ≠ j) (c : ℂ) :
    coordinateDiagonal i 2 * Matrix.transvection i j c *
        coordinateDiagonal i (2⁻¹ : ℂ) =
      Matrix.transvection i j (2 * c) := by
  ext x y
  change ((Matrix.diagonal
      (Function.update (1 : Fin n → ℂ) i 2) : Mat n) *
      Matrix.transvection i j c *
      Matrix.diagonal
        (Function.update (1 : Fin n → ℂ) i (2⁻¹ : ℂ))) x y =
    Matrix.transvection i j (2 * c) x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    by_cases hyi : y = i <;> by_cases hyj : y = j <;>
    simp_all [Matrix.transvection, Function.update_apply,
      Matrix.one_apply, Matrix.single_apply, eq_comm]

/-- Every elementary transvection has value one under a nonzero multiplicative
map to `ℂ`.  The key observation is that the transvection with coefficient
`2c` is both a conjugate and the square of the transvection with coefficient
`c`. -/
theorem map_transvection_eq_one
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (i j : Fin n) (hij : i ≠ j) (c : ℂ) :
    f (Matrix.transvection i j c) = 1 := by
  let T : Mat n := Matrix.transvection i j c
  have hscaleInv :
      coordinateDiagonal i 2 * coordinateDiagonal i (2⁻¹ : ℂ) = 1 := by
    rw [coordinateDiagonal_mul]
    norm_num
    ext x y
    simp [coordinateDiagonal]
  have hconj :
      f (Matrix.transvection i j (2 * c)) = f T := by
    rw [← scale_transvection i j hij c]
    exact map_conjugate_eq f hmul hnonzero hscaleInv
  have hsquare :
      T * T = Matrix.transvection i j (2 * c) := by
    dsimp [T]
    rw [Matrix.transvection_mul_transvection_same i j hij]
    congr 2
    ring
  have hidem : f T * f T = f T := by
    rw [← hmul, hsquare, hconj]
  have hTunit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    dsimp [T]
    rw [Matrix.det_transvection_of_ne i j hij c]
    exact isUnit_one
  have hfT : f T ≠ 0 :=
    map_ne_zero_of_isUnit f hmul hnonzero hTunit
  have hfactor : f T * (f T - 1) = 0 := by
    calc
      f T * (f T - 1) = f T * f T - f T := by ring
      _ = 0 := sub_eq_zero.mpr hidem
  have : f T - 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hfT
  exact sub_eq_zero.mp this

theorem map_transvection_list_prod_eq_one
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (L : List (Matrix.TransvectionStruct (Fin n) ℂ)) :
    f (L.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
  induction L with
  | nil =>
      simpa using map_one_eq_one f hmul hnonzero
  | cons t L ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [hmul]
      change f (Matrix.transvection t.i t.j t.c) *
        f (L.map Matrix.TransvectionStruct.toMatrix).prod = 1
      rw [map_transvection_eq_one f hmul hnonzero t.i t.j t.hij t.c,
        ih, one_mul]

/-- The elementary-matrix reduction theorem used by parts (6) and (7).
It already gives the determinant formula for every matrix, not only triangular
ones. -/
theorem map_eq_scalarCharacter_det
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) (A : Mat n) :
    f A = scalarCharacter f hn A.det := by
  obtain ⟨L, L', D, hA⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hleft :=
    map_transvection_list_prod_eq_one f hmul hnonzero L
  have hright :=
    map_transvection_list_prod_eq_one f hmul hnonzero L'
  have hfdiag :
      f A = f (Matrix.diagonal D) := by
    rw [hA, hmul, hmul, hleft, hright, one_mul, mul_one]
  have hdet := congrArg Matrix.det hA
  have hdetA : A.det = ∏ i, D i := by
    simpa [Matrix.det_mul] using hdet
  rw [hfdiag, map_diagonal_eq_scalarCharacter_prod f hmul hnonzero hn, hdetA]

/-- Part (6): the formula specialized to an upper-triangular matrix. -/
theorem map_upperTriangular_eq_scalarCharacter_prod_diagonal
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) (A : Mat n)
    (hA : A.BlockTriangular id) :
    f A = scalarCharacter f hn (∏ i, A i i) := by
  rw [map_eq_scalarCharacter_det f hmul hnonzero hn A,
    Matrix.det_of_upperTriangular hA]

end MatrixChar
