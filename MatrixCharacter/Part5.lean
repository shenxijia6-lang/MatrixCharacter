import MatrixCharacter.Part4

namespace MatrixChar

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- A diagonal matrix whose only possibly non-unit diagonal entry is at `i`. -/
def coordinateDiagonal (i : Fin n) (a : ℂ) : Mat n :=
  Matrix.diagonal (Function.update 1 i a)

/-- Package the hypotheses as a `MonoidHom`, so that mathlib's product lemmas
can be used directly. -/
def multiplicativeMonoidHom
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0) :
    Mat n →* ℂ where
  toFun := f
  map_one' := map_one_eq_one f hmul hnonzero
  map_mul' := hmul

lemma coordinateDiagonal_mul (i : Fin n) (a b : ℂ) :
    coordinateDiagonal i a * coordinateDiagonal i b =
      coordinateDiagonal i (a * b) := by
  rw [coordinateDiagonal, coordinateDiagonal, coordinateDiagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  simp [Function.update_apply]
  split_ifs <;> simp_all

lemma coordinateDiagonal_commute (i j : Fin n) (a b : ℂ) :
    Commute (coordinateDiagonal i a) (coordinateDiagonal j b) := by
  change coordinateDiagonal i a * coordinateDiagonal j b =
    coordinateDiagonal j b * coordinateDiagonal i a
  rw [coordinateDiagonal, coordinateDiagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

lemma swap_coordinateDiagonal_swap (i j : Fin n) (a : ℂ) :
    Matrix.swap ℂ i j * coordinateDiagonal i a * Matrix.swap ℂ i j =
      coordinateDiagonal j a := by
  simp only [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  rw [Matrix.submatrix_submatrix]
  change (Matrix.diagonal (Function.update 1 i a)).submatrix
      (Equiv.swap i j) (Equiv.swap i j) = coordinateDiagonal j a
  rw [coordinateDiagonal, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext x
  simp only [Function.comp_apply]
  by_cases hij : i = j
  · subst j
    simp
  · by_cases hxi : x = i
    · subst x
      have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
    · by_cases hxj : x = j
      · subst x
        simp
      · simp [Equiv.swap_apply_def, hxi, hxj]

/-- Multiplicative maps into the commutative field `ℂ` are invariant under
conjugation by a matrix with an explicitly supplied inverse. -/
theorem map_conjugate_eq
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    {A U V : Mat n}
    (hUV : U * V = 1) :
    f (U * A * V) = f A := by
  rw [hmul, hmul]
  have hone : f U * f V = 1 := by
    rw [← hmul, hUV, map_one_eq_one f hmul hnonzero]
  calc
    f U * f A * f V = f A * (f U * f V) := by ring
    _ = f A := by rw [hone, mul_one]

/-- The one-variable function promised in part (5), obtained by placing the
scalar in the first diagonal position. -/
def scalarCharacter
    (f : Mat n → ℂ) (hn : 0 < n) (a : ℂ) : ℂ :=
  f (coordinateDiagonal ⟨0, hn⟩ a)

theorem map_coordinateDiagonal_eq_scalarCharacter
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) (i : Fin n) (a : ℂ) :
    f (coordinateDiagonal i a) = scalarCharacter f hn a := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hconj :=
    map_conjugate_eq f hmul hnonzero
      (A := coordinateDiagonal i a)
      (U := Matrix.swap ℂ i i₀)
      (V := Matrix.swap ℂ i i₀)
      (Matrix.swap_mul_self i i₀)
  rw [swap_coordinateDiagonal_swap i i₀ a] at hconj
  exact hconj.symm

theorem scalarCharacter_mul
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hn : 0 < n) (a b : ℂ) :
    scalarCharacter f hn (a * b) =
      scalarCharacter f hn a * scalarCharacter f hn b := by
  rw [scalarCharacter, scalarCharacter, scalarCharacter,
    ← coordinateDiagonal_mul, hmul]

theorem scalarCharacter_one
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) :
    scalarCharacter f hn 1 = 1 := by
  have hmatrix : coordinateDiagonal (⟨0, hn⟩ : Fin n) 1 = 1 := by
    ext i j
    simp [coordinateDiagonal]
  rw [scalarCharacter, hmatrix, map_one_eq_one f hmul hnonzero]

lemma diagonal_eq_noncommProd_coordinateDiagonal (D : Fin n → ℂ) :
    Matrix.diagonal D =
      Finset.univ.noncommProd
        (fun i : Fin n => coordinateDiagonal i (D i))
        (fun _ _ _ _ _ => coordinateDiagonal_commute _ _ _ _) := by
  let u : Fin n → (Fin n → ℂ) :=
    fun i => Function.update 1 i (D i)
  have hu :
      (Finset.univ.noncommProd u
        (fun _ _ _ _ _ => Commute.all _ _)) = D := by
    rw [Finset.noncommProd_eq_prod]
    funext x
    simp [u, Function.update_apply]
  let comm :
      ((↑(Finset.univ : Finset (Fin n))) : Set (Fin n)).Pairwise
        (Function.onFun Commute
          (fun i : Fin n => coordinateDiagonal i (D i))) :=
    by
      intro i _ j _ _
      exact coordinateDiagonal_commute i j (D i) (D j)
  have hmap :=
    Finset.map_noncommProd Finset.univ u
      (fun _ _ _ _ _ => Commute.all _ _)
      (Matrix.diagonalRingHom (Fin n) ℂ)
  rw [hu] at hmap
  simpa [u, coordinateDiagonal] using hmap

/-- Part (5): on diagonal matrices, `f` depends only on the product of the
diagonal entries. -/
theorem map_diagonal_eq_scalarCharacter_prod
    (f : Mat n → ℂ)
    (hmul : IsMultiplicative f)
    (hnonzero : ∃ X : Mat n, f X ≠ 0)
    (hn : 0 < n) (D : Fin n → ℂ) :
    f (Matrix.diagonal D) = scalarCharacter f hn (∏ i, D i) := by
  rw [diagonal_eq_noncommProd_coordinateDiagonal]
  change (multiplicativeMonoidHom f hmul hnonzero)
    (Finset.univ.noncommProd
      (fun i : Fin n => coordinateDiagonal i (D i)) _) =
    scalarCharacter f hn (∏ i, D i)
  rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
  change (∏ i : Fin n, f (coordinateDiagonal i (D i))) =
    scalarCharacter f hn (∏ i, D i)
  simp_rw [map_coordinateDiagonal_eq_scalarCharacter f hmul hnonzero hn]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
      simpa using (scalarCharacter_one f hmul hnonzero hn).symm
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
        scalarCharacter_mul f hmul hn]

end MatrixChar
