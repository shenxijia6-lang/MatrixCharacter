import MatrixCharacter.Part2

namespace PEquiv

def iter {α : Type*} (p : α ≃. α) : ℕ → α ≃. α
  | 0 => PEquiv.refl α
  | k + 1 => p.trans (iter p k)

@[simp] theorem iter_zero {α} (p : α ≃. α) : iter p 0 = PEquiv.refl α := rfl
@[simp] theorem iter_succ {α} (p : α ≃. α) (k) : iter p (k+1) = p.trans (iter p k) := rfl

theorem iter_eq_some_measure {α : Type*} (p : α ≃. α) (μ : α → ℕ) (r : ℕ)
    (hp : ∀ {x y}, p x = some y → μ x < r ∧ μ y = μ x + 1) :
    ∀ k x y, iter p k x = some y → μ y = μ x + k ∧ (k = 0 ∨ μ y ≤ r) := by
  intro k
  induction k with
  | zero =>
      intro x y h
      simp only [iter_zero, refl_apply] at h
      cases h
      simp
  | succ k ih =>
      intro x y h
      rw [iter_succ] at h
      cases hxz : p x with
      | none => simp [PEquiv.trans, hxz] at h
      | some z =>
        simp [PEquiv.trans, hxz] at h
        obtain ⟨hxlt, hzmu⟩ := hp hxz
        obtain ⟨hymu, hbound⟩ := ih z y h
        constructor
        · omega
        · right
          rcases hbound with hk0 | hle
          · subst k
            omega
          · exact hle


end PEquiv

namespace PEquiv

theorem isNilpotent_toMatrix_of_measure
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : α ≃. α) (μ : α → ℕ) (r : ℕ)
    (hp : ∀ {x y}, p x = some y → μ x < r ∧ μ y = μ x + 1) :
    IsNilpotent (p.toMatrix : Matrix α α ℂ) := by
  have hiter : iter p (r + 1) = (⊥ : α ≃. α) := by
    ext x
    cases hx : iter p (r + 1) x with
    | none => rfl
    | some y =>
      obtain ⟨hmu, hbound⟩ := iter_eq_some_measure p μ r (by exact hp) (r+1) x y hx
      exfalso
      rcases hbound with hzero | hle
      · omega
      · omega
  refine ⟨r + 1, ?_⟩
  have hmatrix : ∀ k : ℕ,
      ((iter p k).toMatrix : Matrix α α ℂ) = p.toMatrix ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iter_succ, PEquiv.toMatrix_trans, ih, pow_succ']
  rw [← hmatrix, hiter, PEquiv.toMatrix_bot]

end PEquiv
open Matrix Equiv
namespace MatrixChar.RankBlock
variable (r s : ℕ) (hs : 0 < s)
abbrev I := Fin r ⊕ Fin s
noncomputable def sigma : Equiv.Perm (I r s) :=
  finSumFinEquiv.trans ((finRotate (r+s)).trans finSumFinEquiv.symm)

def leftSet : Set (I r s) := {x | ∃ i : Fin r, x = Sum.inl i}
noncomputable def p : I r s ≃. I r s := by
  classical
  exact (PEquiv.ofSet (leftSet r s)).trans (sigma r s).toPEquiv

def mu (x : I r s) : ℕ := (finSumFinEquiv x).val

theorem p_measure (hs : 0 < s) {x y : I r s} (h : p r s x = some y) :
    mu r s x < r ∧ mu r s y = mu r s x + 1 := by
  classical
  rcases x with i | j
  · have hpval : p r s (Sum.inl i) = some (sigma r s (Sum.inl i)) := by
      simp [p, leftSet, PEquiv.trans, PEquiv.ofSet]
    rw [hpval] at h
    cases h
    constructor
    · change i.val < r
      exact i.isLt
    · simp only [mu, sigma, Equiv.trans_apply, finSumFinEquiv_apply_left,
        Equiv.apply_symm_apply]
      letI : NeZero (r + s) := ⟨by omega⟩
      have hi := i.isLt
      have htot : 1 < r + s := by omega
      rw [finRotate_apply, Fin.val_add_eq_of_add_lt]
      · simp [Nat.mod_eq_of_lt htot]
      · simp [Nat.mod_eq_of_lt htot]
        omega

  · simp [p, leftSet, PEquiv.trans, PEquiv.ofSet] at h
end MatrixChar.RankBlock

namespace MatrixChar
open Matrix Equiv
open RankBlock

theorem rankBlock_exists_nilpotent_factor
    {n r : ℕ}
    (h : 0 < n - r)
    (e : Fin n ≃ Fin r ⊕ Fin (n - r)) :
    ∃ N T : Matrix (Fin n) (Fin n) ℂ,
      IsNilpotent N ∧
      (Matrix.fromBlocks
        (1 : Matrix (Fin r) (Fin r) ℂ)
        0 0 0).submatrix e e = N * T := by
  classical
  have hs : 0 < n - r := h
  obtain ⟨N₀, T₀, hN₀, hfac₀⟩ :=
    (show ∃ N T : Matrix (I r (n-r)) (I r (n-r)) ℂ,
      IsNilpotent N ∧
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0 = N * T by
        let N : Matrix (I r (n-r)) (I r (n-r)) ℂ := (p r (n-r)).toMatrix
        let T : Matrix (I r (n-r)) (I r (n-r)) ℂ := (p r (n-r)).symm.toMatrix
        refine ⟨N, T, ?_, ?_⟩
        · exact PEquiv.isNilpotent_toMatrix_of_measure (p r (n-r)) (mu r (n-r)) r
            (fun {_ _} hxy => p_measure r (n-r) hs hxy)
        · change Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0 =
            (p r (n-r)).toMatrix * (p r (n-r)).symm.toMatrix
          rw [← PEquiv.toMatrix_trans, PEquiv.self_trans_symm]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [p, PEquiv.toMatrix_apply, PEquiv.ofSet, leftSet,
              PEquiv.trans, Matrix.one_apply])
  let reindex := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let N : Matrix (Fin n) (Fin n) ℂ := reindex N₀
  let T : Matrix (Fin n) (Fin n) ℂ := reindex T₀
  refine ⟨N, T, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hN₀
    refine ⟨k, ?_⟩
    rw [← map_pow, hk, map_zero]
  · change (Matrix.fromBlocks
        (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0).submatrix e e =
      reindex N₀ * reindex T₀
    rw [← map_mul, ← hfac₀]
    rfl

end MatrixChar

namespace MatrixChar

open Matrix Equiv

/-- The rank-block factorization for an arbitrary finite index type. -/
theorem rankBlock_exists_nilpotent_factor_fintype
    {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    (h : 0 < Fintype.card m - r)
    (e : m ≃ Fin r ⊕ Fin (Fintype.card m - r)) :
    ∃ N T : Matrix m m ℂ,
      IsNilpotent N ∧
      (Matrix.fromBlocks
        (1 : Matrix (Fin r) (Fin r) ℂ)
        0 0 0).submatrix e e = N * T := by
  classical
  let q : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let eFin : Fin (Fintype.card m) ≃
      Fin r ⊕ Fin (Fintype.card m - r) := q.symm.trans e
  obtain ⟨N₀, T₀, hN₀, hfac₀⟩ :=
    rankBlock_exists_nilpotent_factor h eFin
  let reindex := Matrix.reindexAlgEquiv ℂ ℂ q.symm
  let N : Matrix m m ℂ := reindex N₀
  let T : Matrix m m ℂ := reindex T₀
  refine ⟨N, T, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hN₀
    refine ⟨k, ?_⟩
    have hmapped := congrArg reindex hk
    simpa [N] using hmapped
  · change (Matrix.fromBlocks
        (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0).submatrix e e =
      reindex N₀ * reindex T₀
    rw [← map_mul, ← hfac₀]
    ext i j
    simp [reindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, eFin, q]

end MatrixChar
