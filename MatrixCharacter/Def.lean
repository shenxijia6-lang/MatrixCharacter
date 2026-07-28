import Mathlib

namespace MatrixChar

/-- Complex square matrices indexed by `Fin n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The multiplicativity hypothesis from the problem statement. -/
def IsMultiplicative (f : Mat n → ℂ) : Prop :=
  ∀ A B : Mat n, f (A * B) = f A * f B

end MatrixChar
