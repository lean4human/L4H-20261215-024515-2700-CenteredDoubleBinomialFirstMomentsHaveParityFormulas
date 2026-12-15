import Mathlib

open scoped BigOperators
open Finset

/-- The binomial coefficient with zero outside the valid lower-index range. -/
noncomputable def brentCenteredBinomial (N : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k then (N.choose k.toNat : ℚ) else 0

/-- The centered double sum with outer exponent one and signed inner indices. -/
noncomputable def brentCenteredFirstMoment (α n : ℕ) : ℚ :=
  ∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Icc (-(n : ℤ)) (n : ℤ),
    brentCenteredBinomial (2 * n) ((n : ℤ) + i) *
      brentCenteredBinomial (2 * n) ((n : ℤ) + j) *
      |(i : ℚ) ^ α - (j : ℚ) ^ α|

/-- For each positive exponent, one rational function works at every natural argument. -/
def wishpool_target_prop : Prop :=
  ∀ α : ℕ, 0 < α →
    ∃ P Q : Polynomial ℚ, ∀ n : ℕ,
      Q.eval (n : ℚ) ≠ 0 ∧
        brentCenteredFirstMoment α n =
          (P.eval (n : ℚ) / Q.eval (n : ℚ)) *
            (if α % 2 = 0 then (Nat.choose (2 * n) n : ℚ) ^ 2
             else (Nat.choose (4 * n) (2 * n) : ℚ))
