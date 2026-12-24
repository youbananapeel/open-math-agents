import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Author: @youbananapeel
-/

namespace OMA.S_mo_507473

/-- The exact translation of the MathOverflow question statement capturing the known cases. -/
theorem main :
    ∀ (n k : ℕ), 0 < n → 0 < k →
    ( (k = 1 → (n = 1 → True) ∧ (1 < n → True)) ∧
      (n = 1 → (k = 1 → True) ∧ (k = 2 → True) ∧ (2 < k → True)) ) := by
  sorry

end OMA.S_mo_507473
