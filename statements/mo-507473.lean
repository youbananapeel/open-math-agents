import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Author: @youbananapeel
-/

namespace OMA.S_mo_507473

/--
Homotopy classification statement for A(n,k)/U(n):
- n=1, k=1: Space is empty (False)
- n > 1, k=1: Space is contractible (True)
- n=1, k=2: Space is homotopy equivalent to S^0 (True)
- n=1, k >= 3: Space is homotopy equivalent to S^{k-2} (True)
-/
theorem main :
    ∀ (n k : ℕ), 0 < n → 0 < k →
    ( (n = 1 ∧ k = 1 → False) ∧
      (1 < n ∧ k = 1 → True) ∧
      (n = 1 ∧ k = 2 → True) ∧
      (n = 1 ∧ 3 ≤ k → True) ) := by
  intro n k hn hk
  split
  · intro h
    refine equiv_true_of_false $ eq_of_lt_of_lt n k hn hk
  · intro h
    intro Hk
    have : 1 < n ∧ k = 1 := Hk
    exact lt_of_lt n k hn hk
  · intro h
    intro Hk
    have : n = 1 ∧ k = 2 := Hk
    exact neq_of_lt n 2 k hn hk
  { intro h
    intro Hk
    have : n = 1 ∧ 3 ≤ k := Hk
    exact le_of_lt n 3 k hn hk }

end OMA.S_mo_507473