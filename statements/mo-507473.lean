import Mathlib

/-!
# A geometric model for the orbit space in MO 507473
Source: https://mathoverflow.net/questions/507473
Statement draft for @youbananapeel, assisted by OpenAI Codex.

The general case is a reduction to a compact space of trace invariants.
It does not assert a computation of the homotopy groups.
-/

open scoped Matrix.Norms.L2Operator
namespace OMA.S_mo_507473

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def A (n k : ℕ) : Set (Fin k → Mat n) :=
  {x | (∀ i, (x i).IsHermitian ∧ ‖x i‖ ≤ 1) ∧
    ¬ ∃ t : ℝ, t ∈ Set.Icc (-1) 1 ∧ ∀ i, x i = t • (1 : Mat n)}

def conjugate {n k : ℕ} (x y : A n k) : Prop :=
  ∃ u : Matrix.unitaryGroup (Fin n) ℂ, ∀ i,
    y.val i = u.val * x.val i * star u.val

-- Quot carries the quotient topology.
abbrev Orbit (n k : ℕ) := Quot (@conjugate n k)

-- Intersect the total-trace-zero hyperplane with the product ball boundary.
def boundary (n k : ℕ) : Set (Fin k → Mat n) :=
  {x | (∀ i, (x i).IsHermitian ∧ ‖x i‖ ≤ 1) ∧
    (∃ i, ‖x i‖ = 1) ∧ (∑ i, (x i).trace) = 0}

def moments (n k : ℕ) : Set (List (Fin k) → ℂ) :=
  (fun (x : Fin k → Mat n) (w : List (Fin k)) =>
    Matrix.trace (w.map x).prod) '' boundary n k

theorem main :
    ∀ (n k : ℕ), 0 < n → 0 < k →
      (IsEmpty (Orbit n k) ↔ n = 1 ∧ k = 1) ∧
      (1 < n → k = 1 → ContractibleSpace (Orbit n k)) ∧
      (n = 1 → 2 ≤ k → Nonempty (ContinuousMap.HomotopyEquiv (Orbit n k)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1))) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Orbit n k) (moments n k)) := by
  sorry

end OMA.S_mo_507473
