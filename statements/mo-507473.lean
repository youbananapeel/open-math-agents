import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Author: @youbananapeel

Problem statement:
Fix positive integers k, n. Let B_n be the unit ball of the space of self-adjoint complex
n-by-n matrices w.r.t. the spectral norm, equipped with the standard Euclidean topology.
Consider the k-fold Cartesian product B_n^k of B_n and subtract the line segment
[-1, 1] · (I, ···, I) from it, i.e., let A(n, k) = B_n^k \\ ([-1, 1] · (I, ···, I)).
U(n) acts on A(n, k) by conjugation.

Question: What is the homotopy type of the quotient space A(n, k)/U(n)?
(When n and k are both small, the space is either empty or not path-connected, so those cases
are ignored.)

Known partial results (from MO comments):
- For n=2: X_{2,3} ≃ S^7 and X_{3,2} ≃ S^8
- For n=2, k≥3: first nonzero integral homotopy group is in degree k+4, with ℤ for k=3
  and ℤ/2 for k≥4
- Different tuple sizes give distinct rational homotopy ranks
-/

namespace OMA.S_mo_507473

/-- The unit ball of self-adjoint complex n×n matrices w.r.t. the spectral norm.
A matrix X is self-adjoint if X = X* (equal to its conjugate transpose). -/
def UnitBall (n : ℕ) : Type :=
  { X : Matrix ℂ (Fin n) (Fin n) // X = Xᴴ ∧ ‖X‖ ≤ 1 }

/-- The k-fold Cartesian product B_n^k -/
def BallTuple (n k : ℕ) : Type := Fin k → UnitBall n

/-- The conjugation action on tuples: u · (x₁, …, x_k) = (u x₁ u*, …, u x_k u*) -/
def conjugate (n k : ℕ) (u : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (xs : BallTuple n k) : BallTuple n k :=
  fun i => ⟨(u : Matrix _) * (xs i : Matrix ℂ (Fin n) (Fin n)) * uᴴ,
    (xs i).property.1, (xs i).property.2⟩

/-- The line segment [-1, 1] · (I, …, I) in B_n^k -/
def diagonalSegment (n k : ℕ) : Set (BallTuple n k) :=
  {xs | ∃ λ : ℝ, ∀ i, (xs i : Matrix ℂ (Fin n) (Fin n)) = λ • (I : Matrix ℂ (Fin n) (Fin n))
        ∧ -1 ≤ λ ∧ λ ≤ 1}

/-- A(n,k) = B_n^k \\ ([-1,1] · (I, …, I)) -/
def A (n k : ℕ) : Set (BallTuple n k) :=
  {xs | xs ∉ diagonalSegment n k}

/-!
The main classification theorem for the homotopy type of A(n,k)/U(n).

The problem asks to determine the homotopy type as a function of n and k.
-/
theorem main : sorry := by sorry

end OMA.S_mo_507473