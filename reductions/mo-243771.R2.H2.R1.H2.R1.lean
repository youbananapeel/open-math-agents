import OMAReductions.R_mo_243771_R2_H2_R1
import Mathlib

/-!
A common multiplier for prime quotients of factorial remainders.

The first step removes one fixed term b from the products 1 through m.
The count of eligible indices grows with p. For the descent, retain the
count and prime size thresholds at every multiplier above 1. At multiplier
1 a single prime of any size suffices. The descent is open.
-/
namespace OMA.R_mo_243771_R2_H2_R1_H2_R1

/-- A fixed deletion works at more than Y/3 indices. The primes may repeat. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    let Y := (Real.log p / 512)^2
    ∃ b : ℕ, ∃ M : Finset ℕ, 1 ≤ b ∧ Y < 3*(M.card:ℝ) ∧
      ∀ m ∈ M, 2 < m ∧ m < p ∧ p < 16*m ∧ b < m ∧
        ∃ q : ℕ, q.Prime ∧ Y ≤ q ∧ q < p ∧ m.factorial % p = b*q ∧
          (m.factorial / b) % p = q

/-- Strict descent of common multipliers outside the signed double factorial test.
    At the terminal multiplier, the threshold is zero. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    (∀ r : ℕ, r.Prime → Odd r → r+6 < p →
      (r.doubleFactorial : ZMod p)^2 ≠ (-1 : ZMod p)^(p/2+1) * 4^(r/2)) →
    let cutoff := fun b : ℕ => if b = 1 then (0 : ℝ) else (Real.log p / 512)^2
    let good := fun b : ℕ => ∃ M : Finset ℕ, cutoff b < 3*(M.card:ℝ) ∧
      ∀ m ∈ M, 2 < m ∧ m < p ∧
        ∃ q : ℕ, q.Prime ∧ cutoff b ≤ q ∧ q < p ∧ m.factorial % p = b*q
    ∀ b : ℕ, 1 < b → good b → ∃ c : ℕ, 1 ≤ c ∧ c < b ∧ good c

lemma descend (good : ℕ → Prop)
    (step : ∀ b : ℕ, 1 < b → good b → ∃ c : ℕ, 1 ≤ c ∧ c < b ∧ good c)
    (b : ℕ) (hb : 1 ≤ b) (h : good b) : good 1 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases hb.eq_or_lt with he|hl
    · exact he.symm ▸ h
    obtain ⟨c,hc,hcb,hg⟩ := step b hl h
    exact ih c hcb hc hg

theorem main : H1 → H2 → OMA.R_mo_243771_R2_H2_R1.H2 := by
  intro start step p hp hl miss
  obtain ⟨b,M,hb,hM,hm⟩ := start p hp (by omega)
  let cutoff := fun c : ℕ => if c = 1 then (0 : ℝ) else (Real.log p / 512)^2
  let good := fun c : ℕ => ∃ N : Finset ℕ, cutoff c < 3*(N.card:ℝ) ∧
    ∀ m ∈ N, 2 < m ∧ m < p ∧
      ∃ q : ℕ, q.Prime ∧ cutoff c ≤ q ∧ q < p ∧ m.factorial % p = c*q
  have hy : cutoff b ≤ (Real.log p / 512)^2 := by
    unfold cutoff
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hg : good b := by
    refine ⟨M,hy.trans_lt hM,?_⟩
    intro m hi
    obtain ⟨h1,h2,_,_,q,hq,hq',hq'',he,_⟩ := hm m hi
    exact ⟨h1,h2,q,hq,hy.trans hq',hq'',he⟩
  obtain ⟨N,hN,hn⟩ := descend good (step p hp hl miss) b hb hg
  have hpos : 0 < N.card := by
    by_contra! h
    simp [cutoff, Nat.eq_zero_of_le_zero h] at hN
  obtain ⟨m,hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨h1,h2,q,hq,_,hq',he⟩ := hn m hi
  rw [one_mul] at he
  exact ⟨q,m,hq,hq',h1,h2,show q % p = m.factorial % p from (Nat.mod_eq_of_lt hq').trans he.symm⟩

end OMA.R_mo_243771_R2_H2_R1_H2_R1
