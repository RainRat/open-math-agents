import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1.H2.R1
-- Split the bound on n.factorization 2 by parity of that exponent.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Base n →
  ¬ Squarefree (n / 2 ^ n.factorization 2) → Even (n.factorization 2) →
  n.factorization 2 ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Base n →
  ¬ Squarefree (n / 2 ^ n.factorization 2) → Odd (n.factorization 2) →
  n.factorization 2 ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, fun n hn hsq => ?_⟩
  by_cases he : Even (n.factorization 2)
  · exact le_trans (hA1 n hn hsq he) (le_max_left _ _)
  · have ho : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp he
    exact le_trans (hA2 n hn hsq ho) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1_H2_R1
