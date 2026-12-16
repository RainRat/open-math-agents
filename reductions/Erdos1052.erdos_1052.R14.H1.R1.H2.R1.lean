import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R14.H1.R1.H2.R1
-- Split the uniform bound on the odd unitary kernel by whether n.factorization 2 is zero.

namespace OMA.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ,
  (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  n.factorization 2 = 0 →
  (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors.card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ,
  (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  1 ≤ n.factorization 2 →
  (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors.card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R14_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, fun n hn => ?_⟩
  by_cases hzero : n.factorization 2 = 0
  · exact le_trans (hK1 n hn hzero) (le_max_left _ _)
  · have hone : 1 ≤ n.factorization 2 := by omega
    exact le_trans (hK2 n hn hone) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1
