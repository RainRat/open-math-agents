import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4_H2_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R4.H2.R1.H2.R1
-- Split the prime-support bound under 4 | n by whether 8 | n.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4_H2_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧ n % 4 = 0

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Base n → n % 8 = 0 → n.primeFactors.card ≤ K
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Base n → n % 8 ≠ 0 → n.primeFactors.card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, fun n hn h4 => ?_⟩
  have hbase : Base n := ⟨hn.1, hn.2, h4⟩
  by_cases h8 : n % 8 = 0
  · exact le_trans (hK1 n hbase h8) (le_max_left _ _)
  · exact le_trans (hK2 n hbase h8) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4_H2_R1_H2_R1
