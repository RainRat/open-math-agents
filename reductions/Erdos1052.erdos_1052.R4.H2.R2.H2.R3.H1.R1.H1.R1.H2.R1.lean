import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1_H1_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R3.H1.R1.H1.R1.H2.R1
-- Split the uniform count bound by whether n.factorization 2 is zero.

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1_H1_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

private def Cnt (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p =>
    p ≠ 2 ∧ ∃ q ∈ n.primeFactors, p ∣ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q).card

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Base n → n.factorization 2 = 0 → Cnt n ≤ B
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Base n → 1 ≤ n.factorization 2 → Cnt n ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun n hn => ?_⟩
  have hbase : Base n := hn
  by_cases hz : n.factorization 2 = 0
  · exact le_trans (hB1 n hbase hz) (le_max_left _ _)
  · have hone : 1 ≤ n.factorization 2 := by omega
    exact le_trans (hB2 n hbase hone) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1_H1_R1_H2_R1
