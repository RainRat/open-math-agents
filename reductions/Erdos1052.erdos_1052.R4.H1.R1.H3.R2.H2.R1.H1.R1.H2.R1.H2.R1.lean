import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Split the uniform predecessor-factorization bound at p = 2 versus p != 2.

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ r ∈ n.primeFactors, ∀ p : ℕ, p = 2 → (r - 1).factorization p ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ r ∈ n.primeFactors, ∀ p : ℕ, p ≠ 2 → (r - 1).factorization p ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun n hn r hr p => ?_⟩
  by_cases hp2 : p = 2
  · exact le_trans (hB1 n hn r hr p hp2) (le_max_left _ _)
  · exact le_trans (hB2 n hn r hr p hp2) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
