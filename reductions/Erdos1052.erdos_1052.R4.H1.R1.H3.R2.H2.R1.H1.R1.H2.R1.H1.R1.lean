import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Split the primitive divider assertion at q = 3 versus q != 3.

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

private def Concl (n q : ℕ) : Prop :=
  ∃ r ∈ n.primeFactors, 2 * n.factorization q ∣ r - 1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → q = 3 → Concl n q

def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → q ≠ 3 → Concl n q

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn q hq hq2 he
  by_cases hq3 : q = 3
  · exact h1 n hn q hq hq2 he hq3
  · exact h2 n hn q hq hq2 he hq3

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
