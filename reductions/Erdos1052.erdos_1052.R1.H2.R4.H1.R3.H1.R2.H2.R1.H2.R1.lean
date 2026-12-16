import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R4.H1.R3.H1.R2.H2.R1.H2.R1
-- Split the uniform gcd bound at the prime p = 3 versus p != 3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1_H2_R1

private def Base (n p : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
  p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2

private def Concl (n p v B : ℕ) : Prop :=
  Odd v → v ∣ Nat.gcd (n.factorization 2) (p - 1) → v ≤ B

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, ∀ p : ℕ, Base n p → p = 3 →
  ∀ v : ℕ, Concl n p v B
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, ∀ p : ℕ, Base n p → p ≠ 3 →
  ∀ v : ℕ, Concl n p v B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun n hn hsq p hp hp2 hfac hpdiv v hv hvd => ?_⟩
  have hbase : Base n p := ⟨hn, hsq, hp, hp2, hfac, hpdiv⟩
  by_cases hp3 : p = 3
  · exact le_trans (hB1 n p hbase hp3 v hv hvd) (le_max_left _ _)
  · exact le_trans (hB2 n p hbase hp3 v hv hvd) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1_H2_R1
