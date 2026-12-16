import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R4.H1.R3.H1.R2.H2.R1.H1.R1
-- Split the primitive-divisor exponent assertion at d = 0 versus positive d.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1_H1_R1

private def Base (p a d : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 2 ^ a ∧ p ∣ 1 + 2 ^ d ∧
    (∀ j < d, ¬ p ∣ 1 + 2 ^ j)

def H1 : Prop := ∀ p a d : ℕ, Base p a d → d = 0 → d ∣ Nat.gcd a (p - 1)
def H2 : Prop := ∀ p a d : ℕ, Base p a d → 1 ≤ d → d ∣ Nat.gcd a (p - 1)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro h1 h2 p a d hp hp2 hdvd_a hdvd_d hmin
  have hbase : Base p a d := ⟨hp, hp2, hdvd_a, hdvd_d, hmin⟩
  by_cases hzero : d = 0
  · exact h1 p a d hbase hzero
  · have hpos : 1 ≤ d := by omega
    exact h2 p a d hbase hpos

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1_H1_R1
