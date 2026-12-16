import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Split the 3-adic non-divisibility bound at q = 2 versus q != 2.

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

private def Concl (n q D : ℕ) : Prop := ¬ 3 ^ (D + 1) ∣ q + 1

def H1 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) → q = 2 → Concl n q D

def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) → q ≠ 2 → Concl n q D

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨D1, hD1⟩ := h1
  obtain ⟨D2, hD2⟩ := h2
  refine ⟨max D1 D2, fun n hn q hq hmod hodd => ?_⟩
  by_cases hq2 : q = 2
  · intro hmax
    exact hD1 n hn q hq hmod hodd hq2
      ((pow_dvd_pow 3 (show D1 + 1 ≤ max D1 D2 + 1 by omega)).trans hmax)
  · intro hmax
    exact hD2 n hn q hq hmod hodd hq2
      ((pow_dvd_pow 3 (show D2 + 1 ≤ max D1 D2 + 1 by omega)).trans hmax)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
