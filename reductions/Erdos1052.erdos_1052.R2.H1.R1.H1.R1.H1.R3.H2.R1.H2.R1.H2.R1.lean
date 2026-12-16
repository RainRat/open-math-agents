import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H2.R1.H2.R1
-- Split the even 2-adic exponent bound at exponent 0 versus at least 2.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ∧
  n.factorization 2 % 2 = 0

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Base n → n.factorization 2 = 0 → n.factorization 2 ≤ A
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Base n → 2 ≤ n.factorization 2 → n.factorization 2 ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, fun n hn hs hmod => ?_⟩
  have hbase : Base n := ⟨hn, hs, hmod⟩
  by_cases hzero : n.factorization 2 = 0
  · exact le_trans (hA1 n hbase hzero) (le_max_left _ _)
  · have heven : Even (n.factorization 2) := Nat.even_iff.mpr hmod
    rcases heven with ⟨k, hk⟩
    have hge : 2 ≤ n.factorization 2 := by omega
    exact le_trans (hA2 n hbase hge) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1
