import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Split the residue-2 odd-factor count bound by parity of n.factorization 2.

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  Even (n.factorization 2) →
  (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ C

def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  Odd (n.factorization 2) →
  (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ C

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun n hn => ?_⟩
  by_cases he : Even (n.factorization 2)
  · exact le_trans (hC1 n hn he) (le_max_left _ _)
  · have ho : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp he
    exact le_trans (hC2 n hn ho) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
