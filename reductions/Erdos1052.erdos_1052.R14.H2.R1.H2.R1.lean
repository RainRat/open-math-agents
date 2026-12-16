import OMAReductions.R_Erdos1052_erdos_1052_R14_H2_R1
import Mathlib

open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R14.H2.R1.H2.R1
-- Split the uniform local 2-adic bound by whether n.factorization 2 is zero.

namespace OMA.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H1 : Prop := ∃ L : ℕ, ∀ n : ℕ, Base n → n.factorization 2 = 0 →
  ∀ r ∈ (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors,
    Odd (n.factorization r) → padicValNat 2 (r + 1) ≤ L

def H2 : Prop := ∃ L : ℕ, ∀ n : ℕ, Base n → 1 ≤ n.factorization 2 →
  ∀ r ∈ (ordCompl[2] n / (2 ^ n.factorization 2 + 1)).primeFactors,
    Odd (n.factorization r) → padicValNat 2 (r + 1) ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R14_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨L1, hL1⟩ := h1
  obtain ⟨L2, hL2⟩ := h2
  refine ⟨max L1 L2, fun n hn => ?_⟩
  by_cases hz : n.factorization 2 = 0
  · intro r hr ho
    exact le_trans (hL1 n hn hz r hr ho) (le_max_left _ _)
  · intro r hr ho
    have hone : 1 ≤ n.factorization 2 := by omega
    exact le_trans (hL2 n hn hone r hr ho) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1
