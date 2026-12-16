import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H1_R1
import Mathlib

open Finset
open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R3.H2.R5.H3.R1.H1.R1.H2.R1
-- Split the uniform factorization-3 bound by parity of n.factorization 3.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H1_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H1 : Prop := ∃ V₃ : ℕ, ∀ n : ℕ, Base n → 7 ≤ padicValNat 2 n →
  Even (n.factorization 3) → n.factorization 3 ≤ V₃

def H2 : Prop := ∃ V₃ : ℕ, ∀ n : ℕ, Base n → 7 ≤ padicValNat 2 n →
  Odd (n.factorization 3) → n.factorization 3 ≤ V₃

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨V1, hV1⟩ := h1
  obtain ⟨V2, hV2⟩ := h2
  refine ⟨max V1 V2, fun n hn h7 => ?_⟩
  by_cases he : Even (n.factorization 3)
  · exact le_trans (hV1 n hn h7 he) (le_max_left _ _)
  · have ho : Odd (n.factorization 3) := Nat.not_even_iff_odd.mp he
    exact le_trans (hV2 n hn h7 ho) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H1_R1_H2_R1
