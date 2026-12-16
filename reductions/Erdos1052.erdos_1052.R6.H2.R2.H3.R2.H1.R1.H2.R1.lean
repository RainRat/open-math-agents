import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1
import Mathlib

open Finset
open scoped BigOperators

-- Reduction Erdos1052.erdos_1052.R6.H2.R2.H3.R2.H1.R1.H2.R1
-- Split the bound under exponent 2 <= factorization 3 at exponent 2 versus at least 3.

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1_H2_R1

private def Base (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Base n → 2 ≤ n.factorization 3 →
  n.factorization 3 = 2 →
  ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Base n → 2 ≤ n.factorization 3 →
  3 ≤ n.factorization 3 →
  ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun n hn hge => ?_⟩
  have hbase : Base n := hn
  by_cases heq : n.factorization 3 = 2
  · exact le_trans (hB1 n hbase hge heq) (le_max_left _ _)
  · have hgt : 3 ≤ n.factorization 3 := by omega
    exact le_trans (hB2 n hbase hge hgt) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1_H2_R1
