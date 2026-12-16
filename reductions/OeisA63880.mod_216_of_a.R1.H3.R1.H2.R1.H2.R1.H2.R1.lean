import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Split the modulo-five local witness into its order-two and order-four disjuncts.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful → ¬ IsPrimePow t → 7 ∣ usigma t →
    (∀ p ∈ t.primeFactors, p % 5 = 1 → ¬ 5 ∣ t.factorization p + 1) →
    (∃ p ∈ t.primeFactors, p % 5 = 4 ∧ t.factorization p % 2 = 1) →
    7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful → ¬ IsPrimePow t → 7 ∣ usigma t →
    (∀ p ∈ t.primeFactors, p % 5 = 1 → ¬ 5 ∣ t.factorization p + 1) →
    (∃ p ∈ t.primeFactors,
      (p % 5 = 2 ∨ p % 5 = 3) ∧ t.factorization p % 4 = 3) →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hto ht3 htp hnp h7 hno hex
  rcases hex with ⟨p, hp, hp5 | hp23⟩
  · exact h1 t hto ht3 htp hnp h7 hno ⟨p, hp, hp5⟩
  · exact h2 t hto ht3 htp hnp h7 hno ⟨p, hp, hp23⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1_H2_R1
