import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H3.R1.H2.R1
-- Split the 3-adic exponent exclusion by whether 3 divides m.

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, Odd m → 7 * σ 1 m = 10 * usigma m →
  3 ∣ m → m.factorization 3 ≠ 1

def H2 : Prop := ∀ m : ℕ, Odd m → 7 * σ 1 m = 10 * usigma m →
  ¬ 3 ∣ m → m.factorization 3 ≠ 1

theorem main : H1 → H2 →
    OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m ho heq
  by_cases h3 : 3 ∣ m
  · exact h1 m ho heq h3
  · exact h2 m ho heq h3

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1_H2_R1
