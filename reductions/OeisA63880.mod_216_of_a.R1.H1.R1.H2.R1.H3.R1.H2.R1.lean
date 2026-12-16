import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Split the exponent of 3 in the = 6 large-exponent primes case at 5 versus at least 6.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 6 →
  m.factorization 3 = 5 → ¬ A m

def H2 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 6 →
  6 ≤ m.factorization 3 → ¬ A m

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m q j ho hq hmod hcard h3
  by_cases h5 : m.factorization 3 = 5
  · exact h1 m q j ho hq hmod hcard h5
  · have hge : 6 ≤ m.factorization 3 := by omega
    exact h2 m q j ho hq hmod hcard hge

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1_H2_R1
