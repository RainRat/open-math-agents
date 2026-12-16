import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H3.R1.H3.R1
-- Split the at-least-seven large-exponent prime count into exactly seven versus at least eight.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  7 ≤ (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card →
  (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 7 → ¬ A m

def H2 : Prop := ∀ m q j : ℕ, Odd m → m.factorization q = 8 * j + 11 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  7 ≤ (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card →
  8 ≤ (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card → ¬ A m

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 m q j ho hq hmod hcard
  by_cases h7 : (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card = 7
  · exact h1 m q j ho hq hmod hcard h7
  · have hge : 8 ≤ (m.primeFactors.filter (fun p => 5 ≤ m.factorization p)).card := by omega
    exact h2 m q j ho hq hmod hcard hge

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H3_R1_H3_R1
