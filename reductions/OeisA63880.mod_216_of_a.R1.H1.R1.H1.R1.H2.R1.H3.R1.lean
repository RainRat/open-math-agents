import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open OeisA63880

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2.R1.H3.R1
-- Split the at-least-six large-exponent prime count into exactly six versus at least seven.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  6 ≤ ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card →
  ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 6 →
  ¬ A m

def H2 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  6 ≤ ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card →
  7 ≤ ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card →
  ¬ A m

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 m q ho hq hmod hcard
  by_cases h6 : ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 6
  · exact h1 m q ho hq hmod hcard h6
  · have h7 : 7 ≤ ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card := by omega
    exact h2 m q ho hq hmod hcard h7

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1_H3_R1
