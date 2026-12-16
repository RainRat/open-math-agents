import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Split the disjunction q = 3 or 5 <= m.factorization 3.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 5 →
  q = 3 → ¬ A m

def H2 : Prop := ∀ m q : ℕ, Odd m → m.factorization q = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card = 5 →
  5 ≤ m.factorization 3 → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m q ho hq3 h1exp hcard hdisj
  rcases hdisj with hq_eq3 | h3ge5
  · exact h1 m q ho hq3 h1exp hcard hq_eq3
  · exact h2 m q ho hq3 h1exp hcard h3ge5

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1_H2_R1
