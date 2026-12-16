import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1
import Mathlib

open OeisA63880

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1
-- Split the exponent congruent to 7 mod 8 into exponent 7 versus at least 15.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m q j r : ℕ, Odd m → m.factorization q = 8 * j + 7 →
  r.Prime → r ∣ m → Even (m.factorization r) →
  m.factorization q = 7 → ¬ A m

def H2 : Prop := ∀ m q j r : ℕ, Odd m → m.factorization q = 8 * j + 7 →
  r.Prime → r ∣ m → Even (m.factorization r) →
  15 ≤ m.factorization q → ¬ A m

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m q j r ho hq hr hrm her
  have hsplit : m.factorization q = 7 ∨ 15 ≤ m.factorization q := by
    have hdm := Nat.div_add_mod (m.factorization q) 8
    by_cases hd : m.factorization q / 8 = 0
    · left; omega
    · right; omega
  rcases hsplit with h7 | h15
  · exact h1 m q j r ho hq hr hrm her h7
  · exact h2 m q j r ho hq hr hrm her h15

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1
