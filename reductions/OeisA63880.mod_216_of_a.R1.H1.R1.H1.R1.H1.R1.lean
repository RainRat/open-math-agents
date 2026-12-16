import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1
import Mathlib

open OeisA63880

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1
-- Split the second exponent congruent to 3 mod 4 into exponent 3 versus at least 7.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ m q r s : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 4 = 3 →
  m.factorization s = 3 → ¬ A m

def H2 : Prop := ∀ m q r s : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 4 = 3 →
  7 ≤ m.factorization s → ¬ A m

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m q r s ho hq hr hrm her hsq hs
  have hsplit : m.factorization s = 3 ∨ 7 ≤ m.factorization s := by
    have hdm := Nat.div_add_mod (m.factorization s) 4
    by_cases hd : m.factorization s / 4 = 0
    · left; omega
    · right; omega
  rcases hsplit with h3 | h7
  · exact h1 m q r s ho hq hr hrm her hsq hs h3
  · exact h2 m q r s ho hq hr hrm her hsq hs h7

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1
