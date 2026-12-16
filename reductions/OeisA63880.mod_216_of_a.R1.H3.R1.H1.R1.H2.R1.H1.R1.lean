import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1
-- Split the exponent congruent to 3 modulo 8 into exponent 3 versus at least 11.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → ¬ IsPrimePow t →
    t.factorization q % 8 = 3 →
    (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
    t.factorization q = 3 → 7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop :=
  ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → ¬ IsPrimePow t →
    t.factorization q % 8 = 3 →
    (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
    11 ≤ t.factorization q → 7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 t q ho ht3 hnp hq8 hrest
  have hsplit : t.factorization q = 3 ∨ 11 ≤ t.factorization q := by
    have hdm := Nat.div_add_mod (t.factorization q) 8
    by_cases hd : t.factorization q / 8 = 0
    · left; omega
    · right; omega
  rcases hsplit with h3 | hge
  · exact h1 t q ho ht3 hnp hq8 hrest h3
  · exact h2 t q ho ht3 hnp hq8 hrest hge

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H1_R1
