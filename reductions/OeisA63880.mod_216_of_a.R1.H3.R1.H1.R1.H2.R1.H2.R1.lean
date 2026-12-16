import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Split even exponent 2 vs >=4 and exponent 7 mod 8 equal to 7 vs >=15.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
    Even (t.factorization p) → t.factorization q % 8 = 7 →
    t.factorization p = 2 → t.factorization q = 7 →
    7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop :=
  ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
    Even (t.factorization p) → t.factorization q % 8 = 7 →
    t.factorization p = 2 → 15 ≤ t.factorization q →
    7 * σ 1 t ≠ 10 * usigma t

def H3 : Prop :=
  ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
    Even (t.factorization p) → t.factorization q % 8 = 7 →
    4 ≤ t.factorization p → t.factorization q = 7 →
    7 * σ 1 t ≠ 10 * usigma t

def H4 : Prop :=
  ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
    Even (t.factorization p) → t.factorization q % 8 = 7 →
    4 ≤ t.factorization p → 15 ≤ t.factorization q →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 t p q ho ht3 hp0 hpe hq7
  have hpsplit : t.factorization p = 2 ∨ 4 ≤ t.factorization p := by
    rcases hpe with ⟨k, hk⟩
    have hp2 : 2 ≤ t.factorization p := by omega
    by_cases h2' : t.factorization p = 2
    · left; exact h2'
    · right; omega
  have hqsplit : t.factorization q = 7 ∨ 15 ≤ t.factorization q := by
    have hdm := Nat.div_add_mod (t.factorization q) 8
    by_cases hd : t.factorization q / 8 = 0
    · left; omega
    · right; omega
  rcases hpsplit with hp2 | hp4 <;> rcases hqsplit with hq7' | hq15
  · exact h1 t p q ho ht3 hp0 hpe hq7 hp2 hq7'
  · exact h2 t p q ho ht3 hp0 hpe hq7 hp2 hq15
  · exact h3 t p q ho ht3 hp0 hpe hq7 hp4 hq7'
  · exact h4 t p q ho ht3 hp0 hpe hq7 hp4 hq15

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1
