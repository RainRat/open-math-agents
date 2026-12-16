import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OeisA63880

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Split the 11-mod-8 exponent at 11 and the 3-mod-4 exponent at 3.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1_H2_R1

private def Base (m q j r r' s : ℕ) : Prop :=
  Odd m ∧ m.factorization q = 8 * j + 11 ∧ r.Prime ∧ r ∣ m ∧
  Even (m.factorization r) ∧ r'.Prime ∧ r' ∣ m ∧ r' ≠ r ∧
  Even (m.factorization r') ∧ s ≠ q ∧ m.factorization s % 4 = 3 ∧
  padicValNat 2 m.divisors.card = m.primeFactors.card + 1

def H1 : Prop := ∀ m q j r r' s : ℕ, Base m q j r r' s →
  m.factorization q = 11 → m.factorization s = 3 → ¬ A m

def H2 : Prop := ∀ m q j r r' s : ℕ, Base m q j r r' s →
  m.factorization q = 11 → 7 ≤ m.factorization s → ¬ A m

def H3 : Prop := ∀ m q j r r' s : ℕ, Base m q j r r' s →
  19 ≤ m.factorization q → m.factorization s = 3 → ¬ A m

def H4 : Prop := ∀ m q j r r' s : ℕ, Base m q j r r' s →
  19 ≤ m.factorization q → 7 ≤ m.factorization s → ¬ A m

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m q j r r' s ho hq hr hrm her hr' hr'm hne her'
    hsq hs hpad
  have hbase : Base m q j r r' s :=
    ⟨ho, hq, hr, hrm, her, hr', hr'm, hne, her', hsq, hs, hpad⟩
  have hqsplit : m.factorization q = 11 ∨ 19 ≤ m.factorization q := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · left; omega
    · right; omega
  have hssplit : m.factorization s = 3 ∨ 7 ≤ m.factorization s := by
    have hdm := Nat.div_add_mod (m.factorization s) 4
    by_cases hd : m.factorization s / 4 = 0
    · left; omega
    · right; omega
  rcases hqsplit with hq11 | hq19 <;> rcases hssplit with hs3 | hs7
  · exact h1 m q j r r' s hbase hq11 hs3
  · exact h2 m q j r r' s hbase hq11 hs7
  · exact h3 m q j r r' s hbase hq19 hs3
  · exact h4 m q j r r' s hbase hq19 hs7

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1_H2_R1
