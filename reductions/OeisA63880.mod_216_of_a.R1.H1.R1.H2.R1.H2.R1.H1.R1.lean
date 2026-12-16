import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OeisA63880

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Split the 11-mod-8 and 3-mod-8 exponents at their smallest values 11 and 3.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1_H1_R1

private def Base (m q j s i r : ℕ) : Prop :=
  Odd m ∧ m.factorization q = 8 * j + 11 ∧ m.factorization s = 8 * i + 3 ∧
  s ≠ q ∧ r.Prime ∧ r ∣ m ∧ Even (m.factorization r) ∧
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ s → p ≠ r →
    m.factorization p % 4 = 1)

def H1 : Prop := ∀ m q j s i r : ℕ, Base m q j s i r →
  m.factorization q = 11 → m.factorization s = 3 → ¬ A m

def H2 : Prop := ∀ m q j s i r : ℕ, Base m q j s i r →
  m.factorization q = 11 → 11 ≤ m.factorization s → ¬ A m

def H3 : Prop := ∀ m q j s i r : ℕ, Base m q j s i r →
  19 ≤ m.factorization q → m.factorization s = 3 → ¬ A m

def H4 : Prop := ∀ m q j s i r : ℕ, Base m q j s i r →
  19 ≤ m.factorization q → 11 ≤ m.factorization s → ¬ A m

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 m q j s i r ho hq hs hsq hr hrm her hmod
  have hbase : Base m q j s i r :=
    ⟨ho, hq, hs, hsq, hr, hrm, her, hmod⟩
  have hqsplit : m.factorization q = 11 ∨ 19 ≤ m.factorization q := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · left; omega
    · right; omega
  have hssplit : m.factorization s = 3 ∨ 11 ≤ m.factorization s := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · left; omega
    · right; omega
  rcases hqsplit with hq11 | hq19 <;> rcases hssplit with hs3 | hs11
  · exact h1 m q j s i r hbase hq11 hs3
  · exact h2 m q j s i r hbase hq11 hs11
  · exact h3 m q j s i r hbase hq19 hs3
  · exact h4 m q j s i r hbase hq19 hs11

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H2_R1_H1_R1
