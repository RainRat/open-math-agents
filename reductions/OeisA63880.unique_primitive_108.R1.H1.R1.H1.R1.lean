import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.unique_primitive_108.R1.H1.R1.H1.R1
-- Split a = 2 vs a >= 3 and b = 3 vs b >= 5 in the odd two-prime exponent product leaf.

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1_H1_R1

private def Base (a b c q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ 5 ≤ q ∧ q < r ∧ 2 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧
  Odd b ∧ Odd c

private def Concl (a b c q r : ℕ) : Prop :=
  σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) ≠
    2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1))

def H1 : Prop := ∀ a b c q r : ℕ, Base a b c q r → a = 2 → b = 3 → Concl a b c q r
def H2 : Prop := ∀ a b c q r : ℕ, Base a b c q r → a = 2 → 5 ≤ b → Concl a b c q r
def H3 : Prop := ∀ a b c q r : ℕ, Base a b c q r → 3 ≤ a → b = 3 → Concl a b c q r
def H4 : Prop := ∀ a b c q r : ℕ, Base a b c q r → 3 ≤ a → 5 ≤ b → Concl a b c q r

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 a b c q r hq hr hq5 hqr ha hb hc hbo hco
  have hbase : Base a b c q r := ⟨hq, hr, hq5, hqr, ha, hb, hc, hbo, hco⟩
  have hasplit : a = 2 ∨ 3 ≤ a := by
    by_cases h2 : a = 2
    · left; exact h2
    · right; omega
  have hbsplit : b = 3 ∨ 5 ≤ b := by
    obtain ⟨k, hk⟩ := hbo
    by_cases h3 : b = 3
    · left; exact h3
    · right; omega
  rcases hasplit with ha2 | ha3 <;> rcases hbsplit with hb3 | hb5
  · exact h1 a b c q r hbase ha2 hb3
  · exact h2 a b c q r hbase ha2 hb5
  · exact h3 a b c q r hbase ha3 hb3
  · exact h4 a b c q r hbase ha3 hb5

end OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1_H1_R1
