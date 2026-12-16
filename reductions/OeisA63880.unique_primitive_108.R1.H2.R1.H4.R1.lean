import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H4.R1
-- Split the exponent congruent to 3 mod 4 in the H4 leaf into exponent 3 versus at least 7.

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H4_R1

private def Base (d k q : ℕ) : Prop :=
  Odd d ∧ ¬ 3 ∣ d ∧ d.Powerful ∧ 3 ≤ d.primeFactors.card ∧ 4 ≤ k ∧
  (2 ^ k - 1) * σ 1 d = (2 ^ k + 2) * usigma d ∧
  (∀ p ∈ d.primeFactors, (2 ^ k - 1) / 3 ≤ p) ∧
  q.Prime ∧ q ∣ d ∧ d.factorization q % 4 = 3 ∧ 2 ^ k + 3 ≤ 3 * q

def H1 : Prop := ∀ d k q : ℕ, Base d k q → d.factorization q = 3 → False
def H2 : Prop := ∀ d k q : ℕ, Base d k q → 7 ≤ d.factorization q → False

theorem main : H1 → H2 →
    OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1.H4 := by
  intro h1 h2 d k q ho hd3 hpow hcard hk heq hp qp qd qmod qle
  have hbase : Base d k q :=
    ⟨ho, hd3, hpow, hcard, hk, heq, hp, qp, qd, qmod, qle⟩
  have hsplit : d.factorization q = 3 ∨ 7 ≤ d.factorization q := by
    have hdm := Nat.div_add_mod (d.factorization q) 4
    by_cases hd : d.factorization q / 4 = 0
    · left; omega
    · right; omega
  rcases hsplit with h3 | h7
  · exact h1 d k q hbase h3
  · exact h2 d k q hbase h7

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H4_R1
