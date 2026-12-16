import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R2.H2.R1
-- Split the residue-six witness at exponent 7 versus exponent greater than 7.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∀ p ∈ t.primeFactors, (p % 7 = 3 ∨ p % 7 = 5) →
      t.factorization p % 6 ≠ 3) →
    (∃ p ∈ t.primeFactors,
      p % 7 = 6 ∧ Odd (t.factorization p) ∧ 7 ∣ t.factorization p ∧
        t.factorization p = 7) →
    7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∀ p ∈ t.primeFactors, (p % 7 = 3 ∨ p % 7 = 5) →
      t.factorization p % 6 ≠ 3) →
    (∃ p ∈ t.primeFactors,
      p % 7 = 6 ∧ Odd (t.factorization p) ∧ 7 ∣ t.factorization p ∧
        7 < t.factorization p) →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2.H2 := by
  intro h1 h2 t hto ht3 htp hno hex
  rcases hex with ⟨p, hp, hp6, heodd, hdvd⟩
  by_cases h7 : t.factorization p = 7
  · exact h1 t hto ht3 htp hno ⟨p, hp, hp6, heodd, hdvd, h7⟩
  · have hgt : 7 < t.factorization p := by
      rcases hdvd with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h
        subst c
        rw [Nat.mul_zero] at hc
        obtain ⟨k, hk⟩ := heodd
        omega
      have hc1 : c ≠ 1 := by
        intro h
        subst c
        rw [Nat.mul_one] at hc
        exact h7 hc
      omega
    exact h2 t hto ht3 htp hno ⟨p, hp, hp6, heodd, hdvd, hgt⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2_H2_R1
