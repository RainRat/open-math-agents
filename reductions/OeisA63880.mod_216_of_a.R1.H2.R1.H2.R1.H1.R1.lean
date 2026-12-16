import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H2.R1.H2.R1.H1.R1
-- Split the high-exponent prime in the N-case pure leaf by whether it is 3.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m k q : ℕ, Odd m → 5 ≤ k → Odd k →
  let N := 2 ^ k - 1
  N * σ 1 m = (N + 3) * usigma m → N ∣ usigma m → N + 3 ∣ σ 1 m →
  q.Prime → q ∣ m → m.factorization q % 8 = 3 → N / 3 + 2 ≤ q →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → N / 3 + 1 ≤ p) →
  5 ≤ m.factorization 3 → False

def H2 : Prop := ∀ m k q : ℕ, Odd m → 5 ≤ k → Odd k →
  let N := 2 ^ k - 1
  N * σ 1 m = (N + 3) * usigma m → N ∣ usigma m → N + 3 ∣ σ 1 m →
  q.Prime → q ∣ m → m.factorization q % 8 = 3 → N / 3 + 2 ≤ q →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) →
  (∀ p : ℕ, p.Prime → p ∣ m → 2 ≤ m.factorization p → N / 3 + 1 ≤ p) →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ q ∧ p ≠ 3 ∧ 5 ≤ m.factorization p) → False

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m k q ho hk5 hko
  dsimp only
  intro hMeq hMdvd hM1dvd hqp hqd hq8 hqM hmod4 hpge hex
  rcases hex with ⟨p, hpp, hpm, hpq, hp5⟩
  by_cases hp3 : p = 3
  · subst p
    exact h1 m k q ho hk5 hko hMeq hMdvd hM1dvd hqp hqd hq8 hqM hmod4 hpge hp5
  · exact h2 m k q ho hk5 hko hMeq hMdvd hM1dvd hqp hqd hq8 hqM hmod4 hpge
      ⟨p, hpp, hpm, hpq, hp3, hp5⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1_H1_R1
