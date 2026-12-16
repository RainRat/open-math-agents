import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.H2.R1
-- Discharge the all-even-exponent case from the valuation sum condition and split odd-exponent count.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2_H2_R1

def H1 : Prop := ∀ d : ℕ, Odd d →
  (∀ q : ℕ, q.Prime → q ∣ d → 2 ≤ d.factorization q) →
  (∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1)) =
    d.primeFactors.card + 1 →
  (d.primeFactors.filter (fun p => Odd (d.factorization p))).card = 1 →
  (σ 1 d) / 2 ^ padicValNat 2 (σ 1 d) ≠
    OeisA63880.usigma d / 2 ^ padicValNat 2 (OeisA63880.usigma d)

def H2 : Prop := ∀ d : ℕ, Odd d →
  (∀ q : ℕ, q.Prime → q ∣ d → 2 ≤ d.factorization q) →
  (∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1)) =
    d.primeFactors.card + 1 →
  2 ≤ (d.primeFactors.filter (fun p => Odd (d.factorization p))).card →
  (σ 1 d) / 2 ^ padicValNat 2 (σ 1 d) ≠
    OeisA63880.usigma d / 2 ^ padicValNat 2 (OeisA63880.usigma d)

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 d hd hpow hsum
  by_cases hodd : ∃ p ∈ d.primeFactors, Odd (d.factorization p)
  · have hpos : 1 ≤ (d.primeFactors.filter (fun p => Odd (d.factorization p))).card := by
      obtain ⟨p, hpF, hpodd⟩ := hodd
      have hmem : p ∈ d.primeFactors.filter (fun p => Odd (d.factorization p)) :=
        Finset.mem_filter.mpr ⟨hpF, hpodd⟩
      exact Finset.card_pos.mpr ⟨p, hmem⟩
    by_cases hc1 : (d.primeFactors.filter (fun p => Odd (d.factorization p))).card = 1
    · exact h1 d hd hpow hsum hc1
    · have hge2 : 2 ≤ (d.primeFactors.filter (fun p => Odd (d.factorization p))).card := by omega
      exact h2 d hd hpow hsum hge2
  · push Not at hodd
    have hzero : ∀ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1) = 0 := by
      intro p hp
      have heven : Even (d.factorization p) := Nat.not_odd_iff_even.mp (hodd p hp)
      apply padicValNat.eq_zero_of_not_dvd
      intro h2dvd
      rcases heven with ⟨k, hk⟩
      rw [hk] at h2dvd
      omega
    have hsum0 : ∑ p ∈ d.primeFactors, padicValNat 2 (d.factorization p + 1) = 0 :=
      Finset.sum_eq_zero hzero
    omega

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2_H2_R1
