import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2
import Mathlib

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R2.H1.R1
-- Split the order-six modulo-seven witness by its residue 3 versus 5.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∃ p ∈ t.primeFactors, p % 7 = 3 ∧ t.factorization p % 6 = 3) →
    7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful →
    (∃ p ∈ t.primeFactors, p % 7 = 5 ∧ t.factorization p % 6 = 3) →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2.H1 := by
  intro h1 h2 t hto ht3 htp ⟨p, hp, hres, hexp⟩
  rcases hres with h3 | h5
  · exact h1 t hto ht3 htp ⟨p, hp, h3, hexp⟩
  · exact h2 t hto ht3 htp ⟨p, hp, h5, hexp⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R2_H1_R1
