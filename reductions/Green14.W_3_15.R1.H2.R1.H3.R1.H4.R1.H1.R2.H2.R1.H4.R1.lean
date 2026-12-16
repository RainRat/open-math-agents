import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1
import Mathlib

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H4.R1
-- Split the finite bit-pattern disjunction into its two disjuncts.

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1_H4_R1

def H1 : Prop := ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = true) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop := ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = true) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H4 := by
  intro h1 h2 c h1' h2' h3' h4' hdisj
  rcases hdisj with ha | hb
  · exact h1 c h1' h2' h3' h4' ha
  · exact h2 c h1' h2' h3' h4' hb

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1_H4_R1
