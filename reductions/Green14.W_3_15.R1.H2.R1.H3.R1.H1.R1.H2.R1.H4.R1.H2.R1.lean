import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1
-- Split the finite bit-pattern disjunction into its two disjuncts.

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop := ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop := ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 c h1' h2' h3' h4' h5' h6' hdisj
  rcases hdisj with ha | hb
  · exact h1 c h1' h2' h3' h4' h5' h6' ha
  · exact h2 c h1' h2' h3' h4' h5' h6' hb

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
