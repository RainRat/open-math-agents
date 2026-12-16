import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1
import Mathlib

open OeisA212844

-- Reduction OeisA212844.conjecture.R1.H2.R1.H1.R1
-- Split H1 by the value of v: 1, 2, 3, or >= 4.

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H1_R1

def H1 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    2^(2^v+2-v) ≤ h →
    ¬ (v = 1 ∧ ∃ t : ℕ, 2 ≤ t ∧ h = 5^t-2) →
    ¬ (v = 3 ∧ ∃ t : ℕ, 3 ≤ t ∧ h = (9^t+1)/2) →
    v = 1 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H2 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    2^(2^v+2-v) ≤ h →
    ¬ (v = 1 ∧ ∃ t : ℕ, 2 ≤ t ∧ h = 5^t-2) →
    ¬ (v = 3 ∧ ∃ t : ℕ, 3 ≤ t ∧ h = (9^t+1)/2) →
    v = 2 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H3 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    2^(2^v+2-v) ≤ h →
    ¬ (v = 1 ∧ ∃ t : ℕ, 2 ≤ t ∧ h = 5^t-2) →
    ¬ (v = 3 ∧ ∃ t : ℕ, 3 ≤ t ∧ h = (9^t+1)/2) →
    v = 3 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H4 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    2^(2^v+2-v) ≤ h →
    ¬ (v = 1 ∧ ∃ t : ℕ, 2 ≤ t ∧ h = 5^t-2) →
    ¬ (v = 3 ∧ ∃ t : ℕ, 3 ≤ t ∧ h = (9^t+1)/2) →
    4 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 h v ho h13 hv0 h300 hbound hnot1 hnot3
  have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v := by omega
  rcases hv_cases with hv | hv | hv | hv
  · exact h1 h v ho h13 hv0 h300 hbound hnot1 hnot3 hv
  · exact h2 h v ho h13 hv0 h300 hbound hnot1 hnot3 hv
  · exact h3 h v ho h13 hv0 h300 hbound hnot1 hnot3 hv
  · exact h4 h v ho h13 hv0 h300 hbound hnot1 hnot3 hv

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H1_R1
