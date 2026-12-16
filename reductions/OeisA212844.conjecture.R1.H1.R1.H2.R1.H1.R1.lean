import OMAReductions.R_OeisA212844_conjecture_R1_H1_R1_H2_R1
import Mathlib

open OeisA212844

-- Reduction OeisA212844.conjecture.R1.H1.R1.H2.R1.H1.R1
-- Split h % 8 = 1 into the two residue classes h % 16 ∈ {1, 9}.

namespace OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ h : ℕ, Odd h → 300 < h → h % 16 = 1 →
  ¬ (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r) →
  (¬ h+4 ∣ 2^(h+4)+1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ OeisA212844.a m = 2^v*h) →
  ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = h

def H2 : Prop := ∀ h : ℕ, Odd h → 300 < h → h % 16 = 9 →
  ¬ (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r) →
  (¬ h+4 ∣ 2^(h+4)+1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ OeisA212844.a m = 2^v*h) →
  ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h ho h300 hmod8 hno hdiv hpre
  have hcases : h % 16 = 1 ∨ h % 16 = 9 := by
    obtain ⟨k, hk⟩ := ho
    omega
  rcases hcases with hm | hm
  · exact h1 h ho h300 hm hno hdiv hpre
  · exact h2 h ho h300 hm hno hdiv hpre

end OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1_H1_R1
