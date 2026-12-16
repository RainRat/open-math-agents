import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H2_R1
import Mathlib

open OeisA212844

-- Reduction OeisA212844.conjecture.R1.H2.R1.H2.R1.H2.R1
-- Split the leaf by h modulo 8.

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ h v : ℕ, Odd h → 19 ≤ h → 5 ≤ v → 300 < 2^v*h →
    2*h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    (∀ m : ℕ, Odd m → h < m → m ∣ 2^(2^v+2-v)-h → ¬ 2^(2^v*(m-1)) ≡ 1 [MOD m]) →
    h % 8 = 1 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H2 : Prop := ∀ h v : ℕ, Odd h → 19 ≤ h → 5 ≤ v → 300 < 2^v*h →
    2*h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    (∀ m : ℕ, Odd m → h < m → m ∣ 2^(2^v+2-v)-h → ¬ 2^(2^v*(m-1)) ≡ 1 [MOD m]) →
    h % 8 = 3 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H3 : Prop := ∀ h v : ℕ, Odd h → 19 ≤ h → 5 ≤ v → 300 < 2^v*h →
    2*h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    (∀ m : ℕ, Odd m → h < m → m ∣ 2^(2^v+2-v)-h → ¬ 2^(2^v*(m-1)) ≡ 1 [MOD m]) →
    h % 8 = 5 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

def H4 : Prop := ∀ h v : ℕ, Odd h → 19 ≤ h → 5 ≤ v → 300 < 2^v*h →
    2*h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    (∀ m : ℕ, Odd m → h < m → m ∣ 2^(2^v+2-v)-h → ¬ 2^(2^v*(m-1)) ≡ 1 [MOD m]) →
    h % 8 = 7 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 h v ho h19 hv h300 hgt hp hmod
  have hcases : h % 8 = 1 ∨ h % 8 = 3 ∨ h % 8 = 5 ∨ h % 8 = 7 := by
    obtain ⟨k, hk⟩ := ho
    omega
  rcases hcases with hm | hm | hm | hm
  · exact h1 h v ho h19 hv h300 hgt hp hmod hm
  · exact h2 h v ho h19 hv h300 hgt hp hmod hm
  · exact h3 h v ho h19 hv h300 hgt hp hmod hm
  · exact h4 h v ho h19 hv h300 hgt hp hmod hm

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R1_H2_R1
