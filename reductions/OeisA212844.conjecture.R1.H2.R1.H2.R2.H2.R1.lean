import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H2_R2
import Mathlib

open OeisA212844

-- Reduction OeisA212844.conjecture.R1.H2.R1.H2.R2.H2.R1
-- Split the leaf by h modulo 8.

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    h % 8 = 1 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^(s+2)*h

def H2 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    h % 8 = 3 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^(s+2)*h

def H3 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    h % 8 = 5 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^(s+2)*h

def H4 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    h % 8 = 7 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^(s+2)*h

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 h s ho h13 h19 h21 h1le
  dsimp only
  intro h300 hlt hp hnprime hper
  have hcases : h % 8 = 1 ∨ h % 8 = 3 ∨ h % 8 = 5 ∨ h % 8 = 7 := by
    obtain ⟨k, hk⟩ := ho; omega
  rcases hcases with hm | hm | hm | hm
  · exact h1 h s ho h13 h19 h21 h1le h300 hlt hp hnprime hper hm
  · exact h2 h s ho h13 h19 h21 h1le h300 hlt hp hnprime hper hm
  · exact h3 h s ho h13 h19 h21 h1le h300 hlt hp hnprime hper hm
  · exact h4 h s ho h13 h19 h21 h1le h300 hlt hp hnprime hper hm

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1
