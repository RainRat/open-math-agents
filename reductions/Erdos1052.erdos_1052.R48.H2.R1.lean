import OMAReductions.R_Erdos1052_erdos_1052_R48
import Mathlib

-- Reduction Erdos1052.erdos_1052.R48.H2.R1
-- Split the uniform prime-factor bound for unitary perfect numbers by parity of n.

namespace OMA.R_Erdos1052_erdos_1052_R48_H2_R1

def H1 : Prop := ∃ k : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n → Even n → n.primeFactors.card ≤ k

def H2 : Prop := ∃ k : ℕ, ∀ n : ℕ,
  Erdos1052.IsUnitaryPerfect n → Odd n → n.primeFactors.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R48.H2 := by
  intro h1 h2
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨max k1 k2, fun n hn => ?_⟩
  by_cases he : Even n
  · exact le_trans (hk1 n hn he) (le_max_left _ _)
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    exact le_trans (hk2 n hn ho) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R48_H2_R1
