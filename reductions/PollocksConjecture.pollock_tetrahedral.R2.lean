import FormalConjectures.Wikipedia.PollocksConjecture

/-!
Reduction of Pollock's tetrahedral conjecture into a finite initial segment
and the remaining large range.

H1 is already proved in the matching step PR: every N <= 2000 is a sum of at
most five tetrahedral numbers, by a segmented kernel-checked witness table.
H2 (N > 2000) remains open.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R2

open PollocksConjecture

/-- The finite initial segment. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 2000 → ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i)

/-- The remaining large range. -/
def H2 : Prop :=
  ∀ N : ℕ, 2000 < N → ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i)

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral := by
  intro h1 h2 N
  by_cases hN : N ≤ 2000
  · exact h1 N hN
  · exact h2 N (by omega)

end OMA.R_PollocksConjecture_pollock_tetrahedral_R2
