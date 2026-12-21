module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem tenth_pos : (0 : ℝ) < 1 / 10 := by
  norm_num

theorem seed_parameters (t₀ : ℕ) :
    9 ≤ seed t₀ ∧ t₀ ≤ targetSide (seed t₀) ∧ 2 ≤ baseOrder (seed t₀) ∧
      baseOrder (seed t₀) - 1 < targetSide (seed t₀) := by
  have hs : 9 ≤ seed t₀ := le_max_left _ _
  have ht : t₀ ≤ seed t₀ := le_max_right _ _
  have hp : seed t₀ ≤ (seed t₀)^2 := by nlinarith
  have hq : (seed t₀)^2 ≤ (seed t₀)^3 := by
    nlinarith [sq_nonneg ((seed t₀ : ℤ) - 1)]
  unfold targetSide baseOrder
  omega

theorem copies_parameters (m D : ℕ) :
    1 ≤ copies m D ∧ m - 1 ≤ 2 * copies m D ∧ D ≤ 2 * copies m D := by
  unfold copies
  have h1 : 1 ≤ max 1 (max (m / 2) ((D + 1) / 2)) := le_max_left _ _
  have h2 : m / 2 ≤ max 1 (max (m / 2) ((D + 1) / 2)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : (D + 1) / 2 ≤ max 1 (max (m / 2) ((D + 1) / 2)) := le_trans (le_max_right _ _) (le_max_right _ _)
  omega

end F15150i6
