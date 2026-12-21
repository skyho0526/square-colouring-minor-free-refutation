module

public import F15150i6.Defs
public import F15150i6.N_G1
public import F15150i6.N_G2
public import F15150i6.N_A1
public import F15150i6.N_A3

@[expose] public section

namespace F15150i6

theorem construction_color_obstruction {s : ℕ} (hs : 9 ≤ s) (hm : 2 ≤ baseOrder s) (D₀ : ℕ) :
    ∃ k : ℕ, D₀ ≤ maxDegree (labelledConstruction (baseOrder s) k) ∧
      ∀ c : ℕ, (c : ℝ) ≤ (1 + (1 : ℝ) / 10) * (targetSide s : ℝ) ^ ((2 : ℝ) / 3) *
        maxDegree (labelledConstruction (baseOrder s) k) →
        ¬ squareColorable (labelledConstruction (baseOrder s) k) c := by
  obtain ⟨hk, hmk, hD⟩ := copies_parameters (baseOrder s) D₀
  have hdeg : maxDegree (labelledConstruction (baseOrder s) (copies (baseOrder s) D₀)) =
      2 * copies (baseOrder s) D₀ := by
    rw [construction_maxDegree hm hk, max_eq_left hmk]
  refine ⟨copies (baseOrder s) D₀, ?_, ?_⟩
  · simpa [hdeg] using hD
  · intro c hc hcolor
    rw [hdeg] at hc
    have hlower : ((baseOrder s * copies (baseOrder s) D₀ : ℕ) : ℝ) ≤ (c : ℝ) :=
      Nat.cast_le.mpr (construction_color_lower hm hcolor)
    have hgap := target_color_gap hs hk
    exact (not_lt_of_ge (le_trans hlower hc)) hgap

end F15150i6
