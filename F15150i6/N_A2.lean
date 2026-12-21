module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem target_minor_gap {s : ℕ} (hs : 9 ≤ s) :
    ¬ (24 * targetSide s ^ 2 ≤ limitNumerator (baseOrder s) (targetSide s)) := by
  have hbound (m t : ℕ) : limitNumerator m t ≤ 2 * m ^ 3 + 24 * m * t := by
    unfold limitNumerator
    have h1 : m * (m - 1) * (2 * m - 1) ≤ m * m * (2 * m) := by
      gcongr <;> omega
    have h2 : 24 * (m - 1) * t ≤ 24 * m * t := by
      gcongr <;> omega
    nlinarith
  have hp : 0 < s ^ 6 := pow_pos (by omega) _
  have h5 : 9 * s ^ 5 ≤ s ^ 6 := by
    calc
      9 * s ^ 5 ≤ s * s ^ 5 := Nat.mul_le_mul_right _ hs
      _ = s ^ 6 := by ring
  have hb := hbound (baseOrder s) (targetSide s)
  unfold baseOrder targetSide at hb ⊢
  nlinarith

end F15150i6
