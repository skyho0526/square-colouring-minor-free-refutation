module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

-- A3
theorem target_rpow {s : ℕ} (hs : 9 ≤ s) :
    (targetSide s : ℝ) ^ ((2 : ℝ) / 3) = 9 * (s : ℝ) ^ 2 := by
  have hbase : (targetSide s : ℝ) = (3 * (s : ℝ)) ^ 3 := by
    simp only [targetSide, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring
  rw [hbase, ← Real.rpow_natCast_mul (by positivity) 3]
  norm_num [Real.rpow_natCast]
  ring

theorem target_color_gap {s k : ℕ} (hs : 9 ≤ s) (hk : 1 ≤ k) :
    (1 + (1 : ℝ) / 10) * (targetSide s : ℝ) ^ ((2 : ℝ) / 3) * (2 * k : ℕ) <
      ((baseOrder s * k : ℕ) : ℝ) := by
  rw [target_rpow hs]
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < (s : ℝ) ^ 2 * k := mul_pos (sq_pos_of_pos hs') hk'
  simp only [baseOrder, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  nlinarith

end F15150i6
