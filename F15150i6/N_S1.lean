module

public import F15150i6.Defs
public import F15150i6.N_T1
public import F15150i6.N_T2
public import F15150i6.N_B0
public import F15150i6.N_B1
public import F15150i6.N_B2
public import F15150i6.N_B3
public import F15150i6.N_P3

@[expose] public section

namespace F15150i6

-- S1
theorem root_correction_bound {m t : ℕ} {d a b : Fin m → ℕ}
    (hd : ∀ v, d v = a v + b v) (hcap : ∀ v, d v ≤ m - 1)
    (hb : (∑ v, b v) = 2 * t) :
    (∑ v, d v ^ 2) ≤ (∑ v, a v ^ 2) + 4 * (m - 1) * t := by
  have hp : ∀ v, d v ^ 2 ≤ a v ^ 2 + (2 * (m - 1)) * b v := by
    intro v
    have h := Nat.mul_le_mul_right (b v) (hcap v)
    have h' := Nat.mul_le_mul_right (b v) (show a v ≤ m - 1 by have := hd v; have := hcap v; omega)
    nlinarith [hd v]
  calc
    ∑ v, d v ^ 2 ≤ ∑ v, (a v ^ 2 + (2 * (m - 1)) * b v) := Finset.sum_le_sum (fun v _ => hp v)
    _ = (∑ v, a v ^ 2) + 4 * (m - 1) * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb]
      ring

theorem line_minor_bound {m t : ℕ} (hm : 2 ≤ m)
    (h : BipartiteModel (lineGraph m) t) : 24 * t ^ 2 ≤ limitNumerator m t := by
  classical
  obtain ⟨B, hB⟩ := h
  let r : ∀ i, RootedSupport (B i) := fun i => Classical.choice (rooted_support_exists (support_connected (hB.1 i).1 (hB.1 i).2))
  have hc := root_correction_bound (d := supportCount B)
    (a := fun v => (incoming (branchOrientation B r) v).card)
    (b := rootCount r) (branch_orientation_counts hB.2.1 r)
    (support_counts_le hB.2.1) (sum_root_count r)
  have hp := incoming_square_bound hm (branch_orientation_asymmetric hB.2.1 r)
  have hq := count_cross_pairs hB
  simp_rw [← support_count_sides B] at hq
  unfold limitNumerator
  nlinarith

end F15150i6
