module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

-- B0
theorem support_count_sides {m t : ℕ} (B : Fin t ⊕ Fin t → Set (KEdge m)) (v : Fin m) :
    supportCount B v = leftCount B v + rightCount B v := by
  classical
  simp only [supportCount, leftCount, rightCount, Finset.card_filter]
  rw [Fintype.sum_sum_type]

theorem sum_root_count {m t : ℕ} {B : Fin t ⊕ Fin t → Set (KEdge m)}
    (r : ∀ i, RootedSupport (B i)) : (∑ v : Fin m, rootCount r v) = 2 * t := by
  classical
  simp only [rootCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp
  omega

end F15150i6
