module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem count_cross_pairs {m t : ℕ} {B : Fin t ⊕ Fin t → Set (KEdge m)}
    (hB : IsBranchFamily (lineGraph m) (completeBipartiteGraph (Fin t) (Fin t)) B) :
    4 * t ^ 2 ≤ ∑ v : Fin m, (leftCount B v + rightCount B v) ^ 2 := by
  classical
  have hc : ∀ i j : Fin t, ∃ v : Fin m, v ∈ edgeSupport (B (.inl i)) ∧ v ∈ edgeSupport (B (.inr j)) := by
    intro i j
    obtain ⟨e, he, f, hf, hadj⟩ := hB.2.2 (.inl i) (.inr j) (by simp [completeBipartiteGraph])
    obtain ⟨_, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    exact ⟨v, ⟨e, he, hv⟩, ⟨f, hf, hw⟩⟩
  let P (v : Fin m) := {i : Fin t // v ∈ edgeSupport (B (.inl i))} × {j : Fin t // v ∈ edgeSupport (B (.inr j))}
  let f : (Fin t × Fin t) → Σ v, P v := fun p => ⟨Classical.choose (hc p.1 p.2), ⟨⟨p.1, (Classical.choose_spec (hc p.1 p.2)).1⟩, ⟨p.2, (Classical.choose_spec (hc p.1 p.2)).2⟩⟩⟩
  have hi : Function.Injective f := by
    intro a b h
    have h1 := congrArg (fun x : Σ v, P v => x.2.1.1) h
    have h2 := congrArg (fun x : Σ v, P v => x.2.2.1) h
    exact Prod.ext h1 h2
  have hcard : t ^ 2 ≤ ∑ v : Fin m, leftCount B v * rightCount B v := by
    have h := Fintype.card_le_of_injective f hi
    simpa [P, Fintype.card_sigma, Fintype.card_prod, Fintype.card_subtype, leftCount, rightCount, supportCount, pow_two] using h
  calc
    4 * t ^ 2 ≤ 4 * ∑ v : Fin m, leftCount B v * rightCount B v := Nat.mul_le_mul_left 4 hcard
    _ = ∑ v : Fin m, 4 * (leftCount B v * rightCount B v) := Finset.mul_sum _ _ _
    _ ≤ ∑ v : Fin m, (leftCount B v + rightCount B v) ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      nlinarith [sq_nonneg ((leftCount B v : ℤ) - rightCount B v)]

end F15150i6
