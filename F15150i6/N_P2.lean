module

public import F15150i6.Defs
public import F15150i6.N_P1

@[expose] public section

namespace F15150i6

theorem incoming_subsets_bound {m : ℕ} {R : Fin m → Fin m → Prop} (hR : asymmetric R)
    (j : ℕ) : (∑ v : Fin m, (incoming R v).card.choose j) ≤ m.choose (j + 1) := by
  classical
  let A : Finset (Σ _ : Fin m, Finset (Fin m)) :=
    Finset.univ.sigma (fun v => (incoming R v).powersetCard j)
  let B := (Finset.univ : Finset (Fin m)).powersetCard (j + 1)
  have h : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun x => insert x.1 x.2)
    · intro x hx
      have hx' := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2)
      have hn : x.1 ∉ x.2 := by
        intro hv
        have hr : R x.1 x.1 := by simpa [incoming] using hx'.1 hv
        exact hR _ _ hr hr
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hn, hx'.2]⟩
    · intro x hx y hy he
      have hx' := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).1
      have hy' := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hy).2).1
      obtain ⟨hv, hs⟩ := incoming_insert_injective hR hx' hy' he
      cases x with
      | mk xv xs =>
        cases y with
        | mk yv ys =>
          simp only at hv hs
          cases hv
          cases hs
          rfl
  simpa [A, B, Finset.card_sigma, Finset.card_powersetCard] using h

end F15150i6
