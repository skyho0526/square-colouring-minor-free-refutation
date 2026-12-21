module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem incoming_insert_injective {m : ℕ} {R : Fin m → Fin m → Prop} (hR : asymmetric R)
    {v w : Fin m} {s q : Finset (Fin m)}
    (hs : s ⊆ incoming R v) (hq : q ⊆ incoming R w)
    (he : insert v s = insert w q) : v = w ∧ s = q := by
  classical
  have hv : v ∉ s := by
    intro h
    have : R v v := by simpa [incoming] using hs h
    exact hR v v this this
  have hw : w ∉ q := by
    intro h
    have : R w w := by simpa [incoming] using hq h
    exact hR w w this this
  have hvw : v = w := by
    by_contra hn
    have hvq : v ∈ q := by
      have : v ∈ insert w q := he ▸ Finset.mem_insert_self v s
      simpa [hn] using this
    have hws : w ∈ s := by
      have : w ∈ insert v s := he.symm ▸ Finset.mem_insert_self w q
      simpa [Ne.symm hn] using this
    have h₁ : R v w := by simpa [incoming] using hq hvq
    have h₂ : R w v := by simpa [incoming] using hs hws
    exact hR v w h₁ h₂
  subst w
  refine ⟨rfl, ?_⟩
  ext x
  have hx := Finset.ext_iff.mp he x
  simp only [Finset.mem_insert] at hx
  by_cases h : x = v
  · subst x
    simp [hv, hw]
  · simpa [h] using hx

end F15150i6
