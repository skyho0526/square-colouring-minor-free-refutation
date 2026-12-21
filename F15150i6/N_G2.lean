module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem construction_color_lower {m k c : ℕ} (hm : 2 ≤ m)
    (h : squareColorable (labelledConstruction m k) c) : m * k ≤ c := by
  classical
  obtain ⟨f, hf⟩ := h
  let g : Fin m × Fin k → Fin c := fun p => f (constructionLabel m k (Sum.inr p))
  have hg : Function.Injective g := by
    intro p q hpq
    by_contra hne
    have hlabel : constructionLabel m k (Sum.inr p) ≠ constructionLabel m k (Sum.inr q) := by
      intro he
      apply hne
      exact Sum.inr.inj ((constructionLabel m k).injective he)
    have hex : ∃ e : KEdge m, p.1 ∈ (e : Sym2 (Fin m)) ∧ q.1 ∈ (e : Sym2 (Fin m)) := by
      by_cases hp : p.1 = q.1
      · let a : Fin m := ⟨0, by omega⟩
        let b : Fin m := ⟨1, by omega⟩
        have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
        have hx : ∃ x : Fin m, p.1 ≠ x := by
          by_cases hpa : p.1 = a
          · exact ⟨b, by simpa [hpa] using hab⟩
          · exact ⟨a, hpa⟩
        obtain ⟨x, hx⟩ := hx
        let e : KEdge m := ⟨s(p.1, x), by simpa using hx⟩
        exact ⟨e, by simp [e], by simp [e, ← hp]⟩
      · let e : KEdge m := ⟨s(p.1, q.1), by simpa using hp⟩
        exact ⟨e, by simp [e], by simp [e]⟩
    obtain ⟨e, he₁, he₂⟩ := hex
    apply hf _ _ hlabel (Or.inr ⟨constructionLabel m k (Sum.inl e), ?_, ?_⟩) hpq
    · simpa [labelledConstruction, incidenceGraph] using he₁
    · simpa [labelledConstruction, incidenceGraph] using he₂
  simpa using Fintype.card_le_of_injective g hg

end F15150i6
