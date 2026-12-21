module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

lemma aux_T1_edge {m : ℕ} {F : Set (KEdge m)} (e : KEdge m) (he : e ∈ F)
    (x y : edgeSupport F) (hx : x.val ∈ (e : Sym2 (Fin m)))
    (hy : y.val ∈ (e : Sym2 (Fin m))) : (supportGraph F).Reachable x y := by
  classical
  by_cases h : x = y
  · subst y; exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    change (SimpleGraph.fromEdgeSet (Subtype.val '' F)).Adj x.val y.val
    rw [SimpleGraph.fromEdgeSet_adj]
    constructor
    · obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
      have hy' : y.val = x.val ∨ y.val = z := by simpa [hz] using hy
      rcases hy' with hxy | hyz
      · exact (h (Subtype.ext hxy.symm)).elim
      · refine ⟨e, he, ?_⟩
        simpa [hyz] using hz
    · intro hxy; exact h (Subtype.ext hxy)

lemma aux_T1_path {m : ℕ} {F : Set (KEdge m)} {a b : F}
    (h : ((lineGraph m).induce F).Reachable a b) :
    ∀ (x y : edgeSupport F), x.val ∈ (a.val : Sym2 (Fin m)) →
      y.val ∈ (b.val : Sym2 (Fin m)) → (supportGraph F).Reachable x y := by
  induction (SimpleGraph.reachable_iff_reflTransGen _ _).mp h with
  | refl =>
      intro x y hx hy
      exact aux_T1_edge _ a.property x y hx hy
  | @tail b c hab hbc ih =>
      intro x y hx hy
      have hbc' := SimpleGraph.lineGraph_adj_iff_exists.mp hbc
      obtain ⟨v, hvb, hvc⟩ := hbc'.2
      let z : edgeSupport F := ⟨v, ⟨b.val, b.property, hvb⟩⟩
      exact (ih ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab) x z hx hvb).trans (aux_T1_edge _ c.property z y hvc hy)

theorem support_connected {m : ℕ} {F : Set (KEdge m)} (hn : F.Nonempty)
    (hc : ((lineGraph m).induce F).Preconnected) : (supportGraph F).Connected := by
  classical
  obtain ⟨e, he⟩ := hn
  have hex : ∃ x, x ∈ (e : Sym2 (Fin m)) := by
    induction (e : Sym2 (Fin m)) using Sym2.inductionOn with
    | _ a b => exact ⟨a, by simp⟩
  obtain ⟨x, hx⟩ := hex
  letI : Nonempty (edgeSupport F) := ⟨⟨x, e, he, hx⟩⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨a, ha, hxa⟩ := x.property
  obtain ⟨b, hb, hyb⟩ := y.property
  exact aux_T1_path (hc ⟨a, ha⟩ ⟨b, hb⟩) x y hxa hyb

end F15150i6
