module

public import F15150i6.Defs
public import F15150i6.N_C4b

@[expose] public section

namespace F15150i6

theorem point_has_internal_edge_neighbor {m k : ℕ} {S : Set (IncidenceVertex m k)}
    (hc : ((incidenceGraph m k).induce S).Preconnected) (hn : (edgeProjection S).Nonempty)
    {p : Fin m × Fin k} (hp : Sum.inr p ∈ S) :
    ∃ e ∈ edgeProjection S, (incidenceGraph m k).Adj (.inr p) (.inl e) := by
  obtain ⟨e, he⟩ := hn
  obtain ⟨w⟩ := hc ⟨Sum.inr p, hp⟩ ⟨Sum.inl e, he⟩
  have hne : (⟨Sum.inr p, hp⟩ : S) ≠ ⟨Sum.inl e, he⟩ := by intro h; have := congrArg Subtype.val h; simp at this
  obtain ⟨v, hv, w', hw⟩ := w.exists_eq_cons_of_ne hne
  obtain ⟨v, hvS⟩ := v
  cases v with
  | inl f => exact ⟨f, hvS, hv⟩
  | inr q => exact False.elim hv

theorem edge_projection_preconnected {m k : ℕ} {S : Set (IncidenceVertex m k)}
    (hc : ((incidenceGraph m k).induce S).Preconnected) :
    ((lineGraph m).induce (edgeProjection S)).Preconnected := by
  classical
  by_cases hn : (edgeProjection S).Nonempty
  · let f : S → edgeProjection S := fun x =>
      match h : x.1 with
      | .inl e => ⟨e, by change Sum.inl e ∈ S; rw [← h]; exact x.2⟩
      | .inr p => ⟨Classical.choose (point_has_internal_edge_neighbor hc hn (h ▸ x.2)),
          (Classical.choose_spec (point_has_internal_edge_neighbor hc hn (h ▸ x.2))).1⟩
    have hf (e : KEdge m) (he : Sum.inl e ∈ S) : f ⟨Sum.inl e, he⟩ = ⟨e, he⟩ := by rfl
    have hs : Function.Surjective f := by
      intro ⟨e, he⟩
      exact ⟨⟨Sum.inl e, he⟩, hf e he⟩
    apply preconnected_of_weak_map hs _ hc
    intro x y hxy
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    cases x with
    | inl e =>
      cases y with
      | inl d => exact False.elim hxy
      | inr p =>
        by_cases h : f ⟨Sum.inl e, hx⟩ = f ⟨Sum.inr p, hy⟩
        · exact Or.inl h
        · right
          apply SimpleGraph.lineGraph_adj_iff_exists.mpr
          refine ⟨fun heq => h (Subtype.ext heq), p.1, ?_, ?_⟩
          · exact hxy
          · exact (Classical.choose_spec (point_has_internal_edge_neighbor hc hn hy)).2
    | inr p =>
      cases y with
      | inl e =>
        by_cases h : f ⟨Sum.inr p, hx⟩ = f ⟨Sum.inl e, hy⟩
        · exact Or.inl h
        · right
          apply SimpleGraph.lineGraph_adj_iff_exists.mpr
          refine ⟨fun heq => h (Subtype.ext heq), p.1, ?_, ?_⟩
          · exact (Classical.choose_spec (point_has_internal_edge_neighbor hc hn hx)).2
          · exact hxy
      | inr q => exact False.elim hxy
  · intro x
    exact False.elim (hn ⟨x.1, x.2⟩)

end F15150i6
