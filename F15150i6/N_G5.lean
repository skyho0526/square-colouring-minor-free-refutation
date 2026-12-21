module

public import F15150i6.Defs
public import F15150i6.N_G3
public import F15150i6.N_G4

@[expose] public section

namespace F15150i6

lemma aux_G5_cross {m k : ℕ} {S T : Set (IncidenceVertex m k)}
    (hd : Disjoint S T) (hc : ((incidenceGraph m k).induce T).Preconnected)
    (hn : (edgeProjection T).Nonempty) {e : KEdge m} {p : Fin m × Fin k}
    (he : Sum.inl e ∈ S) (hp : Sum.inr p ∈ T)
    (ha : (incidenceGraph m k).Adj (.inl e) (.inr p)) :
    ∃ a ∈ edgeProjection S, ∃ b ∈ edgeProjection T, (lineGraph m).Adj a b := by
  obtain ⟨f, hf, hfp⟩ := point_has_internal_edge_neighbor hc hn hp
  have hne : e ≠ f := by
    intro h
    subst f
    exact Set.disjoint_left.mp hd he hf
  refine ⟨e, he, f, hf, ?_⟩
  apply (SimpleGraph.lineGraph_adj_iff_exists).2
  exact ⟨hne, p.1, ha, hfp⟩

-- G5
theorem incidence_minor_projects {m k t : ℕ} (ht : m - 1 < t)
    (h : BipartiteModel (incidenceGraph m k) t) : BipartiteModel (lineGraph m) t := by
  obtain ⟨B, hB⟩ := h
  have hn := branch_contains_edge_vertex ht hB
  refine ⟨fun i => edgeProjection (B i), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨hn i, edge_projection_preconnected (hB.1 i).2⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro e hei hej
    exact Set.disjoint_left.mp (hB.2.1 hij) hei hej
  · intro i j hij
    have hne : i ≠ j := (completeBipartiteGraph (Fin t) (Fin t)).ne_of_adj hij
    obtain ⟨u, hu, v, hv, huv⟩ := hB.2.2 i j hij
    cases u with
    | inl e =>
      cases v with
      | inl f => exact False.elim huv
      | inr p => exact aux_G5_cross (hB.2.1 hne) (hB.1 j).2 (hn j) hu hv huv
    | inr p =>
      cases v with
      | inl e =>
        obtain ⟨a, ha, b, hb, hab⟩ := aux_G5_cross (hB.2.1 hne.symm) (hB.1 i).2 (hn i) hv hu huv.symm
        exact ⟨b, hb, a, ha, hab.symm⟩
      | inr q => exact False.elim huv

end F15150i6
