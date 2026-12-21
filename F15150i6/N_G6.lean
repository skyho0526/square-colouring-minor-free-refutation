module

public import F15150i6.Defs
public import F15150i6.N_C5

@[expose] public section

namespace F15150i6

theorem aux_G6_pullback {V W U : Type*} {G : SimpleGraph V} {Q : SimpleGraph W}
    {H : SimpleGraph U} (e : G ≃g Q) (h : BranchModel Q H) : BranchModel G H := by
  obtain ⟨B, hn, hd, ha⟩ := h
  refine ⟨fun i => e ⁻¹' B i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := (hn i).1
      exact ⟨e.symm v, by simpa using hv⟩
    · exact ((e.induce e.toEquiv.bijective.bijOn_preimage).preconnected_iff).2 (hn i).2
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (Set.disjoint_left.mp (hd hij)) hx hy
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := ha i j hij
    refine ⟨e.symm u, ?_, e.symm v, ?_, ?_⟩
    · simpa using hu
    · simpa using hv
    · exact (e.symm.map_rel_iff).2 huv

theorem construction_minor_iff {m k t : ℕ} :
    hasBipartiteMinor (labelledConstruction m k) t ↔ BipartiteModel (incidenceGraph m k) t := by
  let e : labelledConstruction m k ≃g incidenceGraph m k :=
    SimpleGraph.Iso.comap (constructionLabel m k).symm (incidenceGraph m k)
  change ContractionMinor (labelledConstruction m k) _ ↔ BranchModel (incidenceGraph m k) _
  rw [← branch_model_iff_contraction_minor]
  exact ⟨aux_G6_pullback e.symm, aux_G6_pullback e⟩

end F15150i6
