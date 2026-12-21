module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem incidence_edge_degree {m k : ℕ} (e : KEdge m) :
    ((incidenceGraph m k).neighborSet (.inl e)).ncard = 2 * k := by
  classical
  let S : Set (Fin m × Fin k) := {p | p.1 ∈ (e : Sym2 (Fin m))}
  have h : (incidenceGraph m k).neighborSet (.inl e) = Sum.inr '' S := by
    ext x
    cases x <;> simp [S, incidenceGraph, SimpleGraph.neighborSet]
  rw [h, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hs : S = {v | v ∈ (e : Sym2 (Fin m))} ×ˢ Set.univ := by
    ext p; simp [S]
  rw [hs, Set.ncard_prod]
  have he : ({v | v ∈ (e : Sym2 (Fin m))} : Set (Fin m)).ncard = 2 := by
    have hh : ({v | v ∈ (e : Sym2 (Fin m))} : Set (Fin m)) = ↑(e : Sym2 (Fin m)).toFinset := by
      ext v; simp
    rw [hh, Set.ncard_coe_finset]
    exact Sym2.card_toFinset_of_not_isDiag (e : Sym2 (Fin m))
      ((⊤ : SimpleGraph (Fin m)).not_isDiag_of_mem_edgeSet e.property)
  rw [he]
  simp

theorem incidence_point_degree {m k : ℕ} (p : Fin m × Fin k) :
    ((incidenceGraph m k).neighborSet (.inr p)).ncard = m - 1 := by
  classical
  let S : Set (KEdge m) := {e | p.1 ∈ (e : Sym2 (Fin m))}
  have h : (incidenceGraph m k).neighborSet (.inr p) = Sum.inl '' S := by
    ext x
    cases x <;> simp [S, incidenceGraph, SimpleGraph.neighborSet]
  rw [h, Set.ncard_image_of_injective _ Sum.inl_injective]
  have heq : S.ncard = ((⊤ : SimpleGraph (Fin m)).incidenceSet p.1).ncard := by
    apply Set.ncard_congr (s := S) (t := (⊤ : SimpleGraph (Fin m)).incidenceSet p.1) (fun e _ => (e : Sym2 (Fin m)))
    · simp [S, SimpleGraph.incidenceSet]; aesop
    · intro a b ha hb hab; exact Subtype.ext hab
    · intro b hb
      exact ⟨⟨b, hb.1⟩, hb.2, rfl⟩
  rw [heq, SimpleGraph.ncard_incidenceSet]
  simp

theorem construction_maxDegree {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    maxDegree (labelledConstruction m k) = max (2 * k) (m - 1) := by
  classical
  letI := Fintype.ofFinite (IncidenceVertex m k)
  have hi : (labelledConstruction m k).maxDegree = (incidenceGraph m k).maxDegree :=
    (SimpleGraph.Iso.comap (constructionLabel m k).symm (incidenceGraph m k)).maxDegree_eq
  change (labelledConstruction m k).maxDegree = _
  rw [hi]
  have hd (v : IncidenceVertex m k) : (incidenceGraph m k).degree v =
      match v with | .inl _ => 2 * k | .inr _ => m - 1 := by
    rw [← SimpleGraph.ncard_neighborSet]
    cases v with
    | inl e => exact incidence_edge_degree e
    | inr p => exact incidence_point_degree p
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [hd]
    cases v <;> simp
  · apply max_le
    · let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨1, by omega⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
      let e : KEdge m := ⟨s(a,b), by simpa using hab⟩
      have h := (incidenceGraph m k).degree_le_maxDegree (.inl e)
      simpa [hd] using h
    · let p : Fin m × Fin k := (⟨0, by omega⟩, ⟨0, by omega⟩)
      have h := (incidenceGraph m k).degree_le_maxDegree (.inr p)
      simpa [hd] using h

end F15150i6
