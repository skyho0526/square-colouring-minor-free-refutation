module

public import F15150i6.Defs
public import F15150i6.N_C2
public import F15150i6.N_C3
public import F15150i6.N_C4a
public import F15150i6.N_C4b

@[expose] public section

namespace F15150i6

theorem contract_connected_fibers {X : FiniteGraph} {W : Type} {H : SimpleGraph W}
    {f : Fin X.1 → W} (hF : ConnectedFibers X.2 f) (hQ : X.2.map f = H) :
    ∃ Y : FiniteGraph, Relation.ReflTransGen EdgeContraction X Y ∧
      Nonempty (Y.2 ≃g H) := by
  classical
  induction X using (measure fun X : FiniteGraph => X.1).wf.induction with
  | h X ih =>
    by_cases hi : Function.Injective f
    · have hs : Function.Surjective f := by
        intro w
        haveI : Nonempty (f ⁻¹' {w}) := (hF w).nonempty
        obtain ⟨x⟩ := ‹Nonempty (f ⁻¹' {w})›
        exact ⟨x.1, x.2⟩
      let e : Fin X.1 ≃ W := Equiv.ofBijective f ⟨hi, hs⟩
      refine ⟨X, Relation.ReflTransGen.refl, ?_⟩
      rw [← hQ]
      exact ⟨SimpleGraph.Iso.map e X.2⟩
    · obtain ⟨Y, p, g, he, hlt, hp, hm, hcomp⟩ := fiber_contraction_step hF hi
      have hf : ConnectedFibers Y.2 g := by
        rw [← hm]
        apply connected_fibers_descend hp
        rw [hcomp]
        exact hF
      have hmap : Y.2.map g = H := by
        rw [← hm, SimpleGraph.map_map, hcomp, hQ]
      obtain ⟨Z, hz, hiso⟩ := ih Y hlt hf hmap
      exact ⟨Z, (Relation.ReflTransGen.single he).trans hz, hiso⟩

theorem branch_model_iff_contraction_minor {n : ℕ} {W : Type} [Finite W]
    (G : SimpleGraph (Fin n)) (H : SimpleGraph W) :
    BranchModel G H ↔ ContractionMinor G H := by
  constructor
  · intro h
    obtain ⟨X, hc, f, hf, hq⟩ := branch_model_quotient h
    obtain ⟨Y, hy, hi⟩ := contract_connected_fibers hf hq
    exact ⟨X, Y, hc, hy, hi⟩
  · exact branch_model_of_contraction_minor

end F15150i6
