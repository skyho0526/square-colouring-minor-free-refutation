module

public import F15150i6.Defs
public import F15150i6.N_C1

@[expose] public section

namespace F15150i6

lemma aux_C2_fibers {X Y : FiniteGraph} (h : EdgeContraction X Y) :
    ∃ f : Fin X.1 → Fin Y.1, ConnectedFibers X.2 f ∧ X.2.map f = Y.2 := by
  obtain ⟨f, u, v, huv, hs, hm, he⟩ := h
  refine ⟨f, ?_, hm⟩
  intro w
  obtain ⟨a, ha⟩ := hs w
  haveI : Nonempty (f ⁻¹' {w}) := ⟨⟨a, by simpa using ha⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro x y
  have hxy : f x.1 = f y.1 := by simpa using x.2.trans y.2.symm
  rcases (he x.1 y.1).mp hxy with eq | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have : x = y := Subtype.ext eq
    subst y
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simpa [hx, hy] using huv
  · apply SimpleGraph.Adj.reachable
    simpa [hx, hy] using huv.symm

lemma aux_C2_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : BranchModel G H := by
  refine ⟨fun i => {e.symm i}, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Set.singleton_nonempty _, ?_⟩
    intro x y
    have : x = y := Subtype.ext (by simpa using x.2.trans y.2.symm)
    subst y
    exact SimpleGraph.Reachable.refl _
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have : e.symm i = e.symm j := by simpa using hx.symm.trans hy
    exact hij (e.symm.injective this)
  · intro i j hij
    refine ⟨e.symm i, by simp, e.symm j, by simp, ?_⟩
    exact e.symm.map_adj_iff.mpr hij

lemma aux_C2_copy {V W U : Type*} {G : SimpleGraph V} {Q : SimpleGraph W}
    {H : SimpleGraph U} (c : SimpleGraph.Copy G Q) (h : BranchModel G H) : BranchModel Q H := by
  obtain ⟨B, hb, hd, ha⟩ := h
  refine ⟨fun i => c '' B i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hb i).1.image c, ?_⟩
    let f : (G.induce (B i)) →g (Q.induce (c '' B i)) :=
      ⟨fun x => ⟨c x, ⟨x, x.2, rfl⟩⟩, fun h => c.toHom.map_adj h⟩
    apply SimpleGraph.Preconnected.map f
    · intro y
      obtain ⟨x, hx, he⟩ := y.2
      refine ⟨⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      change c x = y.1
      exact he
    · exact (hb i).2
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have : x = y := c.injective he.symm
    subst y
    exact Set.disjoint_left.mp (hd hij) hx hy
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := ha i j hij
    exact ⟨c x, ⟨x, hx, rfl⟩, c y, ⟨y, hy, rfl⟩, c.toHom.map_adj hxy⟩

lemma aux_C2_chain {X Y : FiniteGraph} {W : Type} {H : SimpleGraph W}
    (hxy : Relation.ReflTransGen EdgeContraction X Y) (hy : BranchModel Y.2 H) :
    BranchModel X.2 H := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head h _ ih =>
    obtain ⟨f, hf, hmap⟩ := aux_C2_fibers h
    exact branch_model_pullback hf hmap ih

theorem branch_model_of_contraction_minor {n : ℕ} {W : Type} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph W} (hm : ContractionMinor G H) : BranchModel G H := by
  obtain ⟨X, Y, ⟨c⟩, hxy, ⟨e⟩⟩ := hm
  exact aux_C2_copy c (aux_C2_chain hxy (aux_C2_iso e))

end F15150i6
