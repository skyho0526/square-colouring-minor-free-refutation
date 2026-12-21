module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem support_counts_le {ι : Type*} [Fintype ι] {m : ℕ} {B : ι → Set (KEdge m)}
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (v : Fin m) :
    supportCount B v ≤ m - 1 := by
  classical
  let f : {i // v ∈ edgeSupport (B i)} → KEdge m :=
    fun i => Classical.choose i.property
  have hf (i : {i // v ∈ edgeSupport (B i)}) :
      f i ∈ B i ∧ v ∈ (f i : Sym2 (Fin m)) := Classical.choose_spec i.property
  let g : {i // v ∈ edgeSupport (B i)} → (⊤ : SimpleGraph (Fin m)).incidenceSet v :=
    fun i => ⟨f i, (SimpleGraph.edge_mem_incidenceSet_iff (e := f i)).mpr (hf i).2⟩
  have hg : Function.Injective g := by
    intro i j hij
    have he : f i = f j := Subtype.ext (congrArg (fun x : (⊤ : SimpleGraph (Fin m)).incidenceSet v => x.val) hij)
    by_contra h
    have hij' : i.val ≠ j.val := fun e => h (Subtype.ext e)
    exact Set.disjoint_left.mp (hB hij') (hf i).1 (he ▸ (hf j).1)
  have hc := Fintype.card_le_of_injective g hg
  have hd : (⊤ : SimpleGraph (Fin m)).degree v ≤ m - 1 := by
    simpa using (SimpleGraph.degree_le_card_sub_one (⊤ : SimpleGraph (Fin m)) v)
  have hi : Fintype.card ((⊤ : SimpleGraph (Fin m)).incidenceSet v) =
      (⊤ : SimpleGraph (Fin m)).degree v := SimpleGraph.card_incidenceSet_eq_degree _ _
  have hs : supportCount B v = Fintype.card {i // v ∈ edgeSupport (B i)} := by
    simp [supportCount, Fintype.card_subtype]
  omega

end F15150i6
