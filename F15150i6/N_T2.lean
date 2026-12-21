module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

lemma aux_T2_step {m : ℕ} {F : Set (KEdge m)} (h : (supportGraph F).Connected)
    (r v : edgeSupport F) (hne : v ≠ r) :
    ∃ w : edgeSupport F, (supportGraph F).Adj v w ∧
      (supportGraph F).dist w r < (supportGraph F).dist v r := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v r
  obtain ⟨w, hw, q, rfl⟩ := p.exists_eq_cons_of_ne hne
  refine ⟨w, hw, ?_⟩
  have hd := SimpleGraph.dist_le q
  simp only [SimpleGraph.Walk.length_cons] at hp
  omega

theorem rooted_support_exists {m : ℕ} {F : Set (KEdge m)} (h : (supportGraph F).Connected) :
    Nonempty (RootedSupport F) := by
  classical
  obtain ⟨r⟩ := h.nonempty
  let P (v : Fin m) : Prop := ∃ hv : v ∈ edgeSupport F, (⟨v, hv⟩ : edgeSupport F) ≠ r
  let w (v : Fin m) (hv : P v) : edgeSupport F :=
    Classical.choose (aux_T2_step h r ⟨v, hv.choose⟩ hv.choose_spec)
  let parent (v : Fin m) : Fin m := if hv : P v then (w v hv).val else r.val
  let rank (v : Fin m) : ℕ := if hv : v ∈ edgeSupport F then (supportGraph F).dist ⟨v, hv⟩ r else 0
  refine ⟨⟨r.val, parent, rank, r.property, ?_, ?_⟩⟩
  · intro v hv hvr
    have hvp : P v := ⟨hv, fun he => hvr (congrArg Subtype.val he)⟩
    have hw := (Classical.choose_spec (aux_T2_step h r ⟨v, hvp.choose⟩ hvp.choose_spec)).1
    have ha : (SimpleGraph.fromEdgeSet (Subtype.val '' F)).Adj v (w v hvp).val := hw
    obtain ⟨e, he, heq⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp ha).1
    refine ⟨e, he, ?_⟩
    change (e : Sym2 (Fin m)) = s(parent v, v)
    rw [show parent v = (w v hvp).val by simp only [parent, dif_pos hvp]]
    exact heq.trans Sym2.eq_swap
  · intro v hv hvr
    have hvp : P v := ⟨hv, fun he => hvr (congrArg Subtype.val he)⟩
    have hw := (Classical.choose_spec (aux_T2_step h r ⟨v, hvp.choose⟩ hvp.choose_spec)).2
    simpa [rank, parent, hvp, hv, w, (w v hvp).property] using hw

end F15150i6
