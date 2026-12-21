module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem branch_model_quotient {n : ℕ} {W : Type} [Finite W] {G : SimpleGraph (Fin n)}
    {H : SimpleGraph W} (hm : BranchModel G H) :
    ∃ X : FiniteGraph, Nonempty (SimpleGraph.Copy X.2 G) ∧
      ∃ f : Fin X.1 → W, ConnectedFibers X.2 f ∧ X.2.map f = H := by
  classical
  obtain ⟨B, hb, hd, he⟩ := hm
  let T := Σ i : W, B i
  letI : Finite T := inferInstance
  letI : Fintype T := Fintype.ofFinite T
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let q : Fin (Fintype.card T) → T := e.symm
  let f : Fin (Fintype.card T) → W := fun x => (q x).1
  let v : Fin (Fintype.card T) → Fin n := fun x => (q x).2.1
  have hv : Function.Injective v := by
    intro x y h
    have hi : (q x).1 = (q y).1 := by
      by_contra hn
      have hh : (q x).2.1 = (q y).2.1 := h
      exact Set.disjoint_left.mp (hd hn) (q x).2.2 (hh ▸ (q y).2.2)
    have hs : q x = q y := by
      cases xq : q x with
      | mk i a =>
        cases yq : q y with
        | mk j b =>
          simp only [xq, yq] at hi ⊢
          subst j
          have hab : a = b := by
            apply Subtype.ext
            change (q x).2.1 = (q y).2.1 at h
            rw [xq, yq] at h
            exact h
          subst b
          rfl
    exact e.symm.injective hs
  let K : SimpleGraph (Fin (Fintype.card T)) := {
    Adj := fun x y => G.Adj (v x) (v y) ∧ (f x = f y ∨ H.Adj (f x) (f y))
    symm.symm := by intro x y h; exact ⟨h.1.symm, h.2.elim (fun t => Or.inl t.symm) (fun t => Or.inr t.symm)⟩
    loopless.irrefl := by intro x h; exact G.ne_of_adj h.1 rfl }
  refine ⟨⟨Fintype.card T, K⟩, ?_, f, ?_, ?_⟩
  · exact ⟨⟨⟨v, fun h => h.1⟩, hv⟩⟩
  · intro w
    obtain ⟨z, hz⟩ := (hb w).1
    letI : Nonempty (B w) := ⟨⟨z, hz⟩⟩
    have hh : (G.induce (B w)).Connected := ⟨(hb w).2⟩
    let φ : (G.induce (B w)) →g (K.induce (f ⁻¹' {w})) := {
      toFun := fun x => ⟨e ⟨w,x⟩, by simp [f, q]⟩
      map_rel' := by intro x y h; exact ⟨by change G.Adj (e.symm (e ⟨w,x⟩)).2.1 (e.symm (e ⟨w,y⟩)).2.1; rw [e.symm_apply_apply, e.symm_apply_apply]; exact h, Or.inl (by simp [f,q])⟩ }
    apply SimpleGraph.Connected.map φ _ hh
    intro x
    have hx : f x.1 = w := x.2
    refine ⟨⟨v x.1, ?_⟩, ?_⟩
    · simpa [v, f, hx] using (q x.1).2.2
    · apply Subtype.ext
      apply hv
      change (e.symm (e ⟨w, ⟨v x.1, _⟩⟩)).2.1 = v x.1
      rw [e.symm_apply_apply]
  · ext a b
    rw [SimpleGraph.map_adj']
    constructor
    · rintro ⟨hne, x, y, ⟨hxy, h⟩, rfl, rfl⟩
      exact h.resolve_left hne
    · intro hab
      obtain ⟨x, hx, y, hy, hxy⟩ := he a b hab
      refine ⟨hab.ne, e ⟨a,⟨x,hx⟩⟩, e ⟨b,⟨y,hy⟩⟩, ?_, ?_, ?_⟩
      · change G.Adj (e.symm (e ⟨a,⟨x,hx⟩⟩)).2.1 (e.symm (e ⟨b,⟨y,hy⟩⟩)).2.1 ∧ _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact ⟨hxy, Or.inr (by simpa [f, q] using hab)⟩
      · change (e.symm (e ⟨a,⟨x,hx⟩⟩)).1 = a
        rw [e.symm_apply_apply]
      · change (e.symm (e ⟨b,⟨y,hy⟩⟩)).1 = b
        rw [e.symm_apply_apply]

end F15150i6
