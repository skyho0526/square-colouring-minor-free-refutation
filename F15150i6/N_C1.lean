module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

lemma aux_C1_fiber {V W : Type*} {G : SimpleGraph V} {f : V → W}
    (hF : ConnectedFibers G f) (S : Set W) {x y : V}
    (hx : f x ∈ S) (hy : f y ∈ S) (he : f x = f y) :
    (G.induce (f ⁻¹' S)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have sub : f ⁻¹' {f x} ⊆ f ⁻¹' S := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    simpa only [Set.mem_preimage, hz] using hx
  have hr := (hF (f x)).preconnected ⟨x, by simp⟩ ⟨y, by simpa using he.symm⟩
  exact hr.map (G.induceHomOfLE sub).toHom

lemma aux_C1_lift {V W : Type*} {G : SimpleGraph V} {f : V → W}
    (hF : ConnectedFibers G f) (S : Set W) {a b : S}
    (hr : ((G.map f).induce S).Reachable a b) :
    ∀ (x y : V) (hx : f x = a.1) (hy : f y = b.1),
      (G.induce (f ⁻¹' S)).Reachable ⟨x, by simpa only [Set.mem_preimage, hx] using a.2⟩ ⟨y, by simpa only [Set.mem_preimage, hy] using b.2⟩ := by
  have ht := (SimpleGraph.reachable_iff_reflTransGen _ _).mp hr
  clear hr
  induction ht with
  | refl =>
      intro x y hx hy
      exact aux_C1_fiber hF S _ _ (hx.trans hy.symm)
  | @tail b c hab hbc ih =>
      intro x y hx hy
      obtain ⟨_, u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj' f G b.1 c.1).mp hbc
      have h₁ := ih x u hx hu
      have h₂ : (G.induce (f ⁻¹' S)).Reachable ⟨u, by simpa only [Set.mem_preimage, hu] using b.2⟩ ⟨v, by simpa only [Set.mem_preimage, hv] using c.2⟩ := SimpleGraph.Adj.reachable huv
      have h₃ := aux_C1_fiber hF S (by simpa only [Set.mem_preimage, hv] using c.2) (by simpa only [Set.mem_preimage, hy] using c.2) (hv.trans hy.symm)
      exact (h₁.trans h₂).trans h₃

theorem branch_model_pullback {V W U : Type*} {G : SimpleGraph V} {Q : SimpleGraph W}
    {H : SimpleGraph U} {f : V → W} (hF : ConnectedFibers G f)
    (hQ : G.map f = Q) (hH : BranchModel Q H) : BranchModel G H := by
  obtain ⟨B, hB⟩ := hH
  refine ⟨fun i => f ⁻¹' B i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨w, hw⟩, hc⟩ := hB.1 i
    obtain ⟨x⟩ := (hF w).nonempty
    refine ⟨⟨x.1, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, (show f x.1 = w from x.2)] using hw
    · intro x y
      apply aux_C1_lift hF (B i) (a := ⟨f x.1, x.2⟩) (b := ⟨f y.1, y.2⟩)
      · rw [hQ]
        exact hc _ _
      · rfl
      · rfl
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hB.2.1 hij) hx hy
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := hB.2.2 i j hij
    rw [← hQ, SimpleGraph.map_adj'] at hab
    obtain ⟨_, u, v, huv, hu, hv⟩ := hab
    exact ⟨u, by simpa only [Set.mem_preimage, hu] using ha, v, by simpa only [Set.mem_preimage, hv] using hb, huv⟩

end F15150i6
