module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

theorem preconnected_of_weak_map {V W : Type*} {G : SimpleGraph V} {Q : SimpleGraph W}
    {p : V → W} (hp : Function.Surjective p)
    (ha : ∀ x y, G.Adj x y → p x = p y ∨ Q.Adj (p x) (p y))
    (hc : G.Preconnected) : Q.Preconnected := by
  intro a b
  obtain ⟨x, rfl⟩ := hp a
  obtain ⟨y, rfl⟩ := hp b
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h w ih =>
    rcases ha _ _ h with e | e
    · rw [e]; exact ih
    · exact e.reachable.trans ih

theorem connected_fibers_descend {V W U : Type*} {G : SimpleGraph V} {p : V → W} {g : W → U}
    (hp : Function.Surjective p) (hc : ConnectedFibers G (g ∘ p)) :
    ConnectedFibers (G.map p) g := by
  intro u
  let f : (g ∘ p) ⁻¹' {u} → g ⁻¹' {u} := fun x => ⟨p x.1, x.2⟩
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hp y.1
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change g (p x) = u
      rw [hx]
      exact y.2
    · exact Subtype.ext hx
  have hadj : ∀ x y, (G.induce ((g ∘ p) ⁻¹' {u})).Adj x y →
      f x = f y ∨ ((G.map p).induce (g ⁻¹' {u})).Adj (f x) (f y) := by
    intro x y h
    by_cases e : p x.1 = p y.1
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (SimpleGraph.map_adj_apply' h e)
  letI := (hc u).nonempty
  letI : Nonempty (g ⁻¹' {u}) := ⟨f (Classical.choice inferInstance)⟩
  exact ⟨preconnected_of_weak_map hf hadj (hc u).preconnected⟩

end F15150i6
