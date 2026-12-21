module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

lemma aux_C4a_edge {X : FiniteGraph} {W : Type} {f : Fin X.1 → W}
    (hF : ConnectedFibers X.2 f) (hn : ¬ Function.Injective f) :
    ∃ u v, X.2.Adj u v ∧ f u = f v := by
  classical
  obtain ⟨a, b, hab, hne⟩ := not_forall.mp hn |> fun h => by
    push_neg at h
    exact h
  let a' : f ⁻¹' {f a} := ⟨a, by simp⟩
  let b' : f ⁻¹' {f a} := ⟨b, by simpa using hab.symm⟩
  have hne' : a' ≠ b' := by intro h; exact hne (congrArg Subtype.val h)
  letI : Nontrivial (f ⁻¹' {f a}) := ⟨⟨a', b', hne'⟩⟩
  obtain ⟨v, hv⟩ := (hF (f a)).preconnected.exists_adj_of_nontrivial a'
  exact ⟨a, v.1, hv, by simpa using v.2.symm⟩

lemma aux_C4a_contract {X : FiniteGraph} {W : Type} {f : Fin X.1 → W}
    (u v : Fin X.1) (huv : X.2.Adj u v) (hf : f u = f v) :
    ∃ (Y : FiniteGraph) (p : Fin X.1 → Fin Y.1) (g : Fin Y.1 → W),
      EdgeContraction X Y ∧ Y.1 < X.1 ∧ Function.Surjective p ∧
        X.2.map p = Y.2 ∧ g ∘ p = f := by
  classical
  have hne : u ≠ v := huv.ne
  let T := {x : Fin X.1 // x ≠ v}
  let q : Fin X.1 → T := fun x => if h : x = v then ⟨u, hne⟩ else ⟨x, h⟩
  let e := Fintype.equivFin T
  let p := e ∘ q
  let g : Fin (Fintype.card T) → W := fun x => f (e.symm x).1
  have hq : Function.Surjective q := by
    intro x
    refine ⟨x.1, ?_⟩
    simp [q, x.2]
  have hp : Function.Surjective p := e.surjective.comp hq
  have hcard : Fintype.card T < X.1 := by
    simpa [T] using (Fintype.card_subtype_lt (p := fun x : Fin X.1 => x ≠ v) (x := v) (by simp))
  have heq : ∀ a b, p a = p b ↔ a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    simp only [p, Function.comp_apply, Equiv.apply_eq_iff_eq]
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [q, ha, hb, hne, hne.symm] <;> aesop
  have hg : g ∘ p = f := by
    funext x
    by_cases hx : x = v
    · subst x; simp [g, p, q, hf]
    · simp [g, p, q, hx]
  let Y : FiniteGraph := ⟨Fintype.card T, X.2.map p⟩
  exact ⟨Y, p, g, ⟨p, u, v, huv, hp, rfl, heq⟩, hcard, hp, rfl, hg⟩

theorem fiber_contraction_step {X : FiniteGraph} {W : Type} {f : Fin X.1 → W}
    (hF : ConnectedFibers X.2 f) (hn : ¬ Function.Injective f) :
    ∃ (Y : FiniteGraph) (p : Fin X.1 → Fin Y.1) (g : Fin Y.1 → W),
      EdgeContraction X Y ∧ Y.1 < X.1 ∧ Function.Surjective p ∧
        X.2.map p = Y.2 ∧ g ∘ p = f := by
  obtain ⟨u, v, huv, hf⟩ := aux_C4a_edge hF hn
  exact aux_C4a_contract u v huv hf

end F15150i6
