module

public import F15150i6.Defs
public import F15150i6.N_G1

@[expose] public section

namespace F15150i6

theorem branch_contains_edge_vertex {m k t : ℕ}
    {B : Fin t ⊕ Fin t → Set (IncidenceVertex m k)}
    (ht : m - 1 < t)
    (hB : IsBranchFamily (incidenceGraph m k)
      (completeBipartiteGraph (Fin t) (Fin t)) B) :
    ∀ i, (edgeProjection (B i)).Nonempty := by
  classical
  intro i
  by_contra hn
  have noedge : ∀ e, Sum.inl e ∉ B i := by
    simpa [edgeProjection, Set.nonempty_def] using hn
  obtain ⟨x, hx⟩ := (hB.1 i).1
  have iso : ∀ y ∈ B i, y = x := by
    intro y hy
    have hadj : ∀ a b : B i, ¬ (incidenceGraph m k).Adj a.1 b.1 := by
      intro a b h
      cases ha : a.1 with
      | inl e => exact noedge e (ha ▸ a.2)
      | inr p =>
        cases hb : b.1 with
        | inl e => exact noedge e (hb ▸ b.2)
        | inr q => simpa [incidenceGraph, ha, hb] using h
    have hr := (hB.1 i).2 ⟨y, hy⟩ ⟨x, hx⟩
    rw [SimpleGraph.reachable_eq_reflTransGen] at hr
    have heq : ∀ a b : B i, Relation.ReflTransGen ((incidenceGraph m k).induce (B i)).Adj a b → a = b := by
      intro a b h
      induction h with
      | refl => rfl
      | tail h hab ih => exact False.elim (hadj _ _ hab)
    exact congrArg Subtype.val (heq _ _ hr)
  cases xi : x with
  | inl e => exact noedge e (xi ▸ hx)
  | inr p =>
    let opp : Fin t → Fin t ⊕ Fin t := fun j => match i with
      | .inl _ => .inr j
      | .inr _ => .inl j
    have hadj : ∀ j, (completeBipartiteGraph (Fin t) (Fin t)).Adj i (opp j) := by
      intro j
      cases i <;> simp [opp, completeBipartiteGraph]
    choose u hu v hv huv using fun j => hB.2.2 i (opp j) (hadj j)
    have hux : ∀ j, u j = x := fun j => iso _ (hu j)
    have hvadj : ∀ j, v j ∈ (incidenceGraph m k).neighborSet (.inr p) := by
      intro j
      change (incidenceGraph m k).Adj (.inr p) (v j)
      simpa [hux j, xi] using huv j
    let f : Fin t → (incidenceGraph m k).neighborSet (.inr p) := fun j => ⟨v j, hvadj j⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have hvab : v a = v b := congrArg Subtype.val hab
      have hd : opp a = opp b := by
        by_contra hne
        have := Set.disjoint_left.mp (hB.2.1 hne) (hv a) (hvab ▸ hv b)
        exact this
      cases i <;> simpa [opp] using hd
    have hc := Fintype.card_le_of_injective f hinj
    have hcard : Fintype.card ((incidenceGraph m k).neighborSet (.inr p)) = m - 1 := by
      rw [Set.fintypeCard_eq_ncard]
      exact incidence_point_degree p
    simp only [Fintype.card_fin, hcard] at hc
    omega

end F15150i6
