module

public import F15150i6.Defs

@[expose] public section

namespace F15150i6

lemma aux_B3_index {ι : Type*} {m : ℕ} {B : ι → Set (KEdge m)}
    (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    {i j : ι} {e f : KEdge m} (he : e ∈ B i) (hf : f ∈ B j)
    (h : (e : Sym2 (Fin m)) = f) : i = j := by
  have hef : e = f := Subtype.ext h
  subst f
  by_contra hij
  exact Set.disjoint_left.mp (hB hij) he hf

lemma aux_B3_parent_index {ι : Type*} {m : ℕ} {B : ι → Set (KEdge m)}
    (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    (r : ∀ i, RootedSupport (B i)) {i j : ι} {v : Fin m}
    (hi : v ∈ edgeSupport (B i)) (hri : v ≠ (r i).root)
    (hj : v ∈ edgeSupport (B j)) (hrj : v ≠ (r j).root)
    (hp : (r i).parent v = (r j).parent v) : i = j := by
  obtain ⟨e, he, heq⟩ := (r i).parent_edge v hi hri
  obtain ⟨f, hf, hfq⟩ := (r j).parent_edge v hj hrj
  apply aux_B3_index hB he hf
  rw [heq, hfq, hp]

theorem branch_orientation_asymmetric {ι : Type*} {m : ℕ} {B : ι → Set (KEdge m)}
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (r : ∀ i, RootedSupport (B i)) :
    asymmetric (branchOrientation B r) := by
  intro u v ⟨i, hi, hri, hpi⟩ ⟨j, hj, hrj, hpj⟩
  obtain ⟨e, he, heq⟩ := (r i).parent_edge v hi hri
  obtain ⟨f, hf, hfq⟩ := (r j).parent_edge u hj hrj
  have hij : i = j := aux_B3_index hB he hf (by rw [heq, hfq, hpi, hpj, Sym2.eq_swap])
  subst j
  have h1 := (r i).rank_lt v hi hri
  have h2 := (r i).rank_lt u hj hrj
  rw [hpi] at h1
  rw [hpj] at h2
  omega

theorem branch_orientation_counts {ι : Type*} [Fintype ι] {m : ℕ} {B : ι → Set (KEdge m)}
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (r : ∀ i, RootedSupport (B i))
    (v : Fin m) :
    supportCount B v = (incoming (branchOrientation B r) v).card + rootCount r v := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => v ∈ edgeSupport (B i))
  let a : Finset ι := s.filter (fun i => v ≠ (r i).root)
  let b : Finset ι := s.filter (fun i => v = (r i).root)
  have hab : s.card = a.card + b.card := by
    simpa [a, b] using (Finset.card_filter_add_card_filter_not (s := s) (fun i => v ≠ (r i).root)).symm
  have hb : b.card = rootCount r v := by
    congr 1
    ext i
    simp only [b, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2.symm
    · intro h
      exact ⟨h ▸ (r i).root_mem, h.symm⟩
  have ha : a.card = (incoming (branchOrientation B r) v).card := by
    apply Finset.card_bij (fun i _ => (r i).parent v)
    · intro i hi
      simp only [a, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi.1, hi.2, rfl⟩
    · intro i hi j hj hp
      simp only [a, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact aux_B3_parent_index hB r hi.1 hi.2 hj.1 hj.2 hp
    · intro u hu
      simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, hi, hri, hp⟩ := hu
      refine ⟨i, ?_, hp⟩
      simp [a, s, hi, hri]
  change s.card = _
  omega

end F15150i6
