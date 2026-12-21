module

public import F15150i6.Defs
public import F15150i6.N_C1
public import F15150i6.N_C2
public import F15150i6.N_C3
public import F15150i6.N_C4a
public import F15150i6.N_C4b
public import F15150i6.N_C5
public import F15150i6.N_T1
public import F15150i6.N_T2
public import F15150i6.N_B0
public import F15150i6.N_B1
public import F15150i6.N_B2
public import F15150i6.N_B3
public import F15150i6.N_P1
public import F15150i6.N_P2
public import F15150i6.N_P3
public import F15150i6.N_S1
public import F15150i6.N_G1
public import F15150i6.N_G2
public import F15150i6.N_G3
public import F15150i6.N_G4
public import F15150i6.N_G5
public import F15150i6.N_G6
public import F15150i6.N_A1
public import F15150i6.N_A2
public import F15150i6.N_A3
public import F15150i6.N_A4

@[expose] public section

namespace F15150i6

/-- 심사를 통과한 결론은 추측 전체의 부정이다 (proof_v1.md 7, 77–109행). -/
theorem aux_op_R1 : ¬ squareBound := by
  intro h
  obtain ⟨t₀, h₀⟩ := h (1 / 10) tenth_pos
  obtain ⟨hs, ht, hm, hmt⟩ := seed_parameters t₀
  obtain ⟨D₀, hD⟩ := h₀ (targetSide (seed t₀)) ht
  obtain ⟨k, hlarge, hgap⟩ := construction_color_obstruction hs hm D₀
  have hfree : ¬ hasBipartiteMinor (labelledConstruction (baseOrder (seed t₀)) k)
      (targetSide (seed t₀)) := by
    intro hminor
    have hline := incidence_minor_projects hmt (construction_minor_iff.mp hminor)
    exact target_minor_gap hs (line_minor_bound hm hline)
  obtain ⟨c, hc, hcolor⟩ := hD _ _ hlarge hfree
  exact hgap c hc hcolor

end F15150i6
