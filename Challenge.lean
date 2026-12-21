module

public import Mathlib

@[expose] public section

namespace F15150i6

noncomputable def maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.maxDegree

abbrev FiniteGraph := Σ n : ℕ, SimpleGraph (Fin n)

/-- 한 간선의 양 끝만 합친다. 상 그래프에서는 루프가 사라진다. -/
def EdgeContraction (X Y : FiniteGraph) : Prop :=
  ∃ (f : Fin X.1 → Fin Y.1) (u v : Fin X.1),
    X.2.Adj u v ∧ Function.Surjective f ∧ X.2.map f = Y.2 ∧
      ∀ a b, f a = f b ↔ a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

/-- 정점과 간선을 지워 얻은 부분그래프에서 간선을 0회 이상 수축한 뒤 정점 이름을 바꾼다. -/
def ContractionMinor {n : ℕ} {W : Type} (G : SimpleGraph (Fin n))
    (H : SimpleGraph W) : Prop :=
  ∃ X Y : FiniteGraph, Nonempty (SimpleGraph.Copy X.2 G) ∧
    Relation.ReflTransGen EdgeContraction X Y ∧ Nonempty (Y.2 ≃g H)

def hasBipartiteMinor {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ContractionMinor G (completeBipartiteGraph (Fin t) (Fin t))

def squareColorable {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∃ f : Fin n → Fin c, ∀ u v, u ≠ v →
    (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) → f u ≠ f v

/-- 논문 1056–1061행의 추측. -/
def squareBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∃ D₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      D₀ ≤ maxDegree G → ¬ hasBipartiteMinor G t →
      ∃ c : ℕ, (c : ℝ) ≤ (1 + ε) * (t : ℝ) ^ ((2 : ℝ) / 3) * maxDegree G ∧
        squareColorable G c

theorem op_R1 : ¬ squareBound := by
  sorry

end F15150i6
