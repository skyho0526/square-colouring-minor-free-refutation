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

def IsBranchFamily {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (B : W → Set V) : Prop :=
  (∀ i, (B i).Nonempty ∧ (G.induce (B i)).Preconnected) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

def BranchModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V, IsBranchFamily G H B

def BipartiteModel {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  BranchModel G (completeBipartiteGraph (Fin t) (Fin t))

def ConnectedFibers {V W : Type*} (G : SimpleGraph V) (f : V → W) : Prop :=
  ∀ w : W, (G.induce (f ⁻¹' {w})).Connected

abbrev KEdge (m : ℕ) := (⊤ : SimpleGraph (Fin m)).edgeSet

def lineGraph (m : ℕ) : SimpleGraph (KEdge m) :=
  (⊤ : SimpleGraph (Fin m)).lineGraph

def edgeSupport {m : ℕ} (F : Set (KEdge m)) : Set (Fin m) :=
  {v | ∃ e ∈ F, v ∈ (e : Sym2 (Fin m))}

def supportGraph {m : ℕ} (F : Set (KEdge m)) : SimpleGraph (edgeSupport F) :=
  (SimpleGraph.fromEdgeSet (Subtype.val '' F)).induce (edgeSupport F)

/-- 각 비뿌리 정점에서 부모로 가는 간선은 가지에 속하며 순위가 감소한다. -/
structure RootedSupport {m : ℕ} (F : Set (KEdge m)) where
  root : Fin m
  parent : Fin m → Fin m
  rank : Fin m → ℕ
  root_mem : root ∈ edgeSupport F
  parent_edge : ∀ v ∈ edgeSupport F, v ≠ root →
    ∃ e ∈ F, (e : Sym2 (Fin m)) = s(parent v, v)
  rank_lt : ∀ v ∈ edgeSupport F, v ≠ root → rank (parent v) < rank v

noncomputable def supportCount {ι : Type*} [Fintype ι] {m : ℕ}
    (B : ι → Set (KEdge m)) (v : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => v ∈ edgeSupport (B i))).card

noncomputable def leftCount {m t : ℕ}
    (B : Fin t ⊕ Fin t → Set (KEdge m)) (v : Fin m) : ℕ :=
  supportCount (fun i => B (Sum.inl i)) v

noncomputable def rightCount {m t : ℕ}
    (B : Fin t ⊕ Fin t → Set (KEdge m)) (v : Fin m) : ℕ :=
  supportCount (fun i => B (Sum.inr i)) v

def branchOrientation {ι : Type*} {m : ℕ}
    (B : ι → Set (KEdge m)) (r : ∀ i, RootedSupport (B i)) (u v : Fin m) : Prop :=
  ∃ i, v ∈ edgeSupport (B i) ∧ v ≠ (r i).root ∧ (r i).parent v = u

noncomputable def rootCount {ι : Type*} [Fintype ι] {m : ℕ}
    {B : ι → Set (KEdge m)} (r : ∀ i, RootedSupport (B i)) (v : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => (r i).root = v)).card

def asymmetric {m : ℕ} (R : Fin m → Fin m → Prop) : Prop :=
  ∀ u v, R u v → ¬ R v u

noncomputable def incoming {m : ℕ} (R : Fin m → Fin m → Prop)
    (v : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun u => R u v)

/-- L2 우변에 24를 곱해 자연수에서 계산한다. -/
def limitNumerator (m t : ℕ) : ℕ :=
  m * (m - 1) * (2 * m - 1) + 24 * (m - 1) * t

abbrev IncidenceVertex (m k : ℕ) := KEdge m ⊕ (Fin m × Fin k)

def incidenceGraph (m k : ℕ) : SimpleGraph (IncidenceVertex m k) where
  Adj x y := match x, y with
    | .inl e, .inr p => p.1 ∈ (e : Sym2 (Fin m))
    | .inr p, .inl e => p.1 ∈ (e : Sym2 (Fin m))
    | _, _ => False
  symm.symm x y h := by
    cases x <;> cases y <;> exact h
  loopless.irrefl v := by
    cases v <;> exact id

noncomputable def constructionLabel (m k : ℕ) :
    IncidenceVertex m k ≃ Fin (Nat.card (IncidenceVertex m k)) := by
  letI := Fintype.ofFinite (IncidenceVertex m k)
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

noncomputable def labelledConstruction (m k : ℕ) :
    SimpleGraph (Fin (Nat.card (IncidenceVertex m k))) :=
  (incidenceGraph m k).comap (constructionLabel m k).symm

def edgeProjection {m k : ℕ} (S : Set (IncidenceVertex m k)) : Set (KEdge m) :=
  {e | Sum.inl e ∈ S}

def seed (t₀ : ℕ) : ℕ := max 9 t₀

def targetSide (s : ℕ) : ℕ := 27 * s ^ 3

def baseOrder (s : ℕ) : ℕ := 20 * s ^ 2

/-- m ≥ 2이면 두 몫은 각각 (m−1)/2와 D/2를 올림한 값이다. -/
def copies (m D : ℕ) : ℕ := max 1 (max (m / 2) ((D + 1) / 2))

end F15150i6
