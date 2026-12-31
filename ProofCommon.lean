import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Conventions for finite graphs and vertex sets

Vertex types are small. Host graphs in the quantitative conclusions are labelled on
Fin n. An embedding must preserve both adjacency and nonadjacency. All real sizes below
are casts of finite cardinalities. Block indices are ordered, and lengths are actual
lengths unless a lower bound is explicitly specified.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W I : Type}

/-- No induced copy of H, with no condition on copies of its complement (Section 1). -/
def Avoids (G : SimpleGraph V) (H : SimpleGraph U) : Prop :=
  ¬ Nonempty (H ↪g G)

/-- The largest size of a clique or stable set. -/
def homNum (G : SimpleGraph V) : ℕ := max G.indepNum G.cliqueNum

/-- A single real exponent that works at each positive order, as in Section 1. -/
def Works (H : SimpleGraph U) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n), Avoids G H →
    (n : ℝ) ^ c ≤ (homNum G : ℝ)

/-- The Erdős–Hajnal property for one forbidden induced graph. -/
def EH (H : SimpleGraph U) : Prop := ∃ c : ℝ, Works H c

/-- Restriction to the vertices of a finset. -/
def subgraphOn (G : SimpleGraph V) (X : Finset V) : SimpleGraph X :=
  G.induce (X : Set V)

/-- The paper's h(X). -/
def homOn (G : SimpleGraph V) (X : Finset V) : ℕ := homNum (subgraphOn G X)

/-- Size viewed as a real, for inequalities involving nonintegral thresholds. -/
def sz (X : Finset V) : ℝ := (X.card : ℝ)

/-- The neighborhood of a vertex restricted to a set. -/
def trace (G : SimpleGraph V) (v : V) (X : Finset V) : Finset V :=
  X.filter (G.Adj v)

/-- The family of distinct traces, so equal rows are counted once. -/
def traces (G : SimpleGraph V) (R P : Finset V) : Finset (Finset V) :=
  R.image (fun v => trace G v P)

/-- Number of neighbors in the indicated set. -/
def degIn (G : SimpleGraph V) (v : V) (X : Finset V) : ℕ := (trace G v X).card

/-- A vertex sees every member of X. -/
def Full (G : SimpleGraph V) (v : V) (X : Finset V) : Prop := ∀ x ∈ X, G.Adj v x

/-- A vertex has no neighbors in X. -/
def EmptyTo (G : SimpleGraph V) (v : V) (X : Finset V) : Prop := ∀ x ∈ X, ¬ G.Adj v x

/-- Complete adjacency across two sets. Disjointness, when required, is stated separately. -/
def CompleteTo (G : SimpleGraph V) (X Y : Finset V) : Prop := ∀ x ∈ X, Full G x Y

/-- No adjacency across two sets. Disjointness is a separate condition. -/
def Anticomplete (G : SimpleGraph V) (X Y : Finset V) : Prop := ∀ x ∈ X, EmptyTo G x Y

/-- Both adjacency bits occur on the set. -/
def Mixed (G : SimpleGraph V) (v : V) (X : Finset V) : Prop :=
  ¬ Full G v X ∧ ¬ EmptyTo G v X

/-- A module of the graph on X, with trivial modules allowed. -/
def ModuleOn (G : SimpleGraph V) (X M : Finset V) : Prop :=
  M ⊆ X ∧ ∀ v ∈ X, v ∉ M → Full G v M ∨ EmptyTo G v M

/-- No proper module with at least two vertices. -/
def PrimeOn (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ M, ModuleOn G X M → 2 ≤ M.card → M = X

/-- Ordered edge count in X times Y. -/
def cross (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun e => G.Adj e.1 e.2)).card

/-- Density on two nonempty disjoint sets, extended by zero for an empty factor. -/
def density (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  (cross G X Y : ℝ) / (sz X * sz Y)

/-- Maximum-degree sparsity within a set (Section 1). -/
def Sparse (G : SimpleGraph V) (x : ℝ) (X : Finset V) : Prop :=
  ∀ v ∈ X, (degIn G v X : ℝ) ≤ x * sz X

/-- A maximum-degree bound in the graph or its complement. -/
def Restricted (G : SimpleGraph V) (x : ℝ) (X : Finset V) : Prop :=
  Sparse G x X ∨ Sparse Gᶜ x X

/-- A family of pairwise disjoint nonempty blocks in X, each at least w wide. -/
def Blocks (X : Finset V) (B : I → Finset V) (w : ℝ) : Prop :=
  (∀ i, B i ⊆ X ∧ (B i).Nonempty ∧ w ≤ sz (B i)) ∧
  Pairwise (fun i j => Disjoint (B i) (B j))

/-- Every pair is complete, or else every pair is anticomplete (one common choice). -/
def HomBlocks (G : SimpleGraph V) (B : I → Finset V) : Prop :=
  Pairwise (fun i j => CompleteTo G (B i) (B j)) ∨
  Pairwise (fun i j => Anticomplete G (B i) (B j))

/-- Pairwise choice between complete and density at most x. -/
def Layout (G : SimpleGraph V) (x : ℝ) (B : I → Finset V) : Prop :=
  Pairwise (fun i j => CompleteTo G (B i) (B j) ∨ density G (B i) (B j) ≤ x)

/-- A handle for each block, all outside all the blocks. -/
def Handles (G : SimpleGraph V) (B : I → Finset V) (e : I → V) : Prop :=
  Function.Injective e ∧ ∀ i j, e i ∉ B j ∧ ∀ v ∈ B j, (G.Adj (e i) v ↔ i = j)

/-- The rooted comb of Section 4.1 in an ambient vertex set X. -/
def RootedComb (G : SimpleGraph V) (X : Finset V) (B : I → Finset V)
    (e : I → V) (r : V) (w : ℝ) : Prop :=
  Blocks X B w ∧ Handles G B e ∧ r ∈ X ∧
  ∀ i, e i ∈ X ∧ r ≠ e i ∧ ¬ G.Adj r (e i) ∧ r ∉ B i ∧ Full G r (B i)

/-- Marker in the original graph. The two outside vertices are explicitly quantified. -/
def Marker (G : SimpleGraph V) (R P : Finset V) (e r : V) : Prop :=
  Disjoint R P ∧ e ∉ R ∧ e ∉ P ∧ r ∉ R ∧ r ∉ P ∧ G.Adj e r ∧
  Full G e P ∧ EmptyTo G e R ∧ EmptyTo G r R ∧ EmptyTo G r P

/-- Adding one leaf at p. The graph induced by the rest is required to be F. -/
def AddsLeaf (F : SimpleGraph U) (H : SimpleGraph V) (p : U) : Prop :=
  ∃ (f : F ↪g H) (a : V), a ∉ Set.range f ∧
    (∀ v, v = a ∨ v ∈ Set.range f) ∧ ∀ u, (H.Adj a (f u) ↔ u = p)

end SixVertexEH
