import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Definitions in SixVertexEH/Common.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W I : Type}

def Avoids (G : SimpleGraph V) (H : SimpleGraph U) : Prop :=
  ¬ Nonempty (H ↪g G)

def homNum (G : SimpleGraph V) : ℕ := max G.indepNum G.cliqueNum

def Works (H : SimpleGraph U) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n), Avoids G H →
    (n : ℝ) ^ c ≤ (homNum G : ℝ)

def EH (H : SimpleGraph U) : Prop := ∃ c : ℝ, Works H c

def subgraphOn (G : SimpleGraph V) (X : Finset V) : SimpleGraph X :=
  G.induce (X : Set V)

def homOn (G : SimpleGraph V) (X : Finset V) : ℕ := homNum (subgraphOn G X)

def sz (X : Finset V) : ℝ := (X.card : ℝ)

def trace (G : SimpleGraph V) (v : V) (X : Finset V) : Finset V :=
  X.filter (G.Adj v)

def traces (G : SimpleGraph V) (R P : Finset V) : Finset (Finset V) :=
  R.image (fun v => trace G v P)

def degIn (G : SimpleGraph V) (v : V) (X : Finset V) : ℕ := (trace G v X).card

def Full (G : SimpleGraph V) (v : V) (X : Finset V) : Prop := ∀ x ∈ X, G.Adj v x

def EmptyTo (G : SimpleGraph V) (v : V) (X : Finset V) : Prop := ∀ x ∈ X, ¬ G.Adj v x

def CompleteTo (G : SimpleGraph V) (X Y : Finset V) : Prop := ∀ x ∈ X, Full G x Y

def Anticomplete (G : SimpleGraph V) (X Y : Finset V) : Prop := ∀ x ∈ X, EmptyTo G x Y

def Mixed (G : SimpleGraph V) (v : V) (X : Finset V) : Prop :=
  ¬ Full G v X ∧ ¬ EmptyTo G v X

def ModuleOn (G : SimpleGraph V) (X M : Finset V) : Prop :=
  M ⊆ X ∧ ∀ v ∈ X, v ∉ M → Full G v M ∨ EmptyTo G v M

def PrimeOn (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ M, ModuleOn G X M → 2 ≤ M.card → M = X

def cross (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun e => G.Adj e.1 e.2)).card

def density (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  (cross G X Y : ℝ) / (sz X * sz Y)

def Sparse (G : SimpleGraph V) (x : ℝ) (X : Finset V) : Prop :=
  ∀ v ∈ X, (degIn G v X : ℝ) ≤ x * sz X

def Restricted (G : SimpleGraph V) (x : ℝ) (X : Finset V) : Prop :=
  Sparse G x X ∨ Sparse Gᶜ x X

def Blocks (X : Finset V) (B : I → Finset V) (w : ℝ) : Prop :=
  (∀ i, B i ⊆ X ∧ (B i).Nonempty ∧ w ≤ sz (B i)) ∧
  Pairwise (fun i j => Disjoint (B i) (B j))

def HomBlocks (G : SimpleGraph V) (B : I → Finset V) : Prop :=
  Pairwise (fun i j => CompleteTo G (B i) (B j)) ∨
  Pairwise (fun i j => Anticomplete G (B i) (B j))

def Layout (G : SimpleGraph V) (x : ℝ) (B : I → Finset V) : Prop :=
  Pairwise (fun i j => CompleteTo G (B i) (B j) ∨ density G (B i) (B j) ≤ x)

def Handles (G : SimpleGraph V) (B : I → Finset V) (e : I → V) : Prop :=
  Function.Injective e ∧ ∀ i j, e i ∉ B j ∧ ∀ v ∈ B j, (G.Adj (e i) v ↔ i = j)

def RootedComb (G : SimpleGraph V) (X : Finset V) (B : I → Finset V)
    (e : I → V) (r : V) (w : ℝ) : Prop :=
  Blocks X B w ∧ Handles G B e ∧ r ∈ X ∧
  ∀ i, e i ∈ X ∧ r ≠ e i ∧ ¬ G.Adj r (e i) ∧ r ∉ B i ∧ Full G r (B i)

def Marker (G : SimpleGraph V) (R P : Finset V) (e r : V) : Prop :=
  Disjoint R P ∧ e ∉ R ∧ e ∉ P ∧ r ∉ R ∧ r ∉ P ∧ G.Adj e r ∧
  Full G e P ∧ EmptyTo G e R ∧ EmptyTo G r R ∧ EmptyTo G r P

def AddsLeaf (F : SimpleGraph U) (H : SimpleGraph V) (p : U) : Prop :=
  ∃ (f : F ↪g H) (a : V), a ∉ Set.range f ∧
    (∀ v, v = a ∨ v ∈ Set.range f) ∧ ∀ u, (H.Adj a (f u) ↔ u = p)

end SixVertexEH
end
end

-- Definitions in SixVertexEH/Graphs.lean
section
open SimpleGraph
namespace SixVertexEH

def edgeGraph (n : ℕ) (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableEdgeGraph (n : ℕ) (E : List (Fin n × Fin n)) :
    DecidableRel (edgeGraph n E).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

def graphN : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (1, 3), (3, 4), (0, 5), (1, 5), (3, 5)]

def graphJ : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5)]

def graphE : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]

def bird : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (2, 5)]

def graphF : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (1, 5), (3, 5)]

def sixPath : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

def net : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]

def sixCycle : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

def squareLeaves : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 5)]

def pentagonLeaf : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)]

def houseLeaf : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 4), (0, 5)]

def domino : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]

def graphA : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 5)]

def bull : SimpleGraph (Fin 5) := edgeGraph 5 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]

def house : SimpleGraph (Fin 5) := edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 4)]

end SixVertexEH
end

-- Definitions in SixVertexEH/Reduction.lean
section
open SimpleGraph
namespace SixVertexEH
variable {U V W : Type}

def Substitution (A : SimpleGraph U) (B : SimpleGraph V) (p : U) (K : SimpleGraph W) : Prop :=
  ∃ (i : A.induce {x | x ≠ p} ↪g K) (j : B ↪g K),
    Disjoint (Set.range i) (Set.range j) ∧
    (∀ z, z ∈ Set.range i ∨ z ∈ Set.range j) ∧
    ∀ x y, (K.Adj (i x) (j y) ↔ A.Adj x.val p)

end SixVertexEH
end

-- Definitions in SixVertexEH/Sampling.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}

def RestrictionIn (G : SimpleGraph V) (X : Finset V) (x w : ℝ) : Prop :=
  ∃ Y ⊆ X, w ≤ sz Y ∧ Restricted G x Y

def HomogeneousBlockade (G : SimpleGraph V) (X : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧ HomBlocks G B

def LargePair (G : SimpleGraph V) (X : Finset V) (a b : ℝ) : Prop :=
  ∃ Y Z : Finset V, Y ⊆ X ∧ Z ⊆ X ∧ Disjoint Y Z ∧
    a ≤ sz Y ∧ b ≤ sz Z ∧ Anticomplete G Y Z

def DrawHit (G : SimpleGraph V) (Z : Finset V) (m r : ℕ) (f : Fin m → Z) : Prop :=
  ∃ Y : Finset V, Y.card = r ∧ (∀ y ∈ Y, ∃ i, (f i).val = y) ∧
    (G.IsClique (Y : Set V) ∨ G.IsIndepSet (Y : Set V))

def hitCount (G : SimpleGraph V) (Z : Finset V) (m r : ℕ) : ℕ :=
  (Finset.univ.filter (DrawHit G Z m r)).card

def copies [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun f : U → V =>
    Function.Injective f ∧ ∀ u v, (F.Adj u v ↔ G.Adj (f u) (f v)))).card

def Viral [Fintype U] (F : SimpleGraph U) (b : ℝ) : Prop :=
  2 ≤ b ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    RestrictionIn G Finset.univ γ (γ ^ b * n) ∨
    γ ^ b * (n : ℝ) ^ Fintype.card U ≤ (copies F G : ℝ)

end SixVertexEH
end
end

-- Definitions in SixVertexEH/Transfer.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}

def TraceCondition (H : SimpleGraph V) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ R P e r, Marker G R P e r →
      (sz (traces G R P)) ≤ (2 + sz P + (homOn G R : ℝ)) ^ D

def MixingCondition (H : SimpleGraph V) (K : SimpleGraph W) (x₀ : ℝ) : Prop :=
  0 < x₀ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ x : ℝ, 0 < x → x < x₀ → ∀ s : ℕ, 1 ≤ s →
    ∀ B : W → Finset (Fin n), Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, (B i).card = s ∧ (subgraphOn G (B i)).Connected) →
    (∀ i j, i ≠ j → ¬ K.Adj i j → Anticomplete G (B i) (B j)) →
    (∀ i j, K.Adj i j → ∀ v ∈ B i, (degIn Gᶜ v (B j) : ℝ) ≤ x * s) →
    ¬ ∃ v, (∀ i, v ∉ B i) ∧ ∀ i, s < 2 * degIn G v (B i) ∧ degIn G v (B i) < s

def LayoutIn (G : SimpleGraph V) (X : Finset V) (k : ℕ) (w x : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧ Layout G x B

end SixVertexEH
end
end

-- Definitions in SixVertexEH/LeafCases.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W I : Type}

structure TraceSetting (G : SimpleGraph V) (H : SimpleGraph U)
    (R P : Finset V) (e r : V) : Prop where
  free : Avoids G H
  marker : Marker G R P e r
  pins : 1 ≤ P.card
  rows : 1 ≤ homOn G R

def pentagonLayers (s : ℕ) : SimpleGraph (Fin 5 × Fin s) :=
  (cycleGraph 5).comap Prod.fst

def RectanglePartition (G : SimpleGraph V) (A B : Finset V) (l : ℕ) : Prop :=
  ∃ X Y : Fin l → Finset V,
    (∀ i, X i ⊆ A ∧ Y i ⊆ B ∧ (X i).Nonempty ∧ (Y i).Nonempty ∧ CompleteTo G (X i) (Y i)) ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃! i, a ∈ X i ∧ b ∈ Y i

def primeLoss (G : SimpleGraph V) (R P : Finset V) : ℕ :=
  (4 * homOn G R + 2) * P.card * homOn G R ^ 2

def supportOf [Fintype I] (F : I → Finset V) (x : V) : Finset I :=
  Finset.univ.filter (fun i => x ∈ F i)

def Petals (F : I → Finset V) (Z : Finset V) : Prop :=
  ∃ (C : Finset V) (E : I → Finset V), C ⊆ Z ∧
    (∀ i, E i ⊆ Z ∧ (E i).Nonempty ∧ Disjoint C (E i) ∧ F i = C ∪ E i) ∧
    Pairwise (fun i j => Disjoint (E i) (E j))

def PureBlockade (J : SimpleGraph V) (X : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧
    Pairwise (fun i j => CompleteTo J (B i) (B j) ∨ Anticomplete J (B i) (B j))

def Varies (X : I → Finset V) (f : I → I → V → Bool) (i j : I) : Prop :=
  ∃ x ∈ X i, ∃ y ∈ X i, f i j x ≠ f i j y

def mutualGraph (X : I → Finset V) (f : I → I → V → Bool) : SimpleGraph I where
  Adj i j := i ≠ j ∧ Varies X f i j ∧ Varies X f j i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def CombPurity (H : SimpleGraph U) (δ q : ℝ) (T₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H → ∀ T : ℕ, T₀ ≤ T →
    ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    ∃ k : ℕ, (T : ℝ) ^ δ ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (T : ℝ) ^ q)

end SixVertexEH
end
end

-- Definitions in SixVertexEH/DominoPairs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type} {t k : ℕ}

def LowDegreePair (G : SimpleGraph V) (X Y : Finset V) (x : ℝ) : Prop :=
  (∀ v ∈ X, (degIn G v Y : ℝ) ≤ x * sz Y) ∧ (∀ v ∈ Y, (degIn G v X : ℝ) ≤ x * sz X)

def SmallError (G : SimpleGraph V) (B : I → Finset V) (z : ℝ) : Prop :=
  Pairwise (fun i j => min (density G (B i) (B j)) (density Gᶜ (B i) (B j)) ≤ z)

def ErrorIn (G : SimpleGraph V) (X : Finset V) (l w z : ℝ) : Prop :=
  ∃ k : ℕ, l ≤ (k : ℝ) ∧ ∃ B : Fin k → Finset V, Blocks X B (w * sz X) ∧ SmallError G B z

def Retained (A : Fin t → Finset V) (ι : Fin k ↪ Fin t) (B : Fin k → Finset V) (w : ℝ) : Prop :=
  ∀ i, B i ⊆ A (ι i) ∧ (B i).Nonempty ∧ w * sz (A (ι i)) ≤ sz (B i)

def ErrorSub (G : SimpleGraph V) (A : Fin t → Finset V) (l w z : ℝ) : Prop :=
  ∃ k : ℕ, l ≤ (k : ℝ) ∧ ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset V),
    Retained A ι B w ∧ SmallError G B z

def CompleteOrThin (G : SimpleGraph V) (A : I → Finset V) (ε : ℝ) : Prop :=
  Pairwise (fun i j => CompleteTo G (A i) (A j)) ∨
    Pairwise (fun i j => density G (A i) (A j) ≤ ε)

def SparsePart (G : SimpleGraph V) (X : Finset V) (w x : ℝ) : Prop :=
  ∃ Y ⊆ X, w * sz X ≤ sz Y ∧ Sparse G x Y

def unsquared [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧
    ¬ ∃ f : cycleGraph 4 ↪g G, e.1 ∈ Set.range f ∧ e.2 ∈ Set.range f)).card

structure Paired [Fintype V] (G : SimpleGraph V) (A B : I → Finset V) (x : ℝ) : Prop where
  first : Blocks Finset.univ A 0
  second : Blocks Finset.univ B 0
  cross_disjoint : ∀ i j, Disjoint (A i) (B j)
  diagonal : ∀ i, CompleteTo G (A i) (B i)
  off : ∀ i j, i ≠ j → LowDegreePair G (A i) (B j) x

def OffDiagonal (G : SimpleGraph V) (A B : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ B j, G.Adj a b → Full G a (A j) ∧ Full G b (B i)

def OneUniform (G : SimpleGraph V) (A B : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → (∀ a ∈ A i, ¬ Mixed G a (A j)) ∨ (∀ b ∈ B i, ¬ Mixed G b (B j))

end SixVertexEH
end
end

-- Definitions in SixVertexEH/DominoCuts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}

def Distinguishes (G : SimpleGraph V) (A B : Finset V) (u v : V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ u ≠ v ∧ u ∉ A ∧ u ∉ B ∧ v ∉ A ∧ v ∉ B ∧
    Full G u A ∧ EmptyTo G u B ∧ Full G v B ∧ EmptyTo G v A

def CoPart (G : SimpleGraph V) (X C : Finset V) : Prop :=
  C ⊆ X ∧ (subgraphOn Gᶜ C).Connected ∧ CompleteTo G C (X \ C)

def Trimmed (A B X Y : Finset V) (d : ℝ) : Prop :=
  X ⊆ A ∧ Y ⊆ B ∧ sz (A \ X) ≤ d * sz A ∧ sz (B \ Y) ≤ d * sz B

def TrimCut (G : SimpleGraph V) (A B : Finset V) (d x : ℝ) : Prop :=
  ∃ X Y, Trimmed A B X Y d ∧ (cross G X Y : ℝ) ≤ x * sz A * sz B / 4

def AntiIn (G : SimpleGraph V) (A : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ X : Fin k → Finset V, Blocks A X w ∧ Pairwise (fun i j => Anticomplete G (X i) (X j))

def ThinIn (G : SimpleGraph V) (A : Finset V) (k : ℕ) (w x : ℝ) : Prop :=
  ∃ X : Fin k → Finset V, Blocks A X w ∧ Pairwise (fun i j => density G (X i) (X j) ≤ x)

structure ColumnSetting (J : SimpleGraph V) (A B R : Finset V) (N : ℕ) (q : ℝ) : Prop where
  excluded : Avoids Jᶜ domino
  positive : 0 < N
  nonempty : A.Nonempty
  apart : Disjoint A B
  bound : B.card ≤ N
  rows : R ⊆ A
  many : q ^ ((1 : ℝ) / 4) * sz A ≤ sz R
  row_degree : ∀ a ∈ R, q ^ 2 * N ≤ sz (trace J a B)
  col_degree : ∀ b ∈ B, sz (trace J b R) ≤ q ^ ((1 : ℝ) / 4) * sz R
  separated : ∀ a ∈ R, ∀ b ∈ R, J.Adj a b →
    Anticomplete J (trace J a B \ trace J b B) (trace J b B \ trace J a B)

def cutLength (q d : ℝ) : ℕ := ⌈q ^ (-(1 : ℝ) / d)⌉₊

def ExceptionalRow (J : SimpleGraph V) (B : Finset V) (N : ℕ) (p y r : V) (η : ℝ) : Prop :=
  let U := trace J r B
  let S := trace J y U
  let T := trace J p U
  η * (N : ℝ) ^ 2 ≤ (cross J (S ∩ T) (S \ T) : ℝ) ∧
  η * (N : ℝ) ^ 2 ≤ (cross J (S ∩ T) (T \ S) : ℝ)

def WeightedClass (J : SimpleGraph V) (B X : Finset V) (ν : V → ℝ) (q : ℝ) : Prop :=
  ∃ E ⊆ B, (∑ p ∈ E, ν p) ≤ 3 * q ^ ((1 : ℝ) / 100) ∧
    ((∀ p ∈ B \ E, sz (trace J p X) ≤ q ^ 100 * sz X) ∨
     (∃ y ∈ B, 0 < ν y ∧ Full J y X ∧ ∀ p ∈ B \ E, p ≠ y → ¬ J.Adj p y →
        sz (trace J p X) ≤ q ^ 100 * sz X ∨ (1 - q ^ 100) * sz X ≤ sz (trace J p X)))

def incidence (J : SimpleGraph V) (R B : Finset V) (b : V) : ℝ :=
  (∑ r ∈ R, if b ∈ trace J r B then 1 / sz (trace J r B) else 0) / sz R

def conditionalDensity (J : SimpleGraph V) (μ : V → ℝ) (X : Finset V) : ℝ :=
  (∑ x ∈ X, ∑ z ∈ X, if J.Adj x z then μ x * μ z else 0) / (∑ x ∈ X, μ x) ^ 2

def ProfileExclusions (J : SimpleGraph V) (A B : Finset V) (N : ℕ) (q : ℝ) : Prop :=
  ¬ AntiIn J A (cutLength q 1000) (q ^ 5000 * sz A) ∧
  ¬ ThinIn J B (cutLength q 1000) (q ^ 50 * N) (q ^ 100)

def GoodRow (J : SimpleGraph V) (B P W : Finset V) (a : V) (N : ℕ) (q : ℝ) : Prop :=
  W ⊆ trace J a B ∧ Disjoint P (trace J a B) ∧
  sz (trace J a B \ W) ≤ q ^ 1999 * N ∧
  ∀ p ∈ P, ∀ r ∈ P, p ≠ r →
    let X := trace J p W ∩ trace J r W
    let Y := trace J p W \ trace J r W
    let Z := trace J r W \ trace J p W
    let O := W \ (trace J p W ∪ trace J r W)
    let bound := q ^ 2000 * (N : ℝ) ^ 2
    (¬ J.Adj p r → (cross J X Y : ℝ) ≤ bound ∨ (cross J X Z : ℝ) ≤ bound) ∧
    (J.Adj p r → X.Nonempty → (cross J Y Z : ℝ) ≤ bound) ∧
    (J.Adj p r → ∀ z ∈ X, ∀ x ∈ Y, ∀ y ∈ O, J.Adj x y → J.Adj z x ∨ J.Adj z y)

def denseIndex (G : SimpleGraph V) (U : I → Finset V) (x : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ 1 - x ≤ density G (U i) (U j) ∧ 1 - x ≤ density G (U j) (U i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end SixVertexEH
end
end

-- Definitions in SixVertexEH/DominoTransfer.lean
section
open SimpleGraph
namespace SixVertexEH

end SixVertexEH
end

-- Definitions in SixVertexEH/Obstructions.lean
section
open SimpleGraph Filter
namespace SixVertexEH
variable {V L : Type}

def Placed (H : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j → t i ≠ t j ∧ ¬ H.Adj (t i) (t j)

def Slide (H : SimpleGraph V) (t u : Fin 3 → V) : Prop :=
  Placed H u ∧ ∃ i, H.Adj (t i) (u i) ∧ ∀ j, j ≠ i → u j = t j

def Rotation (H : SimpleGraph V) : Prop :=
  ∃ t, Placed H t ∧ Relation.ReflTransGen (Slide H) t (fun i => t (i + 1))

structure Labelling (F : SimpleGraph V) (L : Type) where
  val : ∀ x y, F.Adj x y → L
  symm : ∀ x y (h : F.Adj x y), val x y h = val y x h.symm

def HasLabel {F : SimpleGraph V} (f : Labelling F L) (x y : V) (l : L) : Prop :=
  ∃ h : F.Adj x y, f.val x y h = l

structure ThreeRules [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) : Prop where
  triangle : ∀ x y z a b c, HasLabel f x y a → HasLabel f y z b → HasLabel f z x c →
    (a = c ∧ a < b) ∨ (a = b ∧ a < c) ∨ (b = c ∧ b < a)
  nested : ∀ x y z a b, HasLabel f x y a → HasLabel f x z b → a < b → F.Adj y z
  square : ∀ x y z w a b c d, HasLabel f x y a → HasLabel f y z b →
    HasLabel f z w c → HasLabel f w x d → x ≠ z → y ≠ w → ¬ F.Adj x z → ¬ F.Adj y w →
    (a = d ∧ b = c) ∨ (a = b ∧ c = d)

def Above [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) (a : L) (x y : V) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ l, HasLabel f u v l ∧ a ≤ l) x y

def RuleD [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) : Prop :=
  ∀ y z s, HasLabel f y z s → ∀ p q r, p < s → ¬ p ≤ q → ¬ q ≤ s → ¬ p ≤ r → ¬ r ≤ s →
    ¬ ∃ x, Above f p y x ∧ Above f q y x ∧ Above f r z x

def AdmitsThree (F : SimpleGraph V) : Prop :=
  ∃ (L : Type) (_ : PartialOrder L) (f : Labelling F L), ThreeRules f

end SixVertexEH
end

-- Definitions in SixVertexEH/Words.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical
namespace SixVertexEH

structure Scale where
  g : ℕ
  k : ℕ
  e : ℕ
  large : 200 ≤ g
  k_pos : 0 < k
  e_pos : 0 < e

namespace Scale

def levels (s : Scale) := 5 * s.g

def height (s : Scale) := 100 ^ (s.levels + 1)

def power (s : Scale) := s.g * s.height

def cap (s : Scale) := s.levels * s.height

def rows (s : Scale) := s.k ^ 3

def count (s : Scale) (i : ℕ) := s.rows ^ (20 ^ i : ℕ)

def dim (s : Scale) := s.count s.levels

def width (s : Scale) := s.dim / s.rows

def expn (s : Scale) := 1000 * s.dim * s.e

def gridSize (s : Scale) (r : ℕ) := r ^ s.expn

def letters (s : Scale) (r : ℕ) := (s.gridSize r) ^ (s.dim ^ 4)

def fill (s : Scale) (r : ℕ) := (s.letters r) ^ s.width

def Valid (s : Scale) : Prop :=
  2000 * (s.power + 1) ^ 2 ≤ s.k ∧ 4 * s.height ≤ s.k ∧
  100 < s.rows ∧ s.cap < s.rows ∧ 4 * s.power + 1 < s.rows ∧
  s.k ^ 2 ≤ s.width ∧ 16 * s.rows ^ 2 ≤ s.rows ^ 5 ∧
  (s.dim + 1) * 2 ^ s.cap + 1 ≤ s.dim ^ 2 / 8 ∧
  4000 * s.dim ^ 6 * (s.dim + 1) * s.dim ^ 2 < s.k.choose s.height ∧
  2 ^ (s.rows + s.dim) + 1 ≤ s.dim * s.e ∧
  3 * 2 ^ s.rows * (s.dim + 1) ^ 2 ≤ s.expn

abbrev Cell (s : Scale) := Finset (Fin s.dim)

abbrev Family (s : Scale) := Finset s.Cell

abbrev Word (s : Scale) (r : ℕ) := Fin s.dim → Fin (s.letters r)

abbrev Grid (s : Scale) (r : ℕ) := Fin s.expn → Fin r

abbrev Dir (s : Scale) := Fin s.expn → ℝ

def point (s : Scale) {r : ℕ} (v : s.Grid r) : s.Dir := fun i => ((v i).val : ℝ) + 1
end Scale

structure Hierarchy (s : Scale) where
  parts : ℕ → s.Family
  decode : s.Cell → s.Family → s.Family
  number : s.Family → s.Cell → ℕ
  counts : ∀ i ≤ s.levels, (parts i).card = s.count i
  sizes : ∀ i ≤ s.levels, ∀ u ∈ parts i, u.card = s.dim / s.count i
  partition : ∀ i ≤ s.levels, ∀ x : Fin s.dim, ∃! u, u ∈ parts i ∧ x ∈ u
  refine : ∀ i < s.levels, ∀ u ∈ parts (i + 1), ∃ v ∈ parts i, u ⊆ v

namespace Hierarchy
variable {s : Scale}

def Qualifies (H : Hierarchy s) (P : s.Family) : Prop :=
  P ⊆ H.parts 0 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ s.levels ∧ P.card = t * s.height

def indices (H : Hierarchy s) (P : s.Family) : s.Family :=
  insert Finset.univ (H.parts (P.card / s.height))

def childrenIn (H : Hierarchy s) (i : ℕ) (u Z : s.Cell) : s.Family :=
  (H.parts (i + 1)).filter (fun v => v ⊆ u ∧ v ⊆ Z)

def Valid (H : Hierarchy s) : Prop :=
  (∀ P ⊆ H.parts 0, P.card ≤ s.cap →
    let U := H.parts (P.card / s.height)
    Set.InjOn (H.number P) (U : Set s.Cell) ∧
    ∀ u ∈ U, 1 ≤ H.number P u ∧ H.number P u ≤ s.dim) ∧
  ∀ i < s.levels, ∀ u ∈ H.parts i, ∀ C ⊆ H.childrenIn i u Finset.univ,
    H.Qualifies (H.decode u C)

def Admissible (H : Hierarchy s) (P L : s.Family) : Prop :=
  let Z := L.biUnion id
  H.Qualifies P ∧ L ⊆ H.parts (P.card / s.height) ∧
    (H.parts 0).filter (fun u => u ⊆ Z) = P ∧
    ∀ i < P.card / s.height, ∀ u ∈ H.parts i, ¬ u ⊆ Z →
      H.decode u (H.childrenIn i u Z) = P

def Label (H : Hierarchy s) :=
  {a : s.Family × s.Cell // ∃ L : s.Family, H.Admissible a.1 L ∧ L.biUnion id = a.2}

instance labelOrder (H : Hierarchy s) : PartialOrder H.Label where
  le a b := a.val = b.val ∨ (a.val.1 ⊂ b.val.1 ∧ a.val.2 ⊆ b.val.2)
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with he | h
    · rw [show a = b from Subtype.ext he]
      exact hbc
    rcases hbc with he | g
    · rw [show c = b from (Subtype.ext he).symm]
      exact Or.inr h
    exact Or.inr ⟨lt_trans h.1 g.1, Finset.Subset.trans h.2 g.2⟩
  le_antisymm a b hab hba := by
    rcases hab with he | h
    · exact Subtype.ext he
    rcases hba with he | g
    · exact Subtype.ext he.symm
    exact (lt_asymm h.1 g.1).elim

abbrev Sig (H : Hierarchy s) (r : ℕ) :=
  (↥((H.parts 0).powerset) × s.Cell) → s.Grid r
end Hierarchy

structure WordData (s : Scale) (H : Hierarchy s) (r : ℕ) where
  localMap : s.Family → s.Cell → s.Word r → s.Grid r
  pad : s.Grid r
  grid : SimpleGraph (s.Grid r)
  palette : Finset (s.Family ⊕ ℕ)
  color : s.Grid r → s.Grid r → (s.Family ⊕ ℕ)
  allow : s.Family → s.Dir → H.Sig r → (s.Cell → s.Grid r) → (s.Cell → s.Grid r) → Prop

namespace WordData
variable {s : Scale} {H : Hierarchy s} {r : ℕ}

def signature (D : WordData s H r) (Z : s.Cell) (x : s.Word r) : H.Sig r :=
  fun i => if i.1.val.card ≤ s.cap ∧ i.2 ∈ H.indices i.1.val ∧ i.2 ⊆ Z
    then D.localMap i.1.val i.2 x else D.pad

def vector (D : WordData s H r) (P L : s.Family) (x : s.Word r) : s.Cell → s.Grid r :=
  fun u => if u ∈ H.parts (P.card / s.height) \ L then D.localMap P u x else D.pad

def Meet (H : Hierarchy s) (σ τ : H.Sig r) (ξ η : s.Cell → s.Grid r) : Prop :=
  ∃ i u, σ i = ξ u ∧ ξ u ≠ η u ∧ η u = τ i

def Valid (D : WordData s H r) : Prop :=
  (∀ P ⊆ H.parts 0, P.card ≤ s.cap → ∀ u ∈ H.indices P, ∀ x y,
    (∀ i ∈ u, x i = y i) → D.localMap P u x = D.localMap P u y) ∧
  (∀ P L, H.Admissible P L → Sum.inl L ∈ D.palette) ∧
  (∀ v w, D.grid.Adj v w → D.color v w ∈ D.palette ∧ D.color v w = D.color w v) ∧
  (∀ a b c, D.grid.Adj a b → D.grid.Adj b c → ¬ D.grid.Adj c a) ∧
  (∀ a b c d, D.grid.Adj a b → D.grid.Adj b c → D.grid.Adj c d → D.grid.Adj d a →
    a = c ∨ b = d) ∧
  (∀ X Y : Finset (s.Grid r), (s.gridSize r : ℝ) ^ ((19 : ℝ) / 20) ≤ sz X →
    (s.gridSize r : ℝ) ^ ((19 : ℝ) / 20) ≤ sz Y → ∀ a ∈ D.palette,
    ∃ x ∈ X, ∃ y ∈ Y, D.grid.Adj x y ∧ D.color x y = a) ∧
  (∀ P, H.Qualifies P → ∀ w σ ξ η, D.allow P w σ ξ η → D.allow P (-w) σ η ξ) ∧
  (∀ P Q, H.Qualifies P → H.Qualifies Q → ∀ w z σ σ' τ τ' ξ ξ' η η' u u' v v',
    D.allow P w σ ξ η → D.allow P w σ' ξ' η' → D.allow Q z τ u v → D.allow Q z τ' u' v' →
    ¬ (Meet H σ σ' u v ∧ Meet H τ τ' ξ η)) ∧
  (∀ P, H.Qualifies P → ∀ σ (Y : Finset s.Dir), (s.gridSize r : ℝ) ^ ((1 : ℝ) / 20) ≤ sz Y →
    (∀ p ∈ Y, ∃ (v : s.Grid r) (i : ℕ), 1 ≤ i ∧ i ≤ s.dim ∧ p = (i : ℝ)⁻¹ • s.point v) →
    ∀ ξ : s.Dir → s.Cell → s.Grid r, ∃ p ∈ Y, ∃ p' ∈ Y, p ≠ p' ∧ D.allow P (p' - p) σ (ξ p) (ξ p'))

def Edge (D : WordData s H r) (P L : s.Family) (x y : s.Word r) : Prop :=
  let Z := L.biUnion id
  let j := D.localMap P Finset.univ
  H.Admissible P L ∧ (∀ i ∈ Z, x i = y i) ∧
    (∀ Q ⊂ P, ∀ u ∈ H.indices Q, D.localMap Q u x = D.localMap Q u y) ∧
    D.grid.Adj (j x) (j y) ∧ D.color (j x) (j y) = Sum.inl L ∧
    ∃ w : s.Dir, w ≠ 0 ∧
      (∀ u ∈ H.parts (P.card / s.height) \ L,
        s.point (D.localMap P u y) - s.point (D.localMap P u x) = (H.number P u : ℝ) • w) ∧
      D.allow P w (D.signature Z x) (D.vector P L x) (D.vector P L y)

def Realizes (D : WordData s H r) (F : SimpleGraph (s.Word r)) : Prop :=
  ∀ x y, F.Adj x y ↔ ∃ P L, D.Edge P L x y

end WordData

def Recovery {s : Scale} (H : Hierarchy s) : Prop :=
  ∀ i < s.levels, ∀ P, H.Qualifies P → ∀ S₀ : s.Cell, ∀ A ⊆ H.parts i,
  let I := A ×ˢ (Finset.univ : Finset (Fin (2 * s.rows ^ 2)))
  ∀ v Z : (s.Cell × Fin (2 * s.rows ^ 2)) → s.Cell,
    (∀ j ∈ I, v j ∈ H.childrenIn i j.1 S₀ ∧ ¬ v j ⊆ Z j) →
    (∀ j ∈ I, ∀ l ∈ I, j ≠ l → v j ⊆ Z l) →
    ∃ U ⊆ I, ∀ u ∈ A, H.decode u (H.childrenIn i u (S₀.filter (fun a => ∀ j ∈ U, a ∈ Z j))) = P

def ShortLists {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r) : Prop :=
  ∀ (v : s.Cell) (j : ℕ), j ≤ s.cap →
  let choices := (H.parts 0).powerset.filter (fun P => P.card = j ∧ v ∈ H.indices P)
  ∀ L : s.Family → s.Word r → Finset (s.Grid r),
    (∀ P ∈ choices, ∀ x, (L P x).card ≤ s.gridSize r / r ^ s.e) →
    (∀ P ∈ choices, ∀ x y, (∀ T ⊆ P, ∀ u ∈ H.indices T, (T, u) ≠ (P, v) →
       D.localMap T u x = D.localMap T u y) → L P x = L P y) →
    let good := Finset.univ.filter (fun x : s.Word r =>
      4000 * s.dim ^ 6 ≤ (choices.filter (fun P => D.localMap P v x ∈ L P x)).card)
    (good.image (fun x => fun i : v => x i.val)).card < s.gridSize r ^ (s.dim ^ 2 / 8)

end SixVertexEH
end
end

-- Definitions in SixVertexEH/Ramsey.lean
section
open SimpleGraph Filter
namespace SixVertexEH

def admOrders {V : Type} (H : SimpleGraph V) (s t : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin n), Avoids G H ∧ G.indepNum < s ∧ G.cliqueNum < t}

end SixVertexEH
end

-- Definitions in SixVertexEH/Main.lean
section
open SimpleGraph
namespace SixVertexEH

end SixVertexEH
end
