import AllResults

/-!
# Checks on small and degenerate inputs
These examples have no dependence on any of the pending paper results.
-/

open SimpleGraph
namespace SixVertexEH

example : ∀ i j : Fin 6, graphN.Adj i j ↔
    (![![false, true, false, false, false, true],
       ![true, false, true, true, false, true],
       ![false, true, false, false, false, false],
       ![false, true, false, false, true, true],
       ![false, false, false, true, false, false],
       ![true, true, false, true, false, false]] i j) = true := by
  unfold graphN
  decide

example : ∀ i j : Fin 6, graphJ.Adj i j ↔
    (![![false, true, false, false, false, true],
       ![true, false, true, false, false, true],
       ![false, true, false, true, false, true],
       ![false, false, true, false, true, true],
       ![false, false, false, true, false, false],
       ![true, true, true, true, false, false]] i j) = true := by
  unfold graphJ
  decide

example : ∀ i j : Fin 6, graphE.Adj i j ↔
    (![![false, true, false, false, false, false],
       ![true, false, true, false, false, false],
       ![false, true, false, true, false, true],
       ![false, false, true, false, true, false],
       ![false, false, false, true, false, false],
       ![false, false, true, false, false, false]] i j) = true := by
  unfold graphE
  decide

example : ∀ i j : Fin 6, bird.Adj i j ↔
    (![![false, true, false, false, false, false],
       ![true, false, true, false, false, true],
       ![false, true, false, true, false, true],
       ![false, false, true, false, true, false],
       ![false, false, false, true, false, false],
       ![false, true, true, false, false, false]] i j) = true := by
  unfold bird
  decide

example : ∀ i j : Fin 6, graphF.Adj i j ↔
    (![![false, true, false, false, false, true],
       ![true, false, true, false, false, true],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, true],
       ![false, false, false, true, false, false],
       ![true, true, false, true, false, false]] i j) = true := by
  unfold graphF
  decide

example : ∀ i j : Fin 6, sixPath.Adj i j ↔
    (![![false, true, false, false, false, false],
       ![true, false, true, false, false, false],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, false],
       ![false, false, false, true, false, true],
       ![false, false, false, false, true, false]] i j) = true := by
  unfold sixPath
  decide

example : ∀ i j : Fin 6, net.Adj i j ↔
    (![![false, true, true, true, false, false],
       ![true, false, true, false, true, false],
       ![true, true, false, false, false, true],
       ![true, false, false, false, false, false],
       ![false, true, false, false, false, false],
       ![false, false, true, false, false, false]] i j) = true := by
  unfold net
  decide

example : ∀ i j : Fin 6, sixCycle.Adj i j ↔
    (![![false, true, false, false, false, true],
       ![true, false, true, false, false, false],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, false],
       ![false, false, false, true, false, true],
       ![true, false, false, false, true, false]] i j) = true := by
  unfold sixCycle
  decide

example : ∀ i j : Fin 6, squareLeaves.Adj i j ↔
    (![![false, true, false, true, true, false],
       ![true, false, true, false, false, true],
       ![false, true, false, true, false, false],
       ![true, false, true, false, false, false],
       ![true, false, false, false, false, false],
       ![false, true, false, false, false, false]] i j) = true := by
  unfold squareLeaves
  decide

example : ∀ i j : Fin 6, pentagonLeaf.Adj i j ↔
    (![![false, true, false, false, true, true],
       ![true, false, true, false, false, false],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, false],
       ![true, false, false, true, false, false],
       ![true, false, false, false, false, false]] i j) = true := by
  unfold pentagonLeaf
  decide

example : ∀ i j : Fin 6, houseLeaf.Adj i j ↔
    (![![false, true, false, false, true, true],
       ![true, false, true, false, true, false],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, false],
       ![true, true, false, true, false, false],
       ![true, false, false, false, false, false]] i j) = true := by
  unfold houseLeaf
  decide

example : ∀ i j : Fin 6, domino.Adj i j ↔
    (![![false, true, false, true, false, true],
       ![true, false, true, false, false, false],
       ![false, true, false, true, false, false],
       ![true, false, true, false, true, false],
       ![false, false, false, true, false, true],
       ![true, false, false, false, true, false]] i j) = true := by
  unfold domino
  decide

example : ∀ i j : Fin 6, graphA.Adj i j ↔
    (![![false, true, false, false, true, true],
       ![true, false, true, false, false, true],
       ![false, true, false, true, false, false],
       ![false, false, true, false, true, false],
       ![true, false, false, true, false, false],
       ![true, true, false, false, false, false]] i j) = true := by
  unfold graphA
  decide

example : bull.Adj 1 4 ∧ ¬ bull.Adj 2 4 := by unfold bull; decide
example : house.Adj 1 4 ∧ ¬ house.Adj 0 3 := by unfold house; decide

example : ¬ (edgeGraph 1 [(0,0)]).Adj 0 0 := by decide

example : ¬ Avoids net net := fun h => h ⟨Embedding.refl⟩

example : Avoids (⊥ : SimpleGraph (Fin 0)) graphA := by
  rintro ⟨f⟩
  exact Fin.elim0 (f 0)

example (G : SimpleGraph (Fin 0)) : homNum G = 0 := by
  unfold homNum
  rw [← G.cliqueNum_compl, cliqueNum_of_isEmpty, cliqueNum_of_isEmpty]
  rfl

example : homNum (⊥ : SimpleGraph (Fin 4)) = 4 := by
  unfold homNum
  rw [← cliqueNum_compl, compl_bot, cliqueNum_top, cliqueNum_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

example (G : SimpleGraph (Fin 3)) : homOn G ∅ = 0 := by
  unfold homOn homNum
  rw [← cliqueNum_compl, cliqueNum_of_isEmpty, cliqueNum_of_isEmpty]
  rfl

example : ¬ Works graphN 0 := fun h => lt_irrefl _ h.1

example : EH (⊥ : SimpleGraph (Fin 0)) := by
  refine ⟨1, zero_lt_one, fun n _ G h => False.elim (h ⟨?_⟩)⟩
  exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun {i} => Fin.elim0 i⟩

example {V : Type} (G : SimpleGraph V) (v : V) : trace G v ∅ = ∅ := by simp [trace]

example {V : Type} (G : SimpleGraph V) (v : V) : traces G {v} ∅ = {∅} := by
  simp [traces, trace]

example {V : Type} (G : SimpleGraph V) (v : V) : degIn G v {v} = 0 := by
  simp [degIn, trace]

example {V : Type} (G : SimpleGraph V) (v : V) : Full G v ∅ ∧ EmptyTo G v ∅ ∧ ¬ Mixed G v ∅ := by
  simp [Mixed, Full, EmptyTo]

example {V : Type} (G : SimpleGraph V) (X : Finset V) :
    CompleteTo G X ∅ ∧ Anticomplete G ∅ X := by simp [CompleteTo, Full, Anticomplete]

example {V : Type} (G : SimpleGraph V) (X : Finset V) : ModuleOn G X X := by
  exact ⟨Finset.Subset.refl _, fun _ h h' => (h' h).elim⟩

example {V : Type} (G : SimpleGraph V) : PrimeOn G ∅ := by
  intro M hm _
  exact Finset.subset_empty.mp hm.1

example {V : Type} (G : SimpleGraph V) (X : Finset V) :
    cross G X ∅ = 0 ∧ density G X ∅ = 0 := by simp [density, cross]

example {V : Type} (G : SimpleGraph V) (v : V) : Restricted G 0 {v} := by
  left
  simp [Sparse, degIn, trace]

example {V : Type} (G : SimpleGraph V) (v : V) : RestrictionIn G {v} 0 1 := by
  exact ⟨{v}, le_rfl, by simp [sz], Or.inl (by simp [Sparse, degIn, trace])⟩

example {V : Type} (G : SimpleGraph V) (X : Finset V) (w : ℝ) :
    HomogeneousBlockade G X 0 w ∧ LayoutIn G X 0 w 0 := by
  have hb : Blocks X Fin.elim0 w :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  exact ⟨⟨_, hb, Or.inl (fun {i} => Fin.elim0 i)⟩, ⟨_, hb, fun {i} => Fin.elim0 i⟩⟩

example {V : Type} (G : SimpleGraph V) (X : Finset V) : LargePair G X 0 0 := by
  refine ⟨∅, ∅, ?_⟩
  simp [sz, Anticomplete]

example {V : Type} (G : SimpleGraph V) (X : Finset V) :
    ¬ ∃ (e : Fin 1 → V) (r : V), RootedComb G X (fun _ => ∅) e r 0 := by
  rintro ⟨e, r, h⟩
  exact Finset.not_nonempty_empty (h.1.1 0).2.1

example {V : Type} (G : SimpleGraph V) (e : Fin 2 → V) (h : e 0 = e 1) :
    ¬ Handles G (fun _ => ∅) e := by
  intro he
  exact zero_ne_one (he.1 h)

example {V : Type} (G : SimpleGraph V) (R P : Finset V) (r : V) :
    ¬ Marker G R P r r := by
  intro h
  exact G.loopless.irrefl _ h.2.2.2.2.2.1

example (G : SimpleGraph (Fin 1)) : ¬ AddsLeaf G G 0 := by
  rintro ⟨f, a, ha, _⟩
  exact ha ⟨0, Subsingleton.elim _ _⟩

example (G : SimpleGraph (Fin 1)) :
    ¬ Substitution G G 0 (⊥ : SimpleGraph (Fin 0)) := by
  rintro ⟨_, f, _⟩
  exact Fin.elim0 (f 0)

example (G : SimpleGraph (Fin 1)) (m : ℕ) : hitCount G ∅ m 1 = 0 := by
  unfold hitCount
  apply Finset.card_eq_zero.mpr
  ext f
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, Y, hy, hv, _⟩
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨i, _⟩ := hv y hy'
  exact Finset.notMem_empty _ (f i).property

example (G : SimpleGraph (Fin 1)) (F : SimpleGraph (Fin 0)) : copies F G = 1 := by
  have h : ∀ f : Fin 0 → Fin 1, Function.Injective f ∧ ∀ u v, (F.Adj u v ↔ G.Adj (f u) (f v)) :=
    fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  simp [copies, h]

example (G : SimpleGraph (Fin 1)) : ¬ Viral G 1 := fun h => (by norm_num : ¬ (2:ℝ) ≤ 1) h.1
example (G : SimpleGraph (Fin 1)) : ¬ TraceCondition G 0 :=
  fun h => (by norm_num : ¬ (1:ℝ) ≤ 0) h.1
example (G : SimpleGraph (Fin 1)) : ¬ MixingCondition G G 0 :=
  fun h => lt_irrefl _ h.1

-- A two-by-one pair of density one half can have a vertex of relative degree one.
example : density net {0, 1} {3} = 1 / 2 ∧
    (1 / 2 : ℝ) * sz ({3} : Finset (Fin 6)) < (degIn net 0 {3} : ℝ) := by
  have h : net.Adj 0 3 := by unfold net; decide
  have h' : ¬ net.Adj 1 3 := by unfold net; decide
  norm_num [density, cross, sz, degIn, trace, Finset.product_singleton,
    Finset.filter_insert, Finset.filter_singleton, h, h']

-- The complement of the rooted comb turns a handle and its root into a marker.
example {V : Type} {G : SimpleGraph V} {T : ℕ} {B : Fin T → Finset V}
    {X : Finset V} {e : Fin T → V} {r : V} {w : ℝ}
    (h : RootedComb Gᶜ X B e r w) (i : Fin T) (R P : Finset V) (hR : R ⊆ B i)
    (hP : ∀ v ∈ P, ∃ j, j ≠ i ∧ v ∈ B j) : Marker G R P (e i) r := by
  obtain ⟨hB, he, _, hr⟩ := h
  have heP : e i ∉ P := by
    intro hp
    obtain ⟨j, _, hj⟩ := hP _ hp
    exact (he.2 i j).1 hj
  have hrP : r ∉ P := by
    intro hp
    obtain ⟨j, _, hj⟩ := hP _ hp
    exact (hr j).2.2.2.1 hj
  refine ⟨?_, fun h' => (he.2 i i).1 (hR h'), heP, fun h' => (hr i).2.2.2.1 (hR h'),
    hrP, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j, hji, hj⟩ := hP _ hv'
    exact Finset.disjoint_left.mp (hB.2 hji.symm) (hR hv) hj
  · exact SimpleGraph.Adj.symm (by
      by_contra ha
      exact (hr i).2.2.1 ((G.compl_adj _ _).mpr ⟨(hr i).2.1, ha⟩))
  · intro v hv
    obtain ⟨j, hji, hj⟩ := hP v hv
    by_contra ha
    have hn : e i ≠ v := fun eq => heP (eq.symm ▸ hv)
    exact hji.symm (((he.2 i j).2 v hj).mp ((G.compl_adj _ _).mpr ⟨hn, ha⟩))
  · exact fun v hv => ((G.compl_adj _ _).mp (((he.2 i i).2 v (hR hv)).mpr rfl)).2
  · exact fun v hv => ((G.compl_adj _ _).mp ((hr i).2.2.2.2 v (hR hv))).2
  · intro v hv
    obtain ⟨j, _, hj⟩ := hP v hv
    exact ((G.compl_adj _ _).mp ((hr j).2.2.2.2 v hj)).2

example : sixCycle = cycleGraph 6 := by
  ext i j
  revert i j
  unfold sixCycle
  decide

example : sixPath = pathGraph 6 := by
  ext i j
  revert i j
  unfold sixPath
  simp only [pathGraph_adj]
  decide

example : ∀ i j : Fin 6, domino.Adj i j ↔
    sixCycle.Adj i j ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  unfold domino sixCycle
  decide

example : ∀ i j : Fin 6, graphA.Adj i j ↔
    pentagonLeaf.Adj i j ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  unfold graphA pentagonLeaf
  decide

end SixVertexEH


open SimpleGraph
namespace SixVertexEH

/-- For six vertices it suffices to examine the 64 membership vectors.
Each accepted vector is constant true or has at most one true entry. -/
theorem primeSix_of_vectors (G : SimpleGraph (Fin 6))
    (test : ∀ a b c d e f : Bool,
      let s := ![a,b,c,d,e,f]
      (∀ v, s v = false →
        ((∀ i, s i = true → G.Adj v i) ∨ (∀ i, s i = true → ¬G.Adj v i))) →
      ((∀ i, s i = true) ∨ (∀ i j, s i = true → s j = true → i = j))) :
    PrimeOn G Finset.univ := by
  intro M hM hn
  let x := fun i => decide (i ∈ M)
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  have ht := test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  dsimp only at ht
  rw [hx] at ht
  simp only [x, decide_eq_true_eq, decide_eq_false_iff_not] at ht
  rcases ht (fun v hv => hM.2 v (Finset.mem_univ _) hv) with hall | hsmall
  · exact Finset.eq_univ_of_forall hall
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hn
    exact (hij (hsmall i j hi hj)).elim

example : PrimeOn graphN Finset.univ := by
  apply primeSix_of_vectors
  unfold graphN
  decide +kernel

example : PrimeOn graphJ Finset.univ := by
  apply primeSix_of_vectors
  unfold graphJ
  decide +kernel

example : PrimeOn graphE Finset.univ := by
  apply primeSix_of_vectors
  unfold graphE
  decide +kernel

example : PrimeOn bird Finset.univ := by
  apply primeSix_of_vectors
  unfold bird
  decide +kernel

example : PrimeOn graphF Finset.univ := by
  apply primeSix_of_vectors
  unfold graphF
  decide +kernel

example : PrimeOn sixPath Finset.univ := by
  apply primeSix_of_vectors
  unfold sixPath
  decide +kernel

example : PrimeOn net Finset.univ := by
  apply primeSix_of_vectors
  unfold net
  decide +kernel

example : PrimeOn sixCycle Finset.univ := by
  apply primeSix_of_vectors
  unfold sixCycle
  decide +kernel

example : PrimeOn squareLeaves Finset.univ := by
  apply primeSix_of_vectors
  unfold squareLeaves
  decide +kernel

example : PrimeOn pentagonLeaf Finset.univ := by
  apply primeSix_of_vectors
  unfold pentagonLeaf
  decide +kernel

example : PrimeOn houseLeaf Finset.univ := by
  apply primeSix_of_vectors
  unfold houseLeaf
  decide +kernel

example : PrimeOn domino Finset.univ := by
  apply primeSix_of_vectors
  unfold domino
  decide +kernel

example : PrimeOn graphA Finset.univ := by
  apply primeSix_of_vectors
  unfold graphA
  decide +kernel

end SixVertexEH


open SimpleGraph Filter
namespace SixVertexEH

-- Absence of a graph embedding agrees with absence of an injective comap.
example {U V : Type} (G : SimpleGraph V) (H : SimpleGraph U) :
    Avoids G H ↔ ¬ ∃ f : U ↪ V, H = G.comap f := by
  constructor
  · rintro ha ⟨f, rfl⟩
    exact ha ⟨⟨f, by intro i j; rfl⟩⟩
  · rintro ha ⟨f⟩
    refine ha ⟨f.toEmbedding, ?_⟩
    ext i j
    exact f.map_adj_iff.symm

-- Relabelling preserves the full exponent, even for small hosts.
example {U V : Type} {H : SimpleGraph U} {K : SimpleGraph V}
    (e : H ≃g K) (c : ℝ) (h : Works H c) : Works K c := by
  refine ⟨h.1, fun n hn G hG => h.2 n hn G ?_⟩
  rintro ⟨f⟩
  exact hG ⟨f.comp e.symm.toEmbedding⟩

-- Complementing swaps the two homogeneous numbers and preserves the full exponent.
example {U : Type} (H : SimpleGraph U) (c : ℝ) : Works H c ↔ Works Hᶜ c := by
  have step : ∀ K : SimpleGraph U, Works K c → Works Kᶜ c := by
    intro K h
    refine ⟨h.1, fun n hn G hG => ?_⟩
    have hg : Avoids Gᶜ K := by
      rintro ⟨f⟩
      apply hG
      have f' : Kᶜ ↪g Gᶜᶜ := Embedding.complEquiv f
      rw [compl_compl] at f'
      exact ⟨f'⟩
    simpa only [homNum, indepNum_compl, cliqueNum_compl, max_comm] using h.2 n hn Gᶜ hg
  exact ⟨step H, fun h => by simpa using step Hᶜ h⟩

-- The all-orders convention implies the eventual-order convention of the local
-- six-cycle library. This direction suffices to transfer a negative answer.
example {U V : Type} {H : SimpleGraph U} {K : SimpleGraph V}
    (e : H ≃g K) (he : EH H) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ f : V ↪ Fin n, K = G.comap f) →
      (G.indepNum : ℝ) ≥ (n : ℝ) ^ c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ) ^ c := by
  obtain ⟨c, hc, hh⟩ := he
  refine ⟨c, hc, (eventually_gt_atTop 0).mono ?_⟩
  intro n hn G h
  have ha : Avoids G H := by
    rintro ⟨f⟩
    let g := f.comp e.symm.toEmbedding
    refine h ⟨g.toEmbedding, ?_⟩
    ext i j
    exact g.map_adj_iff.symm
  have hle := hh n hn G ha
  rw [homNum, Nat.cast_max, le_max_iff] at hle
  exact hle

/-- An induced embedding carries each finite clique to a clique of the same size. -/
theorem cliqueNum_le_embedding {V W : Type} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨X, hX⟩ := G.exists_isNClique_cliqueNum
  have hY : H.IsClique (X.map f.toEmbedding : Finset W) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact f.map_adj_iff.mpr (hX.isClique ha hb (fun e => h (congrArg _ e)))
  simpa only [Finset.card_map, hX.card_eq] using hY.card_le_cliqueNum

/-- Both kinds of homogeneous sets transfer through induced embeddings. -/
theorem homNum_le_embedding {V W : Type} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) : homNum G ≤ homNum H := by
  have hi : Gᶜ.cliqueNum ≤ Hᶜ.cliqueNum := cliqueNum_le_embedding (Embedding.complEquiv f)
  rw [cliqueNum_compl, cliqueNum_compl] at hi
  exact max_le_max hi (cliqueNum_le_embedding f)

-- Every finite graph can be relabelled on Fin n. The EH conclusion transfers
-- back to the actual host via invariance of clique and independence numbers.
example {U V : Type} [Fintype V] [Nonempty V] (H : SimpleGraph U) (G : SimpleGraph V)
    (c : ℝ) (h : Works H c) (hG : Avoids G H) :
    (Fintype.card V : ℝ) ^ c ≤ (homNum G : ℝ) := by
  let e := Fintype.equivFin V
  let K := G.comap e.symm
  let f : K ≃g G := ⟨e.symm, by intro i j; rfl⟩
  have ha : Avoids K H := by
    rintro ⟨g⟩
    exact hG ⟨f.toEmbedding.comp g⟩
  have hle := h.2 _ Fintype.card_pos K ha
  exact hle.trans (Nat.cast_le.mpr (homNum_le_embedding f.toEmbedding))

end SixVertexEH

section FurtherChecks
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type} (G : SimpleGraph V) (X : Finset V)

example : ¬ (pentagonLayers 2).Adj (0, 0) (0, 1) := by
  change ¬ (cycleGraph 5).Adj 0 0
  simp

example : (pentagonLayers 2).Adj (0, 1) (4, 0) := by
  change (cycleGraph 5).Adj 0 4
  decide

example (e r : V) : ¬ TraceSetting G net X ∅ e r := by
  intro h
  simpa using h.pins

example : primeLoss G X ∅ = 0 := by simp [primeLoss]

example : RectanglePartition G ∅ X 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  simp

example (v : V) : supportOf (fun _ : Fin 3 => ({v} : Finset V)) v = Finset.univ := by
  simp [supportOf]

example (v : V) : Petals (fun _ : Fin 1 => ({v} : Finset V)) {v} := by
  exact ⟨∅, fun _ => {v}, by simp, fun _ => by simp, fun {i j} h => (h (Subsingleton.elim i j)).elim⟩

example : ¬ Petals (fun _ : Fin 1 => (∅ : Finset V)) X := by
  rintro ⟨C, E, _, h, _⟩
  obtain ⟨v, hv⟩ := (h 0).2.1
  have hv' := Finset.mem_union_right C hv
  rw [← (h 0).2.2.2] at hv'
  exact Finset.notMem_empty v hv'

example (A : Fin 2 → Finset V) : ¬ Varies A (fun _ _ _ => false) 0 1 := by
  simp [Varies]

example (A : Fin 2 → Finset V) (f : Fin 2 → Fin 2 → V → Bool) :
    (mutualGraph A f).Adj 0 1 ↔ Varies A f 0 1 ∧ Varies A f 1 0 := by
  simp [mutualGraph]

example (A : Fin 2 → Finset V) : LowDegreePair G ∅ ∅ 0 ∧
    (OneUniform G A A ↔ ∀ i j, i ≠ j → ∀ x ∈ A i, ¬ Mixed G x (A j)) := by
  simp [LowDegreePair, OneUniform]

example : SmallError G (fun _ : Fin 1 => X) 0 := by
  exact fun {i j} h => (h (Subsingleton.elim i j)).elim

example (v : V) : ErrorIn G {v} 1 1 0 := by
  refine ⟨1, by simp, fun _ => {v}, ?_, ?_⟩
  · exact ⟨fun _ => by simp, fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
  · exact fun {i j} h => (h (Subsingleton.elim i j)).elim

example : ¬ Retained (fun _ : Fin 1 => X) (Function.Embedding.refl _) (fun _ => ∅) 0 := by
  intro h
  exact Finset.not_nonempty_empty (h 0).2.1

example : ErrorSub G (fun _ : Fin 1 => X) 0 1 0 := by
  exact ⟨0, by simp, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, Fin.elim0,
    fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

example : CompleteOrThin G (fun _ : Fin 1 => X) 0 := by
  exact .inl (fun {i j} h => (h (Subsingleton.elim i j)).elim)

example : SparsePart G ∅ 1 0 := by
  exact ⟨∅, by simp, by simp, by simp [Sparse]⟩

example [Fintype V] : unsquared (⊥ : SimpleGraph V) = 0 := by
  simp [unsquared]

example [Fintype V] (B : Fin 2 → Finset V) (x : ℝ) : ¬ Paired G B B x := by
  intro h
  obtain ⟨a, ha⟩ := (h.first.1 0).2.1
  exact Finset.disjoint_left.mp (h.cross_disjoint 0 0) ha ha

example (B : Fin 2 → Finset V) : OffDiagonal G (fun _ => ∅) B := by
  simp [OffDiagonal]

example (v : V) : ¬ Distinguishes G X X v v := by simp [Distinguishes]

example : ¬ CoPart G X ∅ := by
  intro h
  obtain ⟨v⟩ := h.2.1.nonempty
  exact Finset.notMem_empty _ v.property

example : Trimmed X X X X 0 := by simp [Trimmed, sz]
example : TrimCut G X ∅ 0 0 := by
  exact ⟨X, ∅, by simp [Trimmed, sz], by simp [cross]⟩

example : AntiIn G X 0 0 ∧ ThinIn G X 0 0 0 ∧ PureBlockade G X 0 0 := by
  have hb : Blocks X (Fin.elim0 : Fin 0 → Finset V) 0 :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  exact ⟨⟨_, hb, fun {i} => Fin.elim0 i⟩, ⟨_, hb, fun {i} => Fin.elim0 i⟩,
    ⟨_, hb, fun {i} => Fin.elim0 i⟩⟩

example (N : ℕ) (q : ℝ) : ¬ ColumnSetting G ∅ X ∅ N q := by
  exact fun h => Finset.not_nonempty_empty h.nonempty

example : cutLength 1 32 = 1 := by simp [cutLength]

example (p y r : V) : ¬ ExceptionalRow G ∅ 1 p y r 1 := by
  simp [ExceptionalRow, cross, trace]

example (ν : V → ℝ) : WeightedClass G ∅ X ν 1 := by
  refine ⟨∅, by simp, ?_, Or.inl (by simp)⟩
  simp

example (v : V) : incidence G ∅ X v = 0 := by simp [incidence]
example (μ : V → ℝ) : conditionalDensity G μ ∅ = 0 := by simp [conditionalDensity]

example (a : V) : GoodRow G ∅ ∅ ∅ a 1 1 := by simp [GoodRow, trace, sz]
example (e : ℝ) : ¬ (denseIndex G (fun _ : Fin 1 => X) e).Adj 0 0 := by simp

example (v : V) : ¬ Placed G (fun _ => v) := fun h => (h 0 1 (by decide)).1 rfl

example (t u : Fin 3 → V) : ¬ Slide (⊥ : SimpleGraph V) t u := by simp [Slide]

example : ¬ Rotation (⊥ : SimpleGraph (Fin 1)) := by
  rintro ⟨t, ht, _⟩
  exact (ht 0 1 (by decide)).1 (Subsingleton.elim _ _)

example {L : Type} [PartialOrder L] (f : Labelling G L) (x : V) (a : L) :
    Above f a x x ∧ ¬ HasLabel f x x a := by
  exact ⟨.refl, fun ⟨h, _⟩ => G.loopless.irrefl _ h⟩

example : AdmitsThree (⊥ : SimpleGraph (Fin 0)) := by
  refine ⟨ℕ, inferInstance, ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩,
    fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩

example {L : Type} [PartialOrder L] (f : Labelling (⊥ : SimpleGraph V) L) : RuleD f := by
  rintro y z s ⟨h, _⟩
  exact h.elim

example (s : Scale) : s.fill 1 = 1 := by
  simp [Scale.fill, Scale.letters, Scale.gridSize]

example (s : Scale) : 200 ≤ s.g ∧ 1000 ≤ s.levels := by
  have h := s.large
  unfold Scale.levels
  omega

example (s : Scale) (h : s.Valid) : s.cap < s.rows ∧ s.height * 4 ≤ s.k := by
  exact ⟨h.2.2.2.1, by rw [Nat.mul_comm]; exact h.2.1⟩

example (s : Scale) (H : Hierarchy s) : ¬ H.Qualifies ∅ := by
  rintro ⟨_, t, ht, _, he⟩
  have hp : 0 < t * s.height := Nat.mul_pos ht (by unfold Scale.height; positivity)
  exact (Nat.ne_of_gt hp) he.symm

example (s : Scale) (H : Hierarchy s) (P : s.Family) :
    Finset.univ ∈ H.indices P := by simp [Hierarchy.indices]

example (s : Scale) (H : Hierarchy s) (i : ℕ) (u : s.Cell) :
    H.childrenIn i u ∅ ⊆ H.childrenIn i u Finset.univ := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
    (Finset.mem_filter.mp hv).2.1, Finset.subset_univ _⟩

example (s : Scale) (H : Hierarchy s) (a : H.Label) : a ≤ a := le_refl _

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r)
    (x : s.Word r) (P L : s.Family) : ¬ D.Edge P L x x := by
  intro h
  exact D.grid.loopless.irrefl _ h.2.2.2.1

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r)
    (x : s.Word r) (P : s.Family) (u : s.Cell) (_hu : u ∈ H.parts (P.card / s.height)) :
    D.vector P (H.parts (P.card / s.height)) x u = D.pad := by
  simp [WordData.vector]

example {s : Scale} {H : Hierarchy s} {r : ℕ} (σ : H.Sig r) (ξ : s.Cell → s.Grid r) :
    ¬ WordData.Meet H σ σ ξ ξ := by simp [WordData.Meet]

example : 0 ∉ admOrders net 0 1 := by
  rintro ⟨G, _, h, _⟩
  exact Nat.not_lt_zero _ h

end SixVertexEH
end FurtherChecks

section Boundary
open SimpleGraph
open scoped Classical
namespace SixVertexEH

example {V : Type} (G : SimpleGraph V) (X : Finset V) :
    HomBlocks G (fun _ : Fin 1 => X) := Or.inl fun {_ _} h => (h (Subsingleton.elim _ _)).elim

example {V : Type} (G : SimpleGraph V) (X : Finset V) :
    DrawHit G X 0 0 Fin.elim0 := by
  refine ⟨∅, rfl, by simp, Or.inl ?_⟩
  simp

example {V : Type} (G : SimpleGraph V) : ProfileExclusions G ∅ ∅ 1 1 := by
  have hc : cutLength 1 1000 = 1 := by simp [cutLength]
  unfold ProfileExclusions
  rw [hc]
  constructor <;> rintro ⟨B, hB, _⟩ <;>
    exact Finset.not_nonempty_empty ((hB.1 0).2.1.mono (hB.1 0).1)

example {V : Type} (G : SimpleGraph V) (δ q : ℝ) (h : CombPurity G δ q 1) :
    CombPurity G δ q 2 :=
  fun n K hk t ht => h n K hk t (by omega)

example (s : Scale) : s.count 0 = s.rows ∧ s.width = s.dim / s.rows ∧
    s.cap = 5 * s.power := by
  simp [Scale.count, Scale.width, Scale.cap, Scale.levels, Scale.power, Nat.mul_assoc]

example (s : Scale) (v : s.Grid 1) (i : Fin s.expn) : s.point v i = 1 := by
  have e : v i = 0 := Subsingleton.elim _ _
  simp [Scale.point, e]

example (s : Scale) (H : Hierarchy s) (L : s.Family) : ¬ H.Admissible ∅ L := by
  rintro ⟨⟨_, t, ht, _, he⟩, _⟩
  exact (Nat.ne_of_gt (Nat.mul_pos ht (by unfold Scale.height; positivity))) he.symm

example (s : Scale) (H : Hierarchy s) (h : H.Valid) (u : s.Cell) (hu : u ∈ H.parts 0) :
    H.Qualifies (H.decode u ∅) :=
  h.2 0 (by have hg := s.large; unfold Scale.levels; omega) u hu ∅ (Finset.empty_subset _)

example (s : Scale) (H : Hierarchy s) (hr : Recovery H) (P : s.Family) (hp : H.Qualifies P) :
    ∃ U : Finset (s.Cell × Fin (2 * s.rows ^ 2)), U ⊆ ∅ := by
  have e := hr 0 (by have hg := s.large; unfold Scale.levels; omega) P hp ∅ ∅
    (Finset.empty_subset _) (fun _ => ∅) (fun _ => ∅) (by simp) (by simp)
  obtain ⟨U,h,_⟩ := e
  exact ⟨U,by simpa using h⟩

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r) (h : D.Valid)
    {P L : s.Family} (hPL : H.Admissible P L) : Sum.inl L ∈ D.palette :=
  h.2.1 P L hPL

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r)
    (x : s.Word r) (i : ↥((H.parts 0).powerset) × s.Cell) (h : i.2.Nonempty) :
    D.signature ∅ x i = D.pad := by
  have hn : ¬ i.2 ⊆ ∅ := fun hu => Finset.not_nonempty_empty (h.mono hu)
  simp only [WordData.signature, hn, and_false, ite_false]

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r)
    (F : SimpleGraph (s.Word r)) (h : D.Realizes F) (x y : s.Word r)
    (bad : ∀ P L, ¬ H.Admissible P L) : ¬ F.Adj x y := by
  intro he
  obtain ⟨P,L,hl⟩ := (h x y).mp he
  exact bad P L hl.1

example {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r) (h : ShortLists D)
    (v : s.Cell) : 0 < s.gridSize r ^ (s.dim ^ 2 / 8) := by
  have e := h v 0 (Nat.zero_le _) (fun _ _ => ∅) (by simp) (by simp)
  exact lt_of_le_of_lt (Nat.zero_le _) e

end SixVertexEH
end Boundary
