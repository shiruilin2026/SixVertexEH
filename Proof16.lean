import Proof15

-- Source PriorTypes.lean
section
open SimpleGraph SixVertexEH
open scoped Classical
variable {U V W I : Type}

example [Fintype U] [Fintype V] [Fintype W] (A : SimpleGraph U) (B : SimpleGraph V)
    (p : U) (K : SimpleGraph W)
    (hyp : EH A ∧
      EH B ∧
      Substitution A B p K) : EH K :=
  thm_2_1 A B p K hyp

example [Fintype V] (G : SimpleGraph V)
    (hyp : 2 ≤ Fintype.card V ∧
      Avoids G (pathGraph 4)) :
    (¬ G.Connected ∨ ¬ Gᶜ.Connected) ∧
    Fintype.card V ≤ G.indepNum * G.cliqueNum ∧
    G.indepNum * G.cliqueNum ≤ homNum G ^ 2 :=
  lem_2_2 G hyp

example : EH bull :=
  bull_eh

example : EH (cycleGraph 5) :=
  pentagon_eh

example : EH (pathGraph 5) :=
  pathFive_eh

example [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 5) : EH G :=
  thm_2_3 G hn

example (G : SimpleGraph (Fin 6)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [graphN, graphJ, graphE, bird, graphF, sixPath, net, sixCycle, squareLeaves,
      pentagonLeaf, houseLeaf, domino, graphA], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) :=
  primeSixCases G hp

example [Fintype U] (H : SimpleGraph U) (x : ℝ) (hx : 0 < x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
      Avoids G H → RestrictionIn G Finset.univ x (μ * n) :=
  lem_3_1 H x hx

example [Fintype U] (H : SimpleGraph U) (B x₀ : ℝ)
    (hyp : 1 ≤ B ∧
      0 < x₀ ∧
      (∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ n : ℕ, x ^ (-B) ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), Avoids G H → Restricted G x Finset.univ →
        RestrictionIn G Finset.univ (x ^ 2) (x ^ B * n) ∨
        ∃ k : ℕ, x ^ (-(1:ℝ) / 2) ≤ (k : ℝ) ∧
          HomogeneousBlockade G Finset.univ k ((n : ℝ) / (k : ℝ) ^ (2 * B)))) : EH H :=
  lem_3_2 H B x₀ hyp

example [Fintype U] (H : SimpleGraph U) (b D : ℝ)
    (hyp : 4 ≤ b ∧
      4 ≤ D ∧
      (∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
      ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      ∀ S : SimpleGraph (Fin n), (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
        RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
        (∃ k : ℕ, 1 / y ≤ (k : ℝ) ∧ HomogeneousBlockade G Finset.univ k (y ^ D * n)) ∨
        LargePair S Finset.univ (y ^ D * n) ((1 - b * y) * n))) : EH H :=
  lem_3_3 H b D hyp

example (v : ℝ)
    (hyp : 0 < v ∧
      v ≤ 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)),
      Z.Nonempty → ¬ RestrictionIn G Z ((m : ℝ) ^ (-v / 2)) (sz Z / (m : ℝ) ^ 2) →
      2 * hitCount G Z m ⌊(m : ℝ) ^ v⌋₊ < Z.card ^ m :=
  lem_3_4 v hyp

example [Fintype U] (F : SimpleGraph U)
    (hyp : EH F ∧
      2 ≤ Fintype.card U) :
    ∃ b : ℝ, Viral F b :=
  lem_3_5 F hyp

example [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (b : ℝ)
    (y : ℝ) (n : ℕ) (G : SimpleGraph (Fin n))
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      Viral F b ∧
      0 < y ∧
      y ≤ 1 / (4 * (Fintype.card U : ℝ)) ∧
      1 / y ≤ (n : ℝ) ∧
      Avoids G H ∧
      Sparse G y Finset.univ) :
    RestrictionIn G Finset.univ (y ^ 4) (y ^ (4 * b) * n) ∨
    LargePair G Finset.univ (y ^ (4 * b) * n) ((1 - 2 * Fintype.card U * y) * n) :=
  lem_3_6 F H p b y n G hyp

example [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
    (H : SimpleGraph V) (p : U) (D x₀ : ℝ) (K : SimpleGraph W)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      EH K ∧
      TraceCondition H D ∧
      MixingCondition H K x₀) : EH H :=
  thm_4_1 F H p D x₀ K hyp

example [Fintype V] (H : SimpleGraph V) (D : ℝ) (ha : TraceCondition H D) :
    let u := 1 / (8 * D)
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ T : ℕ, 2 ≤ T → ∀ (w : ℕ) (B : Fin T → Finset (Fin n)) (e : Fin T → Fin n) (r : Fin n),
    RootedComb Gᶜ Finset.univ B e r w → (∀ i, (B i).card = w) →
    RestrictionIn G Finset.univ ((m : ℝ) ^ (-u / 2)) ((w : ℝ) / (2 * (m : ℝ) ^ 2)) ∨
    ∃ (s : ℕ) (C : Fin T → Finset (Fin n)), (w : ℝ) / (8 * (m : ℝ) ^ 2) ≤ (s : ℝ) ∧
      (∀ i, C i ⊆ B i ∧ (C i).card = s) ∧
      Pairwise (fun i j => density G (C i) (C j) ≤ 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ∨
        1 - 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ≤ density G (C i) (C j)) :=
  lem_4_2 H D ha

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (q ξ : ℝ)
    (hyp : Disjoint R P ∧
      R.Nonempty ∧
      P.Nonempty ∧
      0 < q ∧
      q ≤ 1 / 2 ^ 40 ∧
      density G R P ≤ q ∧
      0 < ξ ∧
      ξ ≤ 1 / 4) :
    (∃ X Y : Finset V, X ⊆ R ∧ Y ⊆ P ∧
      sz (R \ X) ≤ 2 * q ^ ((1 : ℝ) / 8) * sz R ∧
      sz (P \ Y) ≤ 2 * q ^ ((1 : ℝ) / 8) * sz P ∧
      (cross G X Y : ℝ) ≤ ξ * sz R * sz P / 4 ∧ density G X Y ≤ ξ) ∨
    ∃ S ⊆ R, (1/2 : ℝ) * q ^ (-(1:ℝ) / 4) ≤ sz S ∧
      sz S ≤ (4 / ξ) ^ ((1:ℝ) / 4) ∧
      ∀ v ∈ S, sz P / sz S ^ 13 ≤
        sz (P.filter (fun p => G.Adj v p ∧ ∀ u ∈ S, u ≠ v → ¬ G.Adj u p)) :=
  lem_4_3 G R P q ξ hyp

example [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      TraceCondition H D) :
    ∃ (B : ℝ) (T₀ : ℕ), 1 ≤ B ∧ 4 ≤ T₀ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ x : ℝ, 0 < x → x ≤ 1/4 → ∀ T : ℕ, T₀ ≤ T → (T : ℝ) ≤ 1 / x ^ 2 →
    ∀ w : ℝ, 0 < w → ∀ (C : Fin T → Finset (Fin n)) e r, RootedComb Gᶜ Finset.univ C e r w →
    ∃ t : ℕ, T ≤ t ∧ (t : ℝ) ≤ 1 / x ^ 2 ∧
      (LayoutIn Gᶜ Finset.univ t (w / (t : ℝ) ^ B) x ∨
       RestrictionIn G Finset.univ (1 / (t : ℝ) ^ 5) (w / (t : ℝ) ^ B)) :=
  lem_4_4 F H p D hyp

example (x y : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 0 < x ∧
      x ≤ y ∧
      y ≤ 1 / 2 ^ 10 ∧
      1 / y ^ 4 ≤ (n : ℝ) ∧
      Sparse J (y ^ 3) Finset.univ) :
    Sparse J (2 * y ^ 4) Finset.univ ∨
    (∃ X Y : Finset (Fin n), Disjoint X Y ∧ y ^ 4 * n ≤ sz X ∧
      (1 - 4 * y) * n ≤ sz Y ∧ ∀ v ∈ Y, (degIn J v X : ℝ) ≤ x * sz X) ∨
    ∃ T : ℕ, 1 / y ≤ (T : ℝ) ∧ (T : ℝ) ≤ 1 / x ^ 2 ∧
      ∃ (C : Fin T → Finset (Fin n)) (e : Fin T → Fin n) (r : Fin n),
        RootedComb J Finset.univ C e r (y ^ 4 * n / (T : ℝ) ^ 2) :=
  lem_4_5 x y n J hyp

example [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      TraceCondition H D) :
    ∃ d x₀ : ℝ, 8 ≤ d ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∀ n : ℕ, x ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      RestrictionIn G Finset.univ x (x ^ d * n) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
        LayoutIn Gᶜ Finset.univ k ((n : ℝ) / (k : ℝ) ^ d) x :=
  lem_4_6 F H p D hyp

example (d ε : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 1 ≤ d ∧
      0 < ε ∧
      ε < 1 / 2 ∧
      ε ^ (-10 * d ^ 2) ≤ (n : ℝ) ∧
      (∀ X : Finset (Fin n), ε ^ d * n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧
        ∃ l : ℕ, k ≤ l ∧ LayoutIn J X l (sz X / (k : ℝ) ^ d) (ε ^ (5 * d)))) :
    ∃ k : ℕ, 1 / ε ≤ (k : ℝ) ∧
      LayoutIn J Finset.univ k (ε ^ (10 * d ^ 2) * n) (ε ^ d) :=
  lem_4_7 d ε n J hyp

example [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (Δ M : ℝ)
    (hyp : Disjoint X Y ∧
      (∀ y ∈ Y, ∃ x ∈ X, G.Adj y x) ∧
      0 ≤ Δ ∧
      (∀ x ∈ X, (degIn G x Y : ℝ) ≤ Δ) ∧
      Δ < M) :
    sz Y ≤ 160 * Real.sqrt (M * Δ) ∨
    ∃ S ⊆ X, 2 ≤ S.card ∧ ∀ x ∈ S, M / sz S ^ 2 ≤
      sz (Y.filter (fun y => G.Adj x y ∧ ∀ z ∈ S, z ≠ x → ¬ G.Adj z y)) :=
  lem_5_1 G X Y Δ M hyp

example [Fintype V] (H : SimpleGraph V)
    (hyp : Fintype.card V = 6 ∧
      PrimeOn H Finset.univ ∧
      (∃ v, degIn H v Finset.univ = 1) ∧
      (∃ v, degIn H v Finset.univ = 4)) : EH H :=
  cor_5_2 H hyp

example : EH squareLeaves :=
  thm_6_1

example [Fintype V] (G : SimpleGraph V) (f : pentagonLayers 2 ↪g G) (x : V)
    (hyp : Avoids G squareLeaves ∧
      x ∉ Set.range f) :
    ¬ ∃! i, G.Adj x (f i) :=
  lem_6_2 G f x hyp

example :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (R P : Finset (Fin n)) e r,
      TraceSetting G squareLeaves R P e r → ∀ p ∈ P, ∀ A ⊆ R, ∀ B ⊆ R, Disjoint A B →
      Full G p A → EmptyTo G p B →
      let h : ℝ := homOn G R
      ∃ l : ℕ, (l : ℝ) ≤ 2 * h * (4 * h + 1) * h ^ (1 / σ) ∧ RectanglePartition G A B l :=
  lem_6_3

example : EH pentagonLeaf :=
  thm_7_1

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X : Finset V)
    (hyp : TraceSetting G pentagonLeaf R P e r ∧
      X ⊆ R ∧
      1 ≤ X.card ∧
      Set.InjOn (fun x => trace G x P) (X : Set V)) :
    ∃ Y ⊆ X, sz X / primeLoss G R P ≤ sz Y ∧ (3 < Y.card → PrimeOn G Y) :=
  lem_7_2 G R P e r X hyp

example [Fintype I] (Q : SimpleGraph I) (Z : Finset V) (F : I → Finset V)
    (hyp : PrimeOn Q Finset.univ ∧
      4 ≤ Fintype.card I ∧
      (∀ i, F i ⊆ Z) ∧
      Pairwise (fun i j => ¬ F i ⊆ F j) ∧
      (∀ x ∈ Z, ∀ y ∈ Z,
      let A := supportOf F x \ supportOf F y
      let B := supportOf F y \ supportOf F x
      CompleteTo Q A B ∨ Anticomplete Q A B)) :
    Petals F Z ∨ Petals (fun i => Z \ F i) Z :=
  lem_7_3 Q Z F hyp

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ) (m : ℕ)
    (a b : Fin m ↪ V)
    (hyp : TraceSetting G pentagonLeaf R P e r ∧
      Works (cycleGraph 5) η ∧
      η ≤ 1 ∧
      1 ≤ m ∧
      (∀ i, a i ∈ R) ∧
      (∀ i, b i ∈ R) ∧
      (∀ i j, a i ≠ b j) ∧
      (∃ p ∈ P, ∀ i, G.Adj p (a i) ∧ ¬ G.Adj p (b i)) ∧
      (∃ p ∈ P, ∀ i, ¬ G.Adj p (a i) ∧ G.Adj p (b i)) ∧
      Function.Injective (fun i => trace G (a i) P) ∧
      (∀ i j, G.Adj (a i) (b i) ↔ G.Adj (a j) (b j))) :
    ∃ S : Finset (Fin m), Real.sqrt m /
      (3 * primeLoss G R P * (homOn G R : ℝ) ^ (2 * (1 / η))) ≤ sz S ∧
      ∃ d : Prop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (G.Adj (a i) (b j) ↔ d) :=
  lem_7_4 G R P e r η m a b hyp

example : EH houseLeaf :=
  thm_8_1

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ)
    (A B Y : Finset V) (F : Finset (Finset V))
    (hyp : TraceSetting G houseLeaf R P e r ∧
      Works house η ∧
      A ⊆ R ∧
      B ⊆ R ∧
      Y ⊆ P ∧
      Disjoint A B ∧
      Anticomplete G A B ∧
      F ⊆ traces G A Y ∧
      F ⊆ traces G B Y) :
    sz F ≤ (sz P + homOn G R + 2) ^ (10 + 1 / η) :=
  lem_8_2 G R P e r η A B Y F hyp

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (A B Y : Finset V)
    (F : Finset (Finset V))
    (hyp : TraceSetting G houseLeaf R P e r ∧
      A ⊆ R ∧
      B ⊆ R ∧
      Y ⊆ P ∧
      Disjoint A B ∧
      CompleteTo G A B ∧
      F ⊆ traces G A Y ∧
      F ⊆ traces G B Y) :
    F.card ≤ homOn G R ^ 2 :=
  lem_8_3 G R P e r A B Y F hyp

example : EH graphE ∧ EH bird ∧ EH sixPath :=
  thm_9_1

example : EH graphF :=
  thm_10_1

example :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Avoids G graphF → ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    (∃ k : ℕ, (T : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (16 * T))) ∨
    ∃ S : Finset (Fin T), (T : ℝ) ^ ((1 : ℝ) / 4) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, Gᶜ.Adj (e i) (e j) → Anticomplete Gᶜ (B i) (B j) :=
  lem_10_2

example [Fintype V] [Fintype I] (G : SimpleGraph V) (T : ℕ) (w : ℝ)
    (B : Fin T → Finset V) (e : Fin T → V) (r : V) (ι : I ↪ Fin T) (C X : I → Finset V)
    (f : I → I → V → Bool)
    (hyp : Avoids G graphF ∧
      0 < w ∧
      RootedComb Gᶜ Finset.univ B e r w ∧
      (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (Fintype.card I : ℝ) ∧
      (∀ i j, Gᶜ.Adj (e (ι i)) (e (ι j)) → Anticomplete Gᶜ (B (ι i)) (B (ι j))) ∧
      (∀ i, X i ⊆ C i ∧ C i ⊆ B (ι i) ∧ w / (4 * (T : ℝ) ^ 2) ≤ sz (X i) ∧
      (subgraphOn Gᶜ (C i)).Connected ∧ (subgraphOn G (X i)).Connected) ∧
      (∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, Gᶜ.Adj x y ↔ f i j x ≠ f j i y)) :
    let K := mutualGraph X f
    Avoids K (pathGraph 4) ∧ ∀ i j k, K.Adj i j → K.Adj i k →
      ∀ x ∈ X i, ∀ y ∈ X i, f i j x = f i j y ↔ f i k x = f i k y :=
  lem_10_3 G T w B e r ι C X f hyp

example : ∃ T₀, CombPurity graphF (1 / 16) 4 T₀ :=
  lem_10_4

example [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
    (H : SimpleGraph V) (p : U) (x₀ : ℝ) (K : SimpleGraph W) (δ q : ℝ) (T₀ : ℕ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      EH K ∧
      MixingCondition H K x₀ ∧
      0 < δ ∧
      δ ≤ 1 ∧
      1 ≤ q ∧
      CombPurity H δ q T₀) : EH H :=
  lem_10_5 F H p x₀ K δ q T₀ hyp

example : EH net :=
  thm_11_1

example [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X Y : Finset V)
    (hyp : TraceSetting G net R P e r ∧
      X ⊆ R ∧
      Y ⊆ P ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, G.Adj a x → G.Adj b y →
      ¬ G.Adj a y → ¬ G.Adj b x → (G.Adj a b ↔ G.Adj x y))) :
    (traces G X Y).card ≤ (P.card + 1) * primeLoss G R P * max 3 P.card :=
  lem_11_2 G R P e r X Y hyp
end

-- Source DBorder.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)


/-- The complement path from a neighbor to a nonneighbor must cross
the cut defined by adjacency to the test vertex. -/
theorem border (hc : (subgraphOn Gᶜ X).Connected)
    (hy : y ∈ X) (hz : z ∈ X) (hy' : G.Adj x y) (hz' : ¬G.Adj x z) :
    ∃ a ∈ X, ∃ b ∈ X, G.Adj x a ∧ ¬G.Adj x b ∧ ¬G.Adj a b := by
  by_contra hn
  have step (a) (ha : a ∈ X) (b) (hb : b ∈ X) (he : Gᶜ.Adj a b) : G.Adj x a = G.Adj x b := by
    rw [compl_adj] at he
    apply propext
    exact ⟨fun hu => Classical.byContradiction fun hv => hn ⟨a,ha,b,hb,hu,hv,he.2⟩,
      fun hu => Classical.byContradiction fun hv =>
        hn ⟨b,hb,a,ha,hu,hv,fun h => he.2 h.symm⟩⟩
  exact hz' ((FHouse.across (fun a => G.Adj x a) hc step hy hz).mp hy')

theorem escape (h : F.mass X < F.mass Y) : ∃ a ∈ Y, a ∉ X := by
  by_contra! hh
  exact h.not_ge (F.mono (show Y ⊆ X from hh))

def protectedPart (G : SimpleGraph V) (X : Finset V) (q : ℝ) :=
  ∀ D ⊆ X, F.mass D ≤ q → (subgraphOn Gᶜ (X \ D)).Connected

theorem survive (hx : F.protectedPart G X q) (hd : Y ⊆ X) (hy : F.mass Y < m) (hm : m ≤ q)
    (hh : m ≤ F.mass (trace G x X)) (hl : m ≤ F.mass (X \ trace G x X)) :
    ∃ a ∈ X \ Y, ∃ b ∈ X \ Y, G.Adj x a ∧ ¬G.Adj x b ∧ ¬G.Adj a b := by
  obtain ⟨a,ha,ha'⟩ := F.escape (hy.trans_le hh)
  obtain ⟨b,hb,hb'⟩ := F.escape (hy.trans_le hl)
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
  exact border (hx _ hd (hy.le.trans hm)) (Finset.mem_sdiff.mpr ⟨ha,ha'⟩)
    (Finset.mem_sdiff.mpr ⟨hb,hb'⟩) he (fun hh => hn (Finset.mem_filter.mpr ⟨hb,hh⟩))

end SixVertexEH.Dom.Band
end
end

-- Source DLocal.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable {e : I → V} {n : ℝ}

/-- Conditions (a) and (b) in the local observation, in the original
mass on a block. The mixed test is x and the nearly complete one is y. -/
def meeting (G : SimpleGraph V) (X : Finset V) (x y : V) (p m : ℝ) :=
  F.mass (X \ trace G y X) ≤ p ∧
    m ≤ F.mass (trace G x X) ∧ m ≤ F.mass (X \ trace G x X)

theorem jointPoint (h : F.meeting G X x y p m) (hp : p < m) :
    ∃ z ∈ X, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨z,hz,hh⟩ := F.escape ((h.1.trans_lt hp).trans_le h.2.1)
  obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
  have hj : z ∈ trace G y X := Classical.byContradiction fun h => hh (Finset.mem_sdiff.mpr ⟨hz,h⟩)
  exact ⟨z,hz,he,(Finset.mem_filter.mp hj).2⟩

theorem localConflict (hg : Avoids G domino) (hh : Handles G F.block e)
    (hi : X ⊆ F.block i) (hj : z ∈ F.block j) (hij : i ≠ j)
    (hx : x ∈ F.block (F.tag x)) (hy : y ∈ F.block (F.tag y))
    (hx' : i ≠ F.tag x) (hy' : i ≠ F.tag y) (hn : ¬G.Adj x y)
    (hz : G.Adj x z) (hz' : G.Adj y z)
    (hd : LowDegreePair G (F.block i) (F.block j) n)
    (hX : F.protectedPart G X q) (hu : F.meeting G X x y p m)
    (hm : m ≤ q) (he : p+n < m) : False := by
  let D := (X \ trace G y X) ∪ trace G z X
  have hs : D ⊆ X := Finset.union_subset Finset.sdiff_subset (Count.traceSub ..)
  have hw : F.mass (trace G z X) ≤ n := by
    rw [F.part ((Count.traceSub ..).trans hi),div_le_iff₀ (Count.pos (F.ne _))]
    exact (Count.degMono G z hi).trans (hd.2 _ hj)
  have hD : F.mass D < m := ((F.unionLe _ _).trans (add_le_add hu.1 hw)).trans_lt he
  obtain ⟨a,ha,b,hb,hxa,hxb,hab⟩ := F.survive hX hs hD hm hu.2.1 hu.2.2
  have onSet (v) (hv : v ∈ X \ D) : v ∈ F.block i ∧ G.Adj y v ∧ ¬ G.Adj z v := by
    obtain ⟨hv,he⟩ := Finset.mem_sdiff.mp hv
    have ht : v ∈ trace G y X := Classical.byContradiction fun hh =>
      he (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hh⟩))
    exact ⟨hi hv,(Finset.mem_filter.mp ht).2,
      fun h => he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩))⟩
  obtain ⟨ha,hya,hza⟩ := onSet a ha
  obtain ⟨hb,hyb,hzb⟩ := onSet b hb
  exact forbidden hg hxa.symm (fun h => hza h.symm) hya.symm hab (onBlock hh ha).symm
    hz hn hxb (fun h => off hh hx' hx h.symm) hz'.symm hzb (fun h => off hh hij hj h.symm)
    hyb (fun h => off hh hy' hy h.symm) (onBlock hh hb).symm

end SixVertexEH.Dom.Band
end
end

-- Source DObservation.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {e : I → V} {θ : ℝ}

omit [Fintype I] in
theorem protect (hi : X ⊆ F.block i) (he : 0 < θ) (he' : θ ≤ 1/32)
    (hw : θ^200 ≤ F.mass X)
    (hn : ¬ SparsePart Gᶜ (F.block i) (θ^201) (θ^70)) :
    ∃ T ⊆ X, θ^301 ≤ F.mass T ∧ F.protectedPart G T (θ^700) := by
  have h₀ := Count.pos (F.ne i)
  have h₁ := (F.relative hi).mp hw
  have hx := F.nonempty (lt_of_lt_of_le (by positivity) hw)
  rcases connect Gᶜ hx he he' with ⟨Y,hy,hl,hg⟩|⟨Y,hy,hl,hg⟩
  · exfalso
    apply hn
    refine ⟨Y,hy.trans hi,?_,hg⟩
    calc
      _ = θ * (θ^200 * sz (F.block i)) := by ring
      _ ≤ 1/8 * sz X := mul_le_mul (by linarith) h₁ (by positivity) (by norm_num)
      _ ≤ _ := hl
  refine ⟨Y,hy,?_,?_⟩
  · rw [F.relative (hy.trans hi)]
    exact (show θ^301 * sz (F.block i) = θ^101*(θ^200*sz (F.block i)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hl)
  intro D hd hs
  apply hg D hd
  rw [F.part (hd.trans (hy.trans hi)),div_le_iff₀ h₀] at hs
  exact hs.trans ((show θ^700 * sz (F.block i) = θ^500*(θ^200*sz (F.block i)) by ring).le.trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity)))

/-- The local observation uses exponents (1000,900) in the first
application and (900,800) in the second. -/
theorem observeAt (u v : ℕ) (hu : u ≤ 2000) (hv : 700 ≤ v) (huv : v < u)
    {H : SimpleGraph I} {T : I → Finset V} {r : ℝ}
    (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ i j, H.Adj i j → LowDegreePair G (F.block i) (F.block j) (θ^2000))
    (hx : x ∈ F.pool) (hy : y ∈ F.pool) (hn : ¬ G.Adj x y)
    (hs : ∀ i ∈ S, i ≠ F.tag x ∧ i ≠ F.tag y ∧ T i ⊆ F.block i ∧
      F.protectedPart G (T i) (θ^700) ∧ F.meeting G (T i) x y (θ^u) (θ^v)) :
    sz S < r := by
  have h₁ : θ ≤ 1 := by linarith
  have h₂ : θ^u + θ^2000 < θ^v := by
    have h₃ := pow_le_pow_of_le_one he.le h₁ (show v+1 ≤ u by omega)
    have h₄ := pow_le_pow_of_le_one he.le h₁ hu
    rw [pow_succ] at h₃
    linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ θ^v by positivity),
      show 0 < θ^v by positivity]
  have h₆ : θ^u < θ^v := by linarith [show 0 < θ^2000 by positivity]
  refine lt_of_le_of_lt (Nat.cast_le.mpr (IsIndepSet.card_le_indepNum ?_)) hα
  intro i hi j hj _ hij
  obtain ⟨hx',hy',hT,hp,hu⟩ := hs i hi
  obtain ⟨z,hz,hxz,hyz⟩ := F.jointPoint (hs j hj).2.2.2.2 h₆
  exact F.localConflict hg hh hT ((hs j hj).2.2.1 hz) hij.ne (F.home hx) (F.home hy)
    hx' hy' hn hxz hyz (hd i j hij) hp hu
    (pow_le_pow_of_le_one he.le h₁ hv) h₂

theorem observation {H : SimpleGraph I} {T : I → Finset V} {r : ℝ}
    (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ i j, H.Adj i j → LowDegreePair G (F.block i) (F.block j) (θ^2000))
    (hx : x ∈ F.pool) (hy : y ∈ F.pool) (hn : ¬ G.Adj x y)
    (hs : ∀ i ∈ S, i ≠ F.tag x ∧ i ≠ F.tag y ∧ T i ⊆ F.block i ∧
      F.protectedPart G (T i) (θ^700) ∧ F.meeting G (T i) x y (θ^1000) (θ^900)) :
    sz S < r :=
  F.observeAt 1000 900 (by decide) (by decide) (by decide) hg hh he he' hα hd hx hy hn hs

theorem secondObservation {H : SimpleGraph I} {T : I → Finset V} {r : ℝ}
    (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ i j, H.Adj i j → LowDegreePair G (F.block i) (F.block j) (θ^2000))
    (hx : x ∈ F.pool) (hy : y ∈ F.pool) (hn : ¬ G.Adj x y)
    (hs : ∀ i ∈ S, i ≠ F.tag x ∧ i ≠ F.tag y ∧ T i ⊆ F.block i ∧
      F.protectedPart G (T i) (θ^700) ∧ F.meeting G (T i) x y (θ^900) (θ^800)) :
    sz S < r :=
  F.observeAt 900 800 (by decide) (by decide) (by decide) hg hh he he' hα hd hx hy hn hs

end SixVertexEH.Dom.Band
end
end

-- Source OOrder.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

/-- Ordered sets from the adjacency tests of Lemma 12.8. Only the first
k entries are used. Tests are actual vertices in the union of blocks. -/
def Ordered (G : SimpleGraph V) (X : Finset V) (k : ℕ) (h q : ℝ) :=
  ∃ P ⊆ F.pool, P.card < k ∧ ∃ L : ℕ → Finset V,
    (∀ i < k, L i ⊆ X ∧ h ≤ sz (F.heavy (L i) q)) ∧
    ∀ i j, i < j → j < k → ∃ y ∈ P, Full G y (L i) ∧ EmptyTo G y (L j)

theorem orderedOne (G : SimpleGraph V) (hh : h ≤ sz (F.heavy X q)) :
    F.Ordered G X 1 h q := by
  refine ⟨∅,Finset.empty_subset _,by simp,fun _ => X,
    fun _ _ => ⟨Finset.Subset.refl _,hh⟩,?_⟩
  intro i j hi hj
  omega

theorem orderedAdd (hx : F.Ordered G X k h q) (hy : F.Ordered G Y l h q)
    (hs : X ⊆ R) (ht : Y ⊆ R) (hz : z ∈ F.pool) (hf : Full G z X) (he : EmptyTo G z Y) :
    F.Ordered G R (k+l) h q := by
  obtain ⟨P,hp,hk,A,ha,hu⟩ := hx
  obtain ⟨Q,hq,hl,B,hb,hv⟩ := hy
  let L (i : ℕ) := if i < k then A i else B (i-k)
  refine ⟨insert z (P ∪ Q),Finset.insert_subset hz (Finset.union_subset hp hq),?_,L,?_,?_⟩
  · have := Finset.card_insert_le z (P ∪ Q)
    have := Finset.card_union_le P Q
    omega
  · intro i hi
    unfold L
    split
    next hh => exact ⟨(ha i hh).1.trans hs,(ha i hh).2⟩
    next hh =>
      have hj : i-k < l := by omega
      exact ⟨(hb _ hj).1.trans ht,(hb _ hj).2⟩
  intro i j hi hj
  by_cases hk' : j < k
  · obtain ⟨y,hi',h₁,h₂⟩ := hu i j hi hk'
    exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_union_left _ hi'),
      by simpa [L,hi.trans hk'] using h₁,by simpa [L,hk'] using h₂⟩
  by_cases hi' : i < k
  · refine ⟨z,Finset.mem_insert_self ..,?_,?_⟩
    · simp only [L,hi',ite_true]
      exact fun a he => hf _ ((ha i hi').1 he)
    · simp only [L,hk',ite_false]
      exact fun b hf => he _ ((hb (j-k) (by omega)).1 hf)
  obtain ⟨y,hq',h₁,h₂⟩ := hv (i-k) (j-k) (by omega) (by omega)
  exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_union_right _ hq'),
    by simpa [L,hi'] using h₁,by simpa [L,hk'] using h₂⟩

end SixVertexEH.Dom.Band
end
end

-- Source OSplit.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

omit [Fintype I] in
theorem share {a b : ℝ} (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hw : ((k:ℝ)-1)*M < a+b) :
    ∃ l : ℕ, 0 < l ∧ l < k ∧ ((l:ℝ)-1)*M < a ∧ (((k-l:ℕ):ℝ)-1)*M < b := by
  let c := ⌈a/M⌉₊
  have hc : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have hu : a ≤ (c:ℝ)*M := (div_le_iff₀ hM).mp (Nat.le_ceil _)
  have hv : ((c:ℝ)-1)*M < a := by
    rw [← lt_div_iff₀ hM]
    have h : (c:ℝ) < a/M + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  by_cases h : c < k
  · refine ⟨c,hc,h,hv,?_⟩
    rw [Nat.cast_sub h.le]
    linarith
  refine ⟨k-1,by omega,by omega,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr (show k-1 ≤ c by omega)) _) hM.le) hv
  · simpa [show k-(k-1) = 1 by omega] using hb

/-- Recursively split each eligible part. Allocate the target number of
leaves by the two masses, so that every split is on a part above M. -/
theorem splitOrder (G : SimpleGraph V) (hM : 0 < M) (hs : 0 < s)
    (hq : 0 ≤ q) (hw : h + Fintype.card I * q ≤ s)
    (split : ∀ U ⊆ F.pool, M < F.mass U → ∃ y ∈ U, s ≤ F.mass (trace G y U) ∧
      s ≤ F.mass (U \ trace G y U)) (hk : 1 ≤ k)
    (hX : X ⊆ F.pool) (h₁ : s ≤ F.mass X) (h₂ : ((k:ℝ)-1)*M < F.mass X) :
    F.Ordered G X k h q := by
  induction k using Nat.strong_induction_on generalizing X with
  | h k ih =>
    by_cases he : k = 1
    · subst k
      exact F.orderedOne G (le_of_add_le_add_right
        ((hw.trans h₁).trans (F.heavyEstimate hX hq)))
    have hk' : 2 ≤ k := by omega
    have hu : M < F.mass X := by
      have hk'' : (2:ℝ) ≤ k := by exact_mod_cast hk'
      nlinarith
    obtain ⟨y,hy,ha,hb⟩ := split X hX hu
    have ht := Count.traceSub G y X
    have hx : F.mass X = F.mass (trace G y X) + F.mass (X \ trace G y X) := by
      rw [F.diff ht];ring
    rw [hx] at h₂
    obtain ⟨l,hl,hk,hl',hl''⟩ := share hk' (hs.trans_le ha) (hs.trans_le hb) hM h₂
    have hA := ih l hk hl (ht.trans hX) ha hl'
    have hB := ih (k-l) (by omega) (by omega) (Finset.sdiff_subset.trans hX) hb hl''
    rw [← Nat.add_sub_of_le hk.le]
    refine F.orderedAdd hA hB ht Finset.sdiff_subset (hX hy)
      (fun _ hh => (Finset.mem_filter.mp hh).2) ?_
    intro v hv he
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
    exact hn (Finset.mem_filter.mpr ⟨hv,he⟩)

end SixVertexEH.Dom.Band
end
end

-- Source OClique.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


/-- A clique with no repeated block labels. -/
def rainbow (G : SimpleGraph V) (k : ℕ) := ∃ T ⊆ F.pool, T.card = k ∧
  G.IsClique (T : Set V) ∧ Set.InjOn F.tag (T : Set V)

theorem greedyClique (hu : X ⊆ F.pool)
    (hd : ∀ x ∈ X, F.mass (X \ trace G x X) ≤ s) (hs : 0 ≤ s)
    (hw : k*(1+s) < F.mass X) :
    ∃ T ⊆ X, T.card = k ∧ G.IsClique (T : Set V) ∧ Set.InjOn F.tag (T : Set V) := by
  induction k generalizing X with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := F.nonempty (lt_of_le_of_lt (by positivity) hw)
    let Y := trace G x X \ F.block (F.tag x)
    have hy : Y ⊆ X := Finset.sdiff_subset.trans (Count.traceSub ..)
    have notTag (v) (hv : v ∈ Y) : F.tag x ≠ F.tag v := by
      intro he
      exact (Finset.mem_sdiff.mp hv).2 (he.symm ▸ F.home (hu (hy hv)))
    have h₁ (v) (hv : v ∈ Y) : F.mass (Y \ trace G v Y) ≤ s := by
      refine le_trans (F.mono ?_) (hd v (hy hv))
      intro z hz
      obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hy hz,fun h => hn (Finset.mem_filter.mpr
        ⟨hz,(Finset.mem_filter.mp h).2⟩)⟩
    have h₂ : k*(1+s) < F.mass Y := by
      have ht := hd x hx
      rw [F.diff (Count.traceSub ..)] at ht
      have hh := F.deleteCost (trace G x X) (F.block (F.tag x))
      rw [F.unit] at hh
      push_cast at hw
      unfold Y
      linarith
    obtain ⟨T,ht,hk,hc,hi⟩ := ih (hy.trans hu) h₁ h₂
    have he (v) (hv : v ∈ T) : G.Adj x v :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ht hv)).1).2
    have hn : x ∉ T := fun h => (he x h).ne rfl
    refine ⟨insert x T,Finset.insert_subset hx (ht.trans hy),by rw [Finset.card_insert_of_notMem hn,hk],?_,?_⟩
    · intro a hia b hib hab
      rcases Finset.mem_insert.mp hia with rfl|ha <;> rcases Finset.mem_insert.mp hib with rfl|hb
      · exact (hab rfl).elim
      · exact he _ hb
      · exact (he _ ha).symm
      · exact hc ha hb hab
    intro a hia b hib hab
    rcases Finset.mem_insert.mp hia with rfl|ha <;> rcases Finset.mem_insert.mp hib with rfl|hb
    · rfl
    · exact (notTag _ (ht hb) hab).elim
    · exact (notTag _ (ht ha) hab.symm).elim
    · exact hi ha hb hab

theorem rainbowIndex (hr : F.rainbow G k) :
    ∃ (S : Finset I) (g : I → V), k ≤ S.card ∧
      (∀ i ∈ S, g i ∈ F.block i) ∧ G.IsClique (g '' (S : Set I)) := by
  obtain ⟨T,ht,hk,hc,hi⟩ := hr
  have pick (i : I) : ∃ x ∈ F.block i, i ∈ T.image F.tag → x ∈ T := by
    by_cases h : i ∈ T.image F.tag
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact ⟨x,F.home (ht hx),fun _ => hx⟩
    obtain ⟨x,hx⟩ := F.ne i
    exact ⟨x,hx,fun hh => (h hh).elim⟩
  choose g hg hs using pick
  refine ⟨T.image F.tag,g,by rw [Finset.card_image_of_injOn hi,hk],fun i _ => hg i,?_⟩
  rintro _ ⟨i,h₁,rfl⟩ _ ⟨j,h₂,rfl⟩ hn
  exact hc (hs _ h₁) (hs _ h₂) hn

end SixVertexEH.Dom.Band
end
end

-- Source OFallback.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

theorem saveSmall (hd : 0 < δ) (he : S.card = k) (hq : q ≤ δ) (hε : 0 ≤ ε) (hs : s ≤ ε*δ)
    (hh : ∀ i ∈ S, 2*δ ≤ F.mass (F.block i ∩ R))
    (ht : Average.total (F.loss G R s) S ≤ δ) : F.Thin G R k q ε := by
  let P := F.reports G R s
  let Y := fun i => (F.block i ∩ R).filter fun x => ∀ j ∈ S, j ∉ P x
  have hsub (i : I) : Y i ⊆ F.block i ∩ R := Finset.filter_subset ..
  have hw (i) (hi : i ∈ S) : δ ≤ F.mass (Y i) := by
    have nn (u j) : 0 ≤ F.loss G R s u j :=
      F.nn ((F.block u ∩ R).filter fun x => j ∈ F.reports G R s x)
    have h : ∑ j ∈ S, F.loss G R s i j ≤ δ :=
      (Finset.single_le_sum (f:=fun u => ∑ j ∈ S, F.loss G R s u j)
        (fun u _ => Finset.sum_nonneg fun j _ => nn u j) hi).trans ht
    refine le_trans ?_ (F.avoidTax (F.block i ∩ R) P S)
    change δ ≤ F.mass (F.block i ∩ R) - ∑ j ∈ S, F.loss G R s i j
    linarith [hh i hi]
  have pos (i) (hi : i ∈ S) := lt_of_lt_of_le (hd) (hw i hi)
  refine ⟨S,he,Y,fun i hi => ⟨hsub i,hq.trans (hw i hi)⟩,?_⟩
  intro i hi j hj hij
  apply F.byMass ((hsub i).trans Finset.inter_subset_left) ((hsub j).trans Finset.inter_subset_left)
    (pos i hi) (pos j hj) hij
  intro x hx
  have hn : j ∉ F.heavy (R ∩ F.N G x) s := (Finset.mem_filter.mp hx).2 j hj
  have ht := le_of_not_ge (mt F.memHeavy.mpr hn)
  have hu : Y j ∩ F.N G x ⊆ F.block j ∩ (R ∩ F.N G x) := by
    rw [← Finset.inter_assoc]
    exact Finset.inter_subset_inter (hsub j) (Finset.Subset.refl _)
  refine ((F.mono hu).trans ht).trans (hs.trans ?_)
  linarith [mul_le_mul_of_nonneg_left (hw j hj) hε]

/-- With few large slices per vertex, sampling k indices by deletion
has total lost mass at most δ across the selected rows. -/
theorem fallback (hr : R ⊆ F.pool) (hh : ∀ x ∈ R, sz (F.reports G R s x) ≤ h)
    (hk : 1 ≤ k) (hh' : 0 ≤ h) (hs : 0 < s)
    (hd : 0 < δ) (hq : q ≤ δ) (he : 0 ≤ ε) (hw : s ≤ ε*δ)
    (hu : (k:ℝ) ≤ u) (hu' : u + Fintype.card I*(2*δ) ≤ F.mass R)
    (hv : 0 ≤ v) (hv' : h*Fintype.card I ≤ v*u^2)
    (hc : v*(k:ℝ)^2 ≤ δ) : F.Thin G F.pool k q ε := by
  let H := F.heavy R (2*δ)
  have hH : u ≤ sz H := le_of_add_le_add_right
    (hu'.trans (F.heavyEstimate hr (by positivity)))
  have ht := (F.lowLoss hr H hh hh').trans (hv'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hu) hH 2) hv))
  have hsize : k ≤ H.card := Nat.cast_le.mp (hu.trans hH)
  obtain ⟨S,hS,heq,hl⟩ := Average.trimPairs (F.diagLoss G R hs) hv ht hk hsize
  have hl' : Average.total (F.loss G R s) S ≤ δ := hl.trans (by simpa [sz,heq] using hc)
  obtain ⟨S',hS',U,hU,hP⟩ := F.saveSmall hd heq hq he hw
    (fun _ hi => F.memHeavy.mp (hS hi)) hl'
  exact ⟨S',hS',U,fun i hi => ⟨(hU i hi).1.trans
    (Finset.inter_subset_inter (Finset.Subset.refl _) hr),(hU i hi).2⟩,hP⟩

end SixVertexEH.Dom.Band
end
end

-- Source OHarvest.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


theorem orderedMono (ho : F.Ordered G X k h q) (hx : X ⊆ Y) :
    F.Ordered G Y k h q := by
  obtain ⟨P,hp,hk,L,hl,ht⟩ := ho
  exact ⟨P,hp,hk,L,fun i hi => ⟨(hl i hi).1.trans hx,(hl i hi).2⟩,ht⟩

/-- Take a large remaining neighborhood, remove the test's own
block and all its neighbors, and put the test first. -/
theorem harvest (hx : X ⊆ F.pool) (hp : 0 ≤ p)
    (hd : ∀ x ∈ X, F.mass (trace G x X) ≤ p)
    (find : ∀ Y ⊆ X, M ≤ F.mass Y → ∃ y ∈ Y, h ≤ sz (F.reports G Y q y))
    (hk : 1 ≤ k) (hw : M + k*(1+p) ≤ F.mass X) :
    F.Ordered G X k h q := by
  induction k generalizing X with
  | zero => omega
  | succ k ih =>
    obtain ⟨y,hy,hh⟩ := find X (Finset.Subset.refl _) ((le_add_of_nonneg_right (by positivity)).trans hw)
    let A := X ∩ F.N G y
    have ha : A ⊆ X := Finset.inter_subset_left
    have hA : F.Ordered G A 1 h q := F.orderedOne G hh
    by_cases hk' : k = 0
    · subst k
      exact F.orderedMono hA ha
    let B := X \ (F.block (F.tag y) ∪ trace G y X)
    have hb : B ⊆ X := Finset.sdiff_subset
    have hw' : M + k*(1+p) ≤ F.mass B := by
      have hh' := F.deleteCost X (F.block (F.tag y) ∪ trace G y X)
      have hu := F.unionLe (F.block (F.tag y)) (trace G y X)
      rw [F.unit] at hu
      push_cast at hw
      unfold B
      linarith [hd y hy]
    have hB := ih (hb.trans hx)
      (fun z hz => (F.mono (Count.traceMono G z hb)).trans (hd _ (hb hz)))
      (fun Y hY => find Y (hY.trans hb)) (by omega) hw'
    rw [add_comm k]
    refine F.orderedAdd hA hB ha hb (hx hy) ?_ ?_
    · exact fun _ ha => (F.memN.mp (Finset.mem_inter.mp ha).2).2.2
    intro b hb he
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
    exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,he⟩))

end SixVertexEH.Dom.Band
end
end

-- Source OChoose.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


theorem orderOr (hk : 1 ≤ k) (hM : 0 < M) (hs : 0 < s)
    (hq : 0 ≤ q) (hw : h + Fintype.card I*q ≤ s)
    (h₁ : s ≤ Fintype.card I) (h₂ : ((k:ℝ)-1)*M < Fintype.card I)
    (h₃ : k*(1+s) ≤ M/6) (hn : ¬F.rainbow G k)
    (h₄ : ∀ Y ⊆ F.pool, M/3 ≤ F.mass Y → ∃ y ∈ Y, h ≤ sz (F.reports G Y q y)) :
    F.Ordered G F.pool k h q := by
  by_cases hb : ∀ U ⊆ F.pool, M < F.mass U → ∃ y ∈ U, s ≤ F.mass (trace G y U) ∧
      s ≤ F.mass (U \ trace G y U)
  · exact F.splitOrder G hM hs hq hw hb hk (Finset.Subset.refl _)
      (h₁.trans_eq F.size.symm) (h₂.trans_eq F.size.symm)
  push Not at hb
  obtain ⟨X,hx,hX,hl⟩ := hb
  let H := X.filter fun x => F.mass (X \ trace G x X) < s
  have hsub : H ⊆ X := Finset.filter_subset ..
  have hH : F.mass H ≤ M/2 := by
    by_contra! hh
    apply hn
    have low (x) (hx : x ∈ H) : F.mass (H \ trace G x H) ≤ s := by
      refine le_trans (F.mono (Y:=X \ trace G x X) ?_) (Finset.mem_filter.mp hx).2.le
      intro v hv
      obtain ⟨hv,he⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hsub hv,fun h => he (Finset.mem_filter.mpr
        ⟨hv,(Finset.mem_filter.mp h).2⟩)⟩
    obtain ⟨T,ht,hu,hi,hj⟩ := F.greedyClique (k:=k) (hsub.trans hx) low hs.le (by linarith)
    exact ⟨T,ht.trans (hsub.trans hx),hu,hi,hj⟩
  have hr : X \ H ⊆ F.pool := Finset.sdiff_subset.trans hx
  refine F.orderedMono (F.harvest hr hs.le ?_ (fun Y hy => h₄ Y (hy.trans hr)) hk ?_) hr
  · intro x hy
    obtain ⟨hy,hx⟩ := Finset.mem_sdiff.mp hy
    refine le_trans (F.mono (Count.traceMono G x Finset.sdiff_subset)) ?_
    exact le_of_not_ge fun he => hx (Finset.mem_filter.mpr ⟨hy,hl x hy he⟩)
  rw [F.diff hsub]
  linarith

end SixVertexEH.Dom.Band
end
end

-- Source OScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}
variable {θ : ℝ}

set_option maxHeartbeats 900000 in
theorem orderScale (hn : 256 ≤ n) (hk : 0 ≤ k) (hu : k ≤ 2*n^30)
    (ht : 0 < θ) (ht' : θ ≤ 1/n^10000) :
    n^5000 + n^10000 * θ^200 ≤ n^9800 ∧
    n^9800 ≤ n^10000 ∧ (k-1)*n^9900 < n^10000 ∧ k*(1+n^9800) ≤ n^9900/6 ∧
    θ^305 ≤ 1/(2*n^1000) ∧ θ^200 ≤ θ^180 * (1/(2*n^1000)) ∧
    k ≤ n^9000 ∧ n^9000+n^10000*(2*(1/(2*n^1000))) ≤ n^9900/3 ∧
    n^5000*n^10000 ≤ 1/n^3000*(n^9000)^2 ∧ 1/n^3000*k^2 ≤ 1/(2*n^1000) := by
  have h : 1 ≤ n := by linarith
  have h₀ : 0 < n := by linarith
  have hh : θ ≤ 1 := ht'.trans ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h)).trans_eq (div_one _))
  have hθ : θ ≤ 1/(2*n^1000) := ht'.trans
    (one_div_le_one_div_of_le (by positivity)
      (by linarith [gap hn 1000 10000 (by decide),show 0 < n^1000 by positivity]))
  refine ⟨?_,pow_le_pow_right₀ h (by decide),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one ht.le hh (by decide : (200:ℕ) ≠ 0)).trans ht')
      (show 0 ≤ n^10000 by positivity)
    rw [mul_one_div,div_self (by positivity)] at h₁
    linarith [gap hn 5000 9800 (by decide),one_le_pow₀ h (n:=5000)]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show k-1 ≤ 2*n^30 by linarith)
      (by positivity)) ?_
    linarith [gap hn 9930 10000 (by decide),show 0 < n^9930 by positivity]
  · refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
    linarith [gap hn 30 9900 (by decide),gap hn 9830 9900 (by decide),
      show 0 < n^9900 by positivity]
  · exact (pow_le_of_le_one ht.le hh (by decide)).trans hθ
  · rw [show θ^200 = θ^180*θ^20 by ring]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one ht.le hh (by decide)).trans hθ)
      (by positivity)
  · linarith [gap hn 30 9000 (by decide),show 0 < n^30 by positivity]
  · have he : n^10000*(2*(1/(2*n^1000))) = n^9000 := by field_simp
    rw [he]
    linarith [gap hn 9000 9900 (by decide),show 0 < n^9000 by positivity]
  · field_simp
    exact le_rfl
  · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hu 2)
      (by positivity : 0 ≤ 1/n^3000)) ?_
    field_simp
    linarith [gap hn 0 1940 (by decide)]

end SixVertexEH.Dom
end
end

-- Source OStart.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


/-- The first construction in Lemma 12.8. The third alternative is
returned as an all-sparse family in the original weights. -/
theorem startOrder {a : ℝ} (ha : 256 ≤ a) (he : 0 < θ) (he' : θ ≤ 1/a^10000)
    (hr : a^10000 = Fintype.card I) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ 2*a^30)
    (hn : ¬F.rainbow G k) :
    F.Ordered G F.pool k (a^5000) (θ^200) ∨ F.Thin G F.pool k (θ^305) (θ^180) := by
  have ha' : 0 < a := by linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := orderScale ha (Nat.cast_nonneg _) hk' he he'
  rw [hr] at h₁ h₂ h₃ h₈ h₉
  by_cases h : F.Thin G F.pool k (θ^305) (θ^180)
  · exact Or.inr h
  left
  apply F.orderOr hk (by positivity) (by positivity) (by positivity) h₁ h₂ h₃ h₄ hn
  intro Y hy hY
  by_contra! hh
  exact h (F.fallback hy (fun x hx => (hh x hx).le) hk (by positivity)
    (by positivity) (by positivity) h₅ (by positivity) h₆ h₇
    (h₈.trans hY) (by positivity) h₉ h₁₀)

end SixVertexEH.Dom.Band
end
end

-- Source OSelect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

omit [Fintype I] in
theorem backward (L : Fin k → Finset I) (cost : Fin k → Fin k → I → I → ℝ)
    (hne : ∀ i, (L i).Nonempty) (hp : 0 ≤ p)
    (hw : ∀ i, k*p ≤ sz (L i)*δ)
    (hn : ∀ i j a b, 0 ≤ cost i j a b)
    (hc : ∀ i j, i < j → ∀ b ∈ L j, ∑ a ∈ L i, cost i j a b ≤ p) :
    ∃ f : Fin k → I, (∀ i, f i ∈ L i) ∧ ∀ i j, i < j → cost i j (f i) (f j) ≤ δ := by
  choose f₀ hf₀ using fun i => hne i
  suffices step : ∀ S : Finset (Fin k), ∃ f : Fin k → I,
      (∀ i, f i ∈ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → cost i j (f i) (f j) ≤ δ by
    obtain ⟨f,hf,hh⟩ := step Finset.univ
    exact ⟨f,hf,fun i j => hh _ (Finset.mem_univ i) _ (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on_min with
  | empty => exact ⟨f₀,hf₀,by simp⟩
  | @insert i S hmin ih =>
    obtain ⟨f,hf,hh⟩ := ih
    let g (a : I) := ∑ j ∈ S, cost i j a (f j)
    have ht : ∑ a ∈ L i, g a ≤ sz (L i)*δ := by
      unfold g
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (fun j hj => hc i j (hmin j hj) _ (hf j))).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _))) hp).trans (hw i)
    obtain ⟨a,ha,hu⟩ := Average.atMost g (hne i)
    have hg := le_of_mul_le_mul_left (hu.trans ht) (Count.pos (hne i))
    refine ⟨Function.update f i a,?_,?_⟩
    · intro j
      by_cases he : j = i
      · subst j; simpa using ha
      simpa [Function.update_of_ne he] using hf j
    intro u h₁ v h₂ huv
    rcases Finset.mem_insert.mp h₂ with rfl|hv
    · rcases Finset.mem_insert.mp h₁ with rfl|hu
      · exact (lt_irrefl _ huv).elim
      · exact (not_lt_of_ge (hmin u hu).le huv).elim
    rw [Function.update_of_ne (hmin v hv).ne']
    rcases Finset.mem_insert.mp h₁ with rfl|hu
    · rw [Function.update_self]
      exact (Finset.single_le_sum (fun j _ => hn u j a (f j)) hv).trans hg
    rw [Function.update_of_ne (hmin u hu).ne']
    exact hh u hu v hv huv

end SixVertexEH.Dom.Band
end
end

-- Source ODiscard.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

omit [Fintype I] in
theorem massUnion {K : Type} (S : Finset K) (U : K → Finset V) :
    F.mass (S.biUnion U) ≤ ∑ j ∈ S, F.mass (U j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    exact (F.unionLe _ _).trans (add_le_add le_rfl ih)

omit [Fintype I] in
theorem massAvoid {K : Type} (S : Finset K) (U : K → Finset V)
    (h : ∑ j ∈ S, F.mass (U j) ≤ F.mass X/2) :
    ∃ Y ⊆ X, F.mass X/2 ≤ F.mass Y ∧ ∀ x ∈ Y, ∀ j ∈ S, x ∉ U j := by
  refine ⟨X \ S.biUnion U,Finset.sdiff_subset,?_,?_⟩
  · linarith only [F.deleteCost X (S.biUnion U),(F.massUnion S U).trans h]
  exact fun _ hx j hj hh =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨j,hj,hh⟩)

omit [Fintype I] in
theorem massHalf {K : Type} (S : Finset K) (U : K → Finset V)
    (hc : sz S * p ≤ 1/2)
    (h : ∀ j ∈ S, F.mass (U j) ≤ p * F.mass X) :
    ∃ Y ⊆ X, F.mass X/2 ≤ F.mass Y ∧ ∀ x ∈ Y, ∀ j ∈ S, x ∉ U j := by
  apply F.massAvoid S U
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (F.nn _)).trans_eq (by ring)

omit [Fintype I] in
theorem rowSelection (L : Fin k → Finset I) (T : Fin k → I → Finset V)
    (E : Fin k → V → Finset I)
    (hn : ∀ i, (L i).Nonempty) (ht : ∀ i, ∀ a ∈ L i, 0 < F.mass (T i a))
    (hp : 0 ≤ p) (hd : 0 ≤ δ) (hk : k*δ ≤ 1/2) (hw : ∀ i, k*p ≤ sz (L i)*δ)
    (he : ∀ i j, i < j → ∀ b ∈ L j, ∀ x ∈ T j b, sz (E i x) ≤ p) :
    ∃ (f : Fin k → I) (W : Fin k → Finset V),
      (∀ i, f i ∈ L i) ∧ (∀ j, W j ⊆ T j (f j) ∧ F.mass (T j (f j))/2 ≤ F.mass (W j)) ∧
      ∀ i j, i < j → ∀ x ∈ W j, f i ∉ E i x := by
  let cost (i j : Fin k) (a b : I) := F.tax (T j b) (E i) a / F.mass (T j b)
  have h₁ (i j : Fin k) (a b : I) : 0 ≤ cost i j a b := div_nonneg (F.nn _) (F.nn _)
  have h₂ (i j : Fin k) (hij : i < j) (b) (hb : b ∈ L j) :
      ∑ a ∈ L i, cost i j a b ≤ p := by
    unfold cost
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (ht j b hb)]
    exact F.taxSum _ _ _ (he i j hij b hb)
  obtain ⟨f,hf,hc⟩ := backward L cost hn hp hw h₁ h₂
  let D (j i : Fin k) := (T j (f j)).filter fun x => f i ∈ E i x
  have h₃ (j : Fin k) (i : Fin k) (hi : i ∈ Finset.Iio j) :
      F.mass (D j i) ≤ δ * F.mass (T j (f j)) :=
    (div_le_iff₀ (ht j _ (hf j))).mp (hc i j (Finset.mem_Iio.mp hi))
  have h₄ (j : Fin k) : sz (Finset.Iio j) * δ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))) hd).trans hk
  choose W hs hu hv using fun j => F.massHalf (Finset.Iio j) (D j) (h₄ j) (h₃ j)
  refine ⟨f,W,hf,fun j => ⟨hs j,hu j⟩,?_⟩
  exact fun i j hij x hx hh => hv _ _ hx _ (Finset.mem_Iio.mpr hij)
    (Finset.mem_filter.mpr ⟨hs _ hx,hh⟩)

end SixVertexEH.Dom.Band
end
end

-- Source OLists.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


structure Eligible (F : Band I V) [Fintype I] (G : SimpleGraph V) (k : ℕ) (h θ : ℝ)
    (L : Fin k → Finset I) (T : Fin k → I → Finset V) : Prop where
  width : ∀ i, h - k ≤ sz (L i)
  sub : ∀ i, ∀ a ∈ L i, T i a ⊆ F.block a
  size : ∀ i, ∀ a ∈ L i, θ^301 ≤ F.mass (T i a)
  robust : ∀ i, ∀ a ∈ L i, F.protectedPart G (T i a) (θ^700)
  test : ∀ i j, i < j → ∃ y ∈ F.pool, F.tag y ∉ L i ∧
    (∀ a ∈ L i, Full G y (T i a)) ∧ ∀ b ∈ L j, EmptyTo G y (T j b)

theorem eligible (he : 0 < θ) (he' : θ ≤ 1/32)
    (hn : ∀ i, ¬ SparsePart Gᶜ (F.block i) (θ^201) (θ^70))
    (ho : F.Ordered G F.pool k h (θ^200)) :
    ∃ L T, F.Eligible G k h θ L T := by
  obtain ⟨P,hp,hk,A,ha,ht⟩ := ho
  let L (i : Fin k) := F.heavy (A i) (θ^200) \ P.image F.tag
  have hl (i : Fin k) : h-k ≤ sz (L i) := by
    have hs : F.heavy (A i) (θ^200) ⊆ L i ∪ P.image F.tag := by
      intro v hv
      by_cases h : v ∈ P.image F.tag
      · exact Finset.mem_union_right _ h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,h⟩)
    have h₁ := ((ha i i.isLt).2.trans (Count.mono hs)).trans (Count.unionBound _ _)
    have h₂ : sz (P.image F.tag) ≤ k := Nat.cast_le.mpr (Finset.card_image_le.trans hk.le)
    linarith
  have pick (i : Fin k) (u : I) (hu : u ∈ L i) := F.protect (i:=u)
    Finset.inter_subset_left he he' (F.memHeavy.mp (Finset.mem_sdiff.mp hu).1) (hn u)
  choose! T hs hw hc using pick
  refine ⟨L,T,hl,fun i a hb => (hs i a hb).trans Finset.inter_subset_left,hw,hc,?_⟩
  intro i j hij
  obtain ⟨y,hy,hu,hv⟩ := ht i j hij j.isLt
  exact ⟨y,hp hy,fun hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_image_of_mem _ hy),
    fun a hh _ he => hu _ (Finset.mem_inter.mp (hs _ a hh he)).2,
    fun b hh _ he => hv _ (Finset.mem_inter.mp (hs _ b hh he)).2⟩

end SixVertexEH.Dom.Band
end
end

-- Source OExceptions.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

variable {L : Fin k → Finset I} {T : Fin k → I → Finset V} {e : I → V} {H : SimpleGraph I}

def MixedAt (G : SimpleGraph V) (X : Finset V) (x : V) (q : ℝ) :=
  q ≤ F.mass (trace G x X) ∧ q ≤ F.mass (X \ trace G x X)

def flagged (G : SimpleGraph V) (L : Fin k → Finset I) (T : Fin k → I → Finset V)
    (θ : ℝ) (i : Fin k) (x : V) :=
  (L i).filter fun a => F.tag x = a ∨ F.MixedAt G (T i a) x (θ^900)

theorem fewFlags (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ i j, H.Adj i j → LowDegreePair G (F.block i) (F.block j) (θ^2000))
    (hl : F.Eligible G k h θ L T) (i j : Fin k) (hij : i < j)
    (b) (hb : b ∈ L j) (x) (hx : x ∈ T j b) :
    sz (F.flagged G L T θ i x) ≤ 1+r := by
  let S := F.flagged G L T θ i x
  have hx' := F.sub b (hl.sub j b hb hx)
  obtain ⟨y,hy,hn,hu,hv⟩ := hl.test i j hij
  have bound : sz (S.erase (F.tag x)) < r := by
    apply F.observation (x:=x) (y:=y) (T:=T i) hg hh he he' hα hd hx' hy
      (fun h => hv b hb x hx h.symm)
    intro a ha
    obtain ⟨ha,hS⟩ := Finset.mem_erase.mp ha
    obtain ⟨ha',ht⟩ := Finset.mem_filter.mp hS
    have ht' : trace G y (T i a) = T i a :=
      Finset.filter_true_of_mem (fun v hv => hu a ha' v hv)
    refine ⟨ha,fun eq => hn (eq ▸ ha'),hl.sub i a ha',hl.robust i a ha',
      ?_,ht.resolve_left (Ne.symm ha)⟩
    rw [ht',Finset.sdiff_self,F.empty]
    positivity
  have hs : S ⊆ {F.tag x} ∪ S.erase (F.tag x) := by
    intro a ha
    by_cases h : a = F.tag x
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h)
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h,ha⟩)
  exact ((Count.mono hs).trans (Count.unionBound _ _)).trans
    (add_le_add (by simp [sz]) bound.le)

end SixVertexEH.Dom.Band
end
end

-- Source ORows.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


structure Rows (F : Band I V) (G : SimpleGraph V) (k : ℕ) (θ : ℝ) where
  idx : Fin k ↪ I
  T : Fin k → Finset V
  W : Fin k → Finset V
  bit : Fin k → V → Bool
  sub : ∀ i, T i ⊆ F.block (idx i)
  part : ∀ i, W i ⊆ T i
  large : ∀ i, θ^301 ≤ F.mass (T i)
  half : ∀ i, F.mass (T i)/2 ≤ F.mass (W i)
  robust : ∀ i, F.protectedPart G (T i) (θ^700)
  zeroBit : ∀ i j, i < j → ∀ x ∈ W j, bit i x = false → F.mass (trace G x (T i)) < θ^900
  oneBit : ∀ i j, i < j → ∀ x ∈ W j, bit i x = true → F.mass (T i \ trace G x (T i)) < θ^900

variable {L : Fin k → Finset I} {T : Fin k → I → Finset V} {e : I → V} {H : SimpleGraph I}

theorem getRows (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ i j, H.Adj i j → LowDegreePair G (F.block i) (F.block j) (θ^2000))
    (hl : F.Eligible G k h θ L T)
    (hr : 0 ≤ r) (hh' : (k:ℝ) < h)
    (hδ : 0 ≤ δ) (hk : k*δ ≤ 1/2) (hw : k*(1+r) ≤ (h-k)*δ) :
    Nonempty (F.Rows G k θ) := by
  have hn (i) : (L i).Nonempty := Count.nonempty ((sub_pos.mpr hh').trans_le (hl.width i))
  have ht (i) (a) (ha : a ∈ L i) : 0 < F.mass (T i a) :=
    lt_of_lt_of_le (by positivity) (hl.size i a ha)
  obtain ⟨f,W,hf,hW,hE⟩ := F.rowSelection L T (F.flagged G L T θ) hn ht
    (by positivity) hδ hk (fun i => hw.trans (mul_le_mul_of_nonneg_right (hl.width i) hδ))
    (F.fewFlags hg hh he he' hα hd hl)
  have diff (i j) (hij : i < j) : f i ≠ f j := by
    obtain ⟨x,hx⟩ := F.nonempty ((half_pos (ht j _ (hf j))).trans_le (hW j).2)
    have htag := F.own _ _ (hl.sub _ _ (hf j) ((hW j).1 hx))
    exact fun h => hE i j hij x hx (Finset.mem_filter.mpr ⟨hf i,Or.inl (htag.trans h.symm)⟩)
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hu|hu|hu
    · exact (diff i j hu h).elim
    · exact hu
    · exact (diff j i hu h.symm).elim
  let A (i) := T i (f i)
  let bit (i) (x) := decide (θ^900 ≤ F.mass (trace G x (A i)))
  refine ⟨⟨⟨f,inj⟩,A,W,bit,fun i => hl.sub i _ (hf i),fun i => (hW i).1,
    fun i => hl.size i _ (hf i),fun i => (hW i).2,fun i => hl.robust i _ (hf i),?_,?_⟩⟩
  · intro i j hij x hx hb
    exact lt_of_not_ge (of_decide_eq_false hb)
  intro i j hij x hx hb
  exact lt_of_not_ge fun h => hE i j hij x hx (Finset.mem_filter.mpr
    ⟨hf i,Or.inr ⟨of_decide_eq_true hb,h⟩⟩)

end SixVertexEH.Dom.Band
end
end
