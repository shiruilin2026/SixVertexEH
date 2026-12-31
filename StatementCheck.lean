import AllResults

/- Re-elaborate every indexed statement as written in the project. -/
namespace SixVertexEH

-- SixVertexEH/DominoCuts.lean
section
open SimpleGraph
open scoped Classical
variable {V I : Type}

theorem OriginalStatements.lem_13_1 [Fintype V] (G : SimpleGraph V) (A B : Finset V) (u v : V)
    (hyp : Avoids G domino ∧
      Distinguishes G A B u v ∧
      ¬ G.Adj u v) :
    ∃ (k : ℕ) (C D : Fin k → Finset V),
      (∀ i, C i ⊆ A ∧ D i ⊆ B ∧ CompleteTo G (C i) (D i) ∧
        (subgraphOn Gᶜ (C i)).Connected ∧ (subgraphOn Gᶜ (D i)).Connected) ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃! i, a ∈ C i ∧ b ∈ D i) ∧
      (∀ a ∈ A, ∀ X, CoPart G (trace G a B) X ↔ ∃ i, a ∈ C i ∧ D i = X) ∧
      (∀ b ∈ B, ∀ X, CoPart G (trace G b A) X ↔ ∃ i, b ∈ D i ∧ C i = X) :=
  _root_.SixVertexEH.lem_13_1 G A B u v hyp

theorem OriginalStatements.lem_13_2 (L : ℝ) (x : ℝ)
    (hyp : 10 ≤ L ∧
      0 < x ∧
      x < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ c →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B u v,
    Distinguishes G A B u v → ¬ G.Adj u v → (cross G A B : ℝ) ≤ q₀ * sz A * sz B →
    TrimCut G A B (2 * q₀ ^ ((1 : ℝ) / 4)) x ∨
    (∃ q : ℝ, x / 4 ≤ q ∧ q ≤ q₀ ∧ (SparsePart Gᶜ A (q ^ 3) (q ^ L) ∨
      SparsePart Gᶜ B (q ^ 3) (q ^ L))) ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ q₀ ∧
      (let k := ⌈q ^ (-(1 : ℝ) / 32)⌉₊
       ∃ X Y : Fin k → Finset (Fin n), Blocks A X (q ^ (L + 5) * sz A) ∧
        Blocks B Y (q ^ (L + 5) * sz B) ∧ Paired G X Y (q ^ ((1 : ℝ) / 20)) ∧
        OffDiagonal G X Y ∧ OneUniform G X Y) :=
  _root_.SixVertexEH.lem_13_2 L x hyp

theorem OriginalStatements.lem_13_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
    Disjoint A B → density G A B ≤ p →
    ∃ X Y, Trimmed A B X Y (2 * p ^ ((1 : ℝ) / 8)) ∧
      ((cross G X Y : ℝ) ≤ x * sz A * sz B / 4 ∨
        ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ R ⊆ X, q ^ ((1 : ℝ) / 8) * sz A ≤ sz R ∧
        (∀ r ∈ R, q ^ 2 * sz B ≤ sz (trace G r Y) ∧ sz (trace G r Y) ≤ Real.sqrt q * sz B) ∧
        ∀ b ∈ B, sz (R.filter (fun r => b ∈ trace G r Y)) ≤ Real.sqrt q * sz A) :=
  _root_.SixVertexEH.lem_13_3

theorem OriginalStatements.thm_13_4 :
    let L : ℕ := 10 ^ 6
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B u v,
    Distinguishes G A B u v → density G A B ≤ p →
    TrimCut G A B (3 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧
      (ErrorIn G S (q ^ (-(1 : ℝ) / 10 ^ 13)) (q ^ (312 * L)) (q ^ L) ∨
        SparsePart Gᶜ S (q ^ (312 * L)) (q ^ L)) :=
  _root_.SixVertexEH.thm_13_4

theorem OriginalStatements.lem_14_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)), Avoids Jᶜ domino → ∀ A B u v,
    Distinguishes J A B u v → J.Adj u v → density J A B ≤ p →
    TrimCut J A B (2 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧
      ((∃ S, (S = A ∨ S = B) ∧ AntiIn J S ⌈q ^ (-(1 : ℝ) / 16)⌉₊ (q ^ 20020 * sz S)) ∨
        SparsePart J A (q ^ 2) (q ^ 20000)) :=
  _root_.SixVertexEH.lem_14_1

theorem OriginalStatements.thm_14_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
      ColumnSetting J A B R N q →
      (∃ k : ℕ, q ^ (-(1 : ℝ) / 10 ^ 20) ≤ (k : ℝ) ∧ ∃ U : Fin k → Finset (Fin n),
        (Blocks A U (q ^ (10 ^ 12 : ℕ) * sz A) ∨ Blocks B U (q ^ (10 ^ 12 : ℕ) * N)) ∧
        SmallError J U (q ^ 100)) ∨
      ∃ S ⊆ B, S.Nonempty ∧ q ^ (10 ^ 12 : ℕ) * N ≤ sz S ∧ Sparse J (q ^ 100) S :=
  _root_.SixVertexEH.thm_14_2

theorem OriginalStatements.lem_14_3 (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    ∀ R₀ ⊆ R, q ^ ((1 : ℝ) / 10) * sz R ≤ sz R₀ →
    ∀ M : Fin n → Finset (Fin 4 → Fin n),
    (∀ r ∈ R₀, q ^ C * (N : ℝ) ^ 4 ≤ sz (M r) ∧
      ∀ f ∈ M r, ∀ i, f i ∈ trace J r B) →
    (∀ r ∈ R₀, ∀ s ∈ R₀, (∃ f ∈ M r, ∀ i, f i ∉ trace J s B) →
      (∃ g ∈ M s, ∀ i, g i ∉ trace J r B) → ¬ J.Adj r s) →
    AntiIn J A (cutLength q 32) (q ^ (C + 3) * sz A) :=
  _root_.SixVertexEH.lem_14_3 C hC

theorem OriginalStatements.prop_14_4 (D : ℝ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    AntiIn J A (cutLength q 32) (q ^ (2 * D + 3) * sz A) ∨
    ∀ p ∈ B, ∀ y ∈ B, p ≠ y → ¬ J.Adj p y →
      sz (R.filter (fun r => ExceptionalRow J B N p y r (q ^ D))) <
        q ^ ((1 : ℝ) / 10) * sz R :=
  _root_.SixVertexEH.prop_14_4 D hD

theorem OriginalStatements.thm_14_5 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    ¬ AntiIn J A (cutLength q 32) (q ^ 4803 * sz A) →
    ¬ ThinIn J B (cutLength q 32) (q ^ 600 * N) (q ^ 100) →
    ∀ ν : Fin n → ℝ, (∀ p ∈ B, 0 ≤ ν p) → (∑ p ∈ B, ν p) = 1 →
    ∃ E ⊆ R, sz E ≤ q ^ ((1 : ℝ) / 25) * sz R ∧
      ∀ r ∈ R \ E, ∀ U ⊆ trace J r B, q ^ 3 * N ≤ sz U →
      ∃ X ⊆ U, q ^ 300 * N ≤ sz X ∧ WeightedClass J B X ν q :=
  _root_.SixVertexEH.thm_14_5

theorem OriginalStatements.cor_14_6 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    let t := cutLength q 200000
    let μ := incidence J R B
    (∃ X ⊆ B, 1 / (t : ℝ) ^ 4 ≤ ∑ x ∈ X, μ x ∧
      conditionalDensity J μ X ≤ (t : ℝ) ^ (-(1 : ℝ) / 10)) →
    AntiIn J A (cutLength q 32) (q ^ 4803 * sz A) ∨
    ∃ k : ℕ, ⌈(t : ℝ) ^ ((1 : ℝ) / 40)⌉₊ ≤ k ∧ ThinIn J B k (q ^ 600 * N) (q ^ 100) :=
  _root_.SixVertexEH.cor_14_6

theorem OriginalStatements.lem_14_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ P ⊆ B, sz P ≤ q ^ (-(1 : ℝ) / 100) →
    ∃ E ⊆ R, sz E ≤ q ^ ((1 : ℝ) / 20) * sz R ∧
      ∀ a ∈ R \ E, ∃ W, GoodRow J B P W a N q :=
  _root_.SixVertexEH.lem_14_7

theorem OriginalStatements.lem_14_8 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ P ⊆ B, sz P ≤ q ^ (-(1 : ℝ) / 100) → ∀ a ∈ R, ∀ W, GoodRow J B P W a N q →
    ∀ U ⊆ W, ∀ P' ⊆ P, ∀ δ τ h : ℝ, 0 < δ → δ < τ → 0 < h →
    h ≤ q ^ 100 * δ ^ 2 → q ^ 50 ≤ δ →
    ∃ L ⊆ U, sz (U \ L) < 2 * cutLength q 1000 * (sz P' + 1) * τ * N ∧
      ((∀ p ∈ P', sz (trace J p L) < δ * N) ∨
       ∃ p ∈ P', ∃ C ⊆ trace J p L, τ * N < sz C ∧
        ∀ r ∈ P', ∀ S ⊆ trace J r C, δ * N ≤ sz S →
        h * N * sz (C \ S) ≤ (cross J S (trace J r L \ trace J p L) : ℝ) +
          cross J S (trace J r C \ S)) :=
  _root_.SixVertexEH.lem_14_8

theorem OriginalStatements.thm_14_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ P ⊆ B, sz P ≤ q ^ (-(1 : ℝ) / 100) → ∀ a ∈ R, ∀ W, GoodRow J B P W a N q →
    ∀ U ⊆ trace J a B, q ^ 3 * N ≤ sz U →
    ∃ X ⊆ U, q ^ 10 * N ≤ sz X ∧ ∀ x ∈ X, ∀ y ∈ X, trace J x P = trace J y P :=
  _root_.SixVertexEH.thm_14_9

theorem OriginalStatements.lem_14_10 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    let t := cutLength q 200000
    let μ := incidence J R B
    (∀ X ⊆ B, 1 / (t : ℝ) ^ 4 ≤ (∑ x ∈ X, μ x) →
      (t : ℝ) ^ (-(1 : ℝ) / 10) < conditionalDensity J μ X) →
    ∃ (m : ℕ) (U : Fin t → Finset (Fin n)) (e : Fin t → Fin n),
      q ^ 12 * N ≤ (m : ℝ) ∧ Blocks B U m ∧ (∀ i, (U i).card = m) ∧ Handles J U e ∧
      (∀ i, e i ∈ R) ∧ SmallError J U (1 / (t : ℝ) ^ 200) ∧
      ((denseIndex Jᶜ U (1 / (t : ℝ) ^ 200)).cliqueNum : ℝ) < Real.sqrt t :=
  _root_.SixVertexEH.lem_14_10

theorem OriginalStatements.lem_14_11 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (m : ℕ) (U : Fin t → Finset (Fin n)), Blocks Finset.univ U m → (∀ i, (U i).card = m) →
    SmallError G U (1 / (t : ℝ) ^ 200) →
    ((denseIndex G U (1 / (t : ℝ) ^ 200)).cliqueNum : ℝ) < Real.sqrt t →
    AntiIn Gᶜ Finset.univ t ((m : ℝ) / (t : ℝ) ^ 6) ∨
    ∃ (k : ℕ) (ι : Fin k ↪ Fin t) (X : Fin k → Finset (Fin n)),
      (t : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧ Retained U ι X (1 / (5 * t)) ∧
      Layout G (1 / (t : ℝ) ^ 90) X ∧
      ∀ (F : SimpleGraph (Fin n)), (F = G ∨ F = Gᶜ) → ∀ e, Handles F U e → Handles F X (e ∘ ι) :=
  _root_.SixVertexEH.lem_14_11

end

-- SixVertexEH/DominoPairs.lean
section
open SimpleGraph
open scoped Classical
variable {V I : Type} {t k : ℕ}

theorem OriginalStatements.thm_12_1 : EH domino :=
  _root_.SixVertexEH.thm_12_1

theorem OriginalStatements.lem_12_2 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Fin t → Finset (Fin n)), Blocks Finset.univ A 0 →
    (¬ ∃ (f : cycleGraph 4 ↪g G) (ι : Fin 4 ↪ Fin t), ∀ i, f i ∈ A (ι i)) →
    let k := ⌈(t : ℝ) ^ ((1 : ℝ) / 100)⌉₊
    ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset (Fin n)), Retained A ι B (ε ^ 3) ∧
      CompleteOrThin G B ε :=
  _root_.SixVertexEH.lem_12_2

theorem OriginalStatements.lem_12_3 (r : ℕ) (hr : 1 ≤ r) (G : SimpleGraph (Fin r)) :
    (unsquared G : ℝ) / r ≤ 2 * G.cliqueNum * Real.sqrt r :=
  _root_.SixVertexEH.lem_12_3 r hr G

theorem OriginalStatements.cor_12_4 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A : Fin t → Finset (Fin n)) (b : Fin t → Fin n), Blocks Finset.univ A 0 →
    Handles G A b →
    let big := ∃ S : Finset (Fin t), (t : ℝ) ^ ((1 : ℝ) / 10) ≤ sz S ∧
      G.IsClique (b '' (S : Set (Fin t)))
    (big → ∃ k : ℕ, (t : ℝ) ^ ((1 : ℝ) / 1000) ≤ (k : ℝ) ∧
      ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset (Fin n)),
        Retained A ι B (ε ^ 3) ∧ CompleteOrThin G B ε) ∧
    (¬ big → ∃ S : Finset (Fin t), (t : ℝ) ^ ((3 : ℝ) / 10) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj (b i) (b j) → Anticomplete G (A i) (A j)) :=
  _root_.SixVertexEH.cor_12_4

theorem OriginalStatements.lem_12_5 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (r : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin r → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1 / (r : ℝ) ^ 4 →
    (∀ i j, i ≠ j → CompleteTo G (A i) (A j) ∨ CompleteTo G (B i) (B j)) →
    ∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((r : ℝ) ^ ((1 : ℝ) / 1000)) (ε ^ 3 / 2) ε :=
  _root_.SixVertexEH.lem_12_5

theorem OriginalStatements.thm_12_6 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → OffDiagonal G A B → x ≤ ε ^ 4 →
    ∀ z : ℝ, 0 < z → z ≤ ε →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((t : ℝ) ^ ((1 : ℝ) / 10000)) (z ^ 6) z) ∨
    (let r := ⌈(t : ℝ) ^ ((1 : ℝ) / 10)⌉₊
     ∃ (ι : Fin r ↪ Fin t) (X Y : Fin r → Finset (Fin n)), Retained A ι X (1 / 2) ∧
       Retained B ι Y (1 / 2) ∧ ∀ i j, i ≠ j →
       LowDegreePair G (X i) (X j) ε ∨ LowDegreePair G (Y i) (Y j) ε) :=
  _root_.SixVertexEH.thm_12_6

theorem OriginalStatements.lem_12_7 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / (r : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)), W.Nonempty →
    SparsePart Gᶜ W (1 / 8) (θ ^ 70) ∨ ∃ T ⊆ W, θ ^ 101 * sz W ≤ sz T ∧
      ∀ D ⊆ T, sz D ≤ θ ^ 500 * sz W → (subgraphOn Gᶜ (T \ D)).Connected :=
  _root_.SixVertexEH.lem_12_7

theorem OriginalStatements.lem_12_8 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / (r : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A : Fin r → Finset (Fin n)) (b : Fin r → Fin n), Blocks Finset.univ A 0 →
    Handles G A b → ∀ F : SimpleGraph (Fin r), (F.indepNum : ℝ) < (r : ℝ) ^ ((1 : ℝ) / 10000) →
    (∀ i j, F.Adj i j → LowDegreePair G (A i) (A j) (θ ^ 2000)) →
    (∃ (S : Finset (Fin r)) (f : Fin r → Fin n), ⌈(r : ℝ) ^ ((3 : ℝ) / 1000)⌉₊ ≤ S.card ∧
      (∀ i ∈ S, f i ∈ A i) ∧ G.IsClique (f '' (S : Set (Fin r)))) ∨
    (∃ i, SparsePart Gᶜ (A i) (θ ^ 201) (θ ^ 70)) ∨
    ErrorSub G A ((r : ℝ) ^ ((1 : ℝ) / 100000)) (θ ^ 305) (θ ^ 180) :=
  _root_.SixVertexEH.lem_12_8

theorem OriginalStatements.thm_12_9 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → OffDiagonal G A B →
    OneUniform G A B → x ≤ 1 / (t : ℝ) ^ 2000 → ∀ z : ℝ, 0 < z → z ≤ 1 / (t : ℝ) ^ 500 →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((t : ℝ) ^ ((1 : ℝ) / 10 ^ 7)) (z ^ 310) z) ∨
    ∃ i, SparsePart Gᶜ (A i) (z ^ 310) z ∨ SparsePart Gᶜ (B i) (z ^ 310) z :=
  _root_.SixVertexEH.thm_12_9

end

-- SixVertexEH/DominoTransfer.lean
section
open SimpleGraph


theorem OriginalStatements.cor_15_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ F, (F = G ∨ F = Gᶜ) → ∀ A B u v, Distinguishes F A B u v → density F A B ≤ p →
    TrimCut F A B (3 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧
      (ErrorIn F S (q ^ (-(1 : ℝ) / 10 ^ 20)) (q ^ (10 ^ 12 : ℕ)) (q ^ 100) ∨
       RestrictionIn F S (q ^ 100) (q ^ (10 ^ 12 : ℕ) * sz S)) :=
  _root_.SixVertexEH.cor_15_1

theorem OriginalStatements.lem_15_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    let l := cutLength q (10 ^ 20)
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ B : Fin l → Finset (Fin n), Blocks Finset.univ B 0 → SmallError G B (q ^ 100) →
    (∃ i, RestrictionIn G (B i) (q ^ 8) (sz (B i) / 5)) ∨
    ∃ C : Fin l → Finset (Fin n), Retained B (Function.Embedding.refl _) C (q ^ 21) ∧
      SmallError G C (q ^ 50) ∧ Pairwise (fun i j => ∃ u v, Distinguishes G (C i) (C j) u v) :=
  _root_.SixVertexEH.lem_15_2

theorem OriginalStatements.lem_15_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x ≤ c →
    let β := x ^ ((1 : ℝ) / 10000)
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)), Sparse F x Finset.univ →
    SparsePart F Finset.univ β (β * x) ∨
    ∃ B : Fin ⌈1 / β⌉₊ → Finset (Fin n), Blocks Finset.univ B (x ^ 2 * n) ∧
      Pairwise (fun i j => (∃ u v, Distinguishes F (B i) (B j) u v) ∧
        density F (B i) (B j) ≤ Real.sqrt x) :=
  _root_.SixVertexEH.lem_15_3

theorem OriginalStatements.thm_15_4 :
    ∃ b c : ℝ, 40 ≤ b ∧ 0 < c ∧ ∀ x : ℝ, 0 < x → x ≤ c →
    ∀ n : ℕ, x ^ (-b) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∃ (l : ℕ) (B : Fin l → Finset (Fin n)), 2 ≤ l ∧ (l : ℝ) ≤ 1 / x ∧
      Blocks Finset.univ B ((n : ℝ) / (l : ℝ) ^ b) ∧ SmallError G B x :=
  _root_.SixVertexEH.thm_15_4

theorem OriginalStatements.thm_15_5 :
    ∃ d c : ℝ, 40 ≤ d ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ c →
    ∀ n : ℕ, ε ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∃ B : Fin ⌈1 / ε⌉₊ → Finset (Fin n), Blocks Finset.univ B (ε ^ d * n) ∧
      SmallError G B (ε ^ 40) :=
  _root_.SixVertexEH.thm_15_5

theorem OriginalStatements.lem_16_1 :
    ∃ D c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → y ≤ c →
    ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∀ S, (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
    RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
      LargePair S Finset.univ (y ^ D * n) ((1 - 4 * y) * n) :=
  _root_.SixVertexEH.lem_16_1

end

-- SixVertexEH/LeafCases.lean
section
open SimpleGraph
open scoped Classical
variable {U V W I : Type}

theorem OriginalStatements.lem_5_1 [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (Δ M : ℝ)
    (hyp : Disjoint X Y ∧
      (∀ y ∈ Y, ∃ x ∈ X, G.Adj y x) ∧
      0 ≤ Δ ∧
      (∀ x ∈ X, (degIn G x Y : ℝ) ≤ Δ) ∧
      Δ < M) :
    sz Y ≤ 160 * Real.sqrt (M * Δ) ∨
    ∃ S ⊆ X, 2 ≤ S.card ∧ ∀ x ∈ S, M / sz S ^ 2 ≤
      sz (Y.filter (fun y => G.Adj x y ∧ ∀ z ∈ S, z ≠ x → ¬ G.Adj z y)) :=
  _root_.SixVertexEH.lem_5_1 G X Y Δ M hyp

theorem OriginalStatements.cor_5_2 [Fintype V] (H : SimpleGraph V)
    (hyp : Fintype.card V = 6 ∧
      PrimeOn H Finset.univ ∧
      (∃ v, degIn H v Finset.univ = 1) ∧
      (∃ v, degIn H v Finset.univ = 4)) : EH H :=
  _root_.SixVertexEH.cor_5_2 H hyp

theorem OriginalStatements.thm_6_1 : EH squareLeaves :=
  _root_.SixVertexEH.thm_6_1

theorem OriginalStatements.lem_6_2 [Fintype V] (G : SimpleGraph V) (f : pentagonLayers 2 ↪g G) (x : V)
    (hyp : Avoids G squareLeaves ∧
      x ∉ Set.range f) :
    ¬ ∃! i, G.Adj x (f i) :=
  _root_.SixVertexEH.lem_6_2 G f x hyp

theorem OriginalStatements.lem_6_3 :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (R P : Finset (Fin n)) e r,
      TraceSetting G squareLeaves R P e r → ∀ p ∈ P, ∀ A ⊆ R, ∀ B ⊆ R, Disjoint A B →
      Full G p A → EmptyTo G p B →
      let h : ℝ := homOn G R
      ∃ l : ℕ, (l : ℝ) ≤ 2 * h * (4 * h + 1) * h ^ (1 / σ) ∧ RectanglePartition G A B l :=
  _root_.SixVertexEH.lem_6_3

theorem OriginalStatements.thm_7_1 : EH pentagonLeaf :=
  _root_.SixVertexEH.thm_7_1

theorem OriginalStatements.lem_7_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X : Finset V)
    (hyp : TraceSetting G pentagonLeaf R P e r ∧
      X ⊆ R ∧
      1 ≤ X.card ∧
      Set.InjOn (fun x => trace G x P) (X : Set V)) :
    ∃ Y ⊆ X, sz X / primeLoss G R P ≤ sz Y ∧ (3 < Y.card → PrimeOn G Y) :=
  _root_.SixVertexEH.lem_7_2 G R P e r X hyp

theorem OriginalStatements.lem_7_3 [Fintype I] (Q : SimpleGraph I) (Z : Finset V) (F : I → Finset V)
    (hyp : PrimeOn Q Finset.univ ∧
      4 ≤ Fintype.card I ∧
      (∀ i, F i ⊆ Z) ∧
      Pairwise (fun i j => ¬ F i ⊆ F j) ∧
      (∀ x ∈ Z, ∀ y ∈ Z,
      let A := supportOf F x \ supportOf F y
      let B := supportOf F y \ supportOf F x
      CompleteTo Q A B ∨ Anticomplete Q A B)) :
    Petals F Z ∨ Petals (fun i => Z \ F i) Z :=
  _root_.SixVertexEH.lem_7_3 Q Z F hyp

theorem OriginalStatements.lem_7_4 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ) (m : ℕ)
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
  _root_.SixVertexEH.lem_7_4 G R P e r η m a b hyp

theorem OriginalStatements.thm_8_1 : EH houseLeaf :=
  _root_.SixVertexEH.thm_8_1

theorem OriginalStatements.lem_8_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ)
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
  _root_.SixVertexEH.lem_8_2 G R P e r η A B Y F hyp

theorem OriginalStatements.lem_8_3 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (A B Y : Finset V)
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
  _root_.SixVertexEH.lem_8_3 G R P e r A B Y F hyp

theorem OriginalStatements.thm_9_1 : EH graphE ∧ EH bird ∧ EH sixPath :=
  _root_.SixVertexEH.thm_9_1

theorem OriginalStatements.thm_10_1 : EH graphF :=
  _root_.SixVertexEH.thm_10_1

theorem OriginalStatements.lem_10_2 :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Avoids G graphF → ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    (∃ k : ℕ, (T : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (16 * T))) ∨
    ∃ S : Finset (Fin T), (T : ℝ) ^ ((1 : ℝ) / 4) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, Gᶜ.Adj (e i) (e j) → Anticomplete Gᶜ (B i) (B j) :=
  _root_.SixVertexEH.lem_10_2

theorem OriginalStatements.lem_10_3 [Fintype V] [Fintype I] (G : SimpleGraph V) (T : ℕ) (w : ℝ)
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
  _root_.SixVertexEH.lem_10_3 G T w B e r ι C X f hyp

theorem OriginalStatements.lem_10_4 : ∃ T₀, CombPurity graphF (1 / 16) 4 T₀ :=
  _root_.SixVertexEH.lem_10_4

theorem OriginalStatements.lem_10_5 [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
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
  _root_.SixVertexEH.lem_10_5 F H p x₀ K δ q T₀ hyp

theorem OriginalStatements.thm_11_1 : EH net :=
  _root_.SixVertexEH.thm_11_1

theorem OriginalStatements.lem_11_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X Y : Finset V)
    (hyp : TraceSetting G net R P e r ∧
      X ⊆ R ∧
      Y ⊆ P ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, G.Adj a x → G.Adj b y →
      ¬ G.Adj a y → ¬ G.Adj b x → (G.Adj a b ↔ G.Adj x y))) :
    (traces G X Y).card ≤ (P.card + 1) * primeLoss G R P * max 3 P.card :=
  _root_.SixVertexEH.lem_11_2 G R P e r X Y hyp

end

-- SixVertexEH/Main.lean
section
open SimpleGraph


theorem OriginalStatements.thm_1_1 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : Fintype.card V = 6) :
    EH H ↔ (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA)) :=
  _root_.SixVertexEH.thm_1_1 H hn

end

-- SixVertexEH/Obstructions.lean
section
open SimpleGraph Filter
variable {V L : Type}

theorem OriginalStatements.thm_17_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      ¬ Rotation G ∧ Avoids G graphA ∧ (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
      G.indepNum ≤ K ∧ (G.cliqueNum : ℝ) < (n : ℝ) ^ ε :=
  _root_.SixVertexEH.thm_17_1 ε hε

theorem OriginalStatements.lem_17_2 [Fintype V] [PartialOrder L] (F : SimpleGraph V)
    (f : Labelling F L) (h : ThreeRules f) :
    ¬ Rotation Fᶜ ∧ ∀ l : ℕ, 6 ≤ l → Avoids Fᶜ (cycleGraph l) :=
  _root_.SixVertexEH.lem_17_2 F f h

theorem OriginalStatements.lem_17_3 :
    AdmitsThree graphA ∧ AdmitsThree graphAᶜ ∧
      ¬ ∃ (L : Type) (_ : PartialOrder L) (f : Labelling graphAᶜ L), ThreeRules f ∧ RuleD f :=
  _root_.SixVertexEH.lem_17_3

end

-- SixVertexEH/Ramsey.lean
section
open SimpleGraph Filter


theorem OriginalStatements.lem_20_1 (s : Scale) (H : Hierarchy s)
    (hyp : s.Valid ∧
      H.Valid ∧
      Recovery H) :
    ∀ᶠ r : ℕ in atTop, ∀ D : WordData s H r, D.Valid → ShortLists D →
    ∀ F : SimpleGraph (s.Word r), D.Realizes F →
    ∀ W : Finset (s.Word r), s.fill r ^ (s.rows - 2 * s.power) ≤ W.card →
    ∃ v ∈ W, sz W / (s.fill r : ℝ) ^ (3 * s.height) ≤ (degIn F v W : ℝ) :=
  _root_.SixVertexEH.lem_20_1 s H hyp

theorem OriginalStatements.prop_20_2 (g : ℕ) (hg : 200 ≤ g) :
    let R := 5 * g
    let h : ℕ := 100 ^ (R + 1)
    let a := g * h
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ (r ^ b) ^ a →
    ∃ G : SimpleGraph (Fin n), ¬ Rotation G ∧ Avoids G graphA ∧
      (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
      G.indepNum ≤ 2 ^ R ∧ G.cliqueNum < 3 * (r ^ b) ^ (3 * h + 1) :=
  _root_.SixVertexEH.prop_20_2 g hg

theorem OriginalStatements.thm_20_3 (s : ℕ) (hs : 2 ^ 1001 ≤ s) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (t : ℝ) ^ (Real.logb 2 (s : ℝ) / 16) ≤ (n : ℝ) ∧
      G.indepNum < s ∧ G.cliqueNum < t ∧ ¬ Rotation G ∧ Avoids G graphA ∧
      ∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l) :=
  _root_.SixVertexEH.thm_20_3 s hs

theorem OriginalStatements.prop_20_4 (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, ∀ (H : SimpleGraph (Fin r)) (s t : ℕ), 2 ≤ s → 2 ≤ t →
    ∃ n : ℕ, IsGreatest (admOrders H s t) n ∧
      Real.logb 2 (n : ℝ) ≤ C * Real.logb 2 (s : ℝ) * Real.logb 2 (t : ℝ) :=
  _root_.SixVertexEH.prop_20_4 r hr

end

-- SixVertexEH/Reduction.lean
section
open SimpleGraph
variable {U V W : Type}

theorem OriginalStatements.thm_2_1 [Fintype U] [Fintype V] [Fintype W] (A : SimpleGraph U) (B : SimpleGraph V)
    (p : U) (K : SimpleGraph W)
    (hyp : EH A ∧
      EH B ∧
      Substitution A B p K) : EH K :=
  _root_.SixVertexEH.thm_2_1 A B p K hyp

theorem OriginalStatements.lem_2_2 [Fintype V] (G : SimpleGraph V)
    (hyp : 2 ≤ Fintype.card V ∧
      Avoids G (pathGraph 4)) :
    (¬ G.Connected ∨ ¬ Gᶜ.Connected) ∧
    Fintype.card V ≤ G.indepNum * G.cliqueNum ∧
    G.indepNum * G.cliqueNum ≤ homNum G ^ 2 :=
  _root_.SixVertexEH.lem_2_2 G hyp

theorem OriginalStatements.bull_eh : EH bull :=
  _root_.SixVertexEH.bull_eh

theorem OriginalStatements.pentagon_eh : EH (cycleGraph 5) :=
  _root_.SixVertexEH.pentagon_eh

theorem OriginalStatements.pathFive_eh : EH (pathGraph 5) :=
  _root_.SixVertexEH.pathFive_eh

theorem OriginalStatements.thm_2_3 [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 5) : EH G :=
  _root_.SixVertexEH.thm_2_3 G hn

theorem OriginalStatements.primeSixCases (G : SimpleGraph (Fin 6)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [graphN, graphJ, graphE, bird, graphF, sixPath, net, sixCycle, squareLeaves,
      pentagonLeaf, houseLeaf, domino, graphA], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) :=
  _root_.SixVertexEH.primeSixCases G hp

end

-- SixVertexEH/Sampling.lean
section
open SimpleGraph
open scoped Classical
variable {U V W : Type}

theorem OriginalStatements.lem_3_1 [Fintype U] (H : SimpleGraph U) (x : ℝ) (hx : 0 < x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
      Avoids G H → RestrictionIn G Finset.univ x (μ * n) :=
  _root_.SixVertexEH.lem_3_1 H x hx

theorem OriginalStatements.lem_3_2 [Fintype U] (H : SimpleGraph U) (B x₀ : ℝ)
    (hyp : 1 ≤ B ∧
      0 < x₀ ∧
      (∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ n : ℕ, x ^ (-B) ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), Avoids G H → Restricted G x Finset.univ →
        RestrictionIn G Finset.univ (x ^ 2) (x ^ B * n) ∨
        ∃ k : ℕ, x ^ (-(1:ℝ) / 2) ≤ (k : ℝ) ∧
          HomogeneousBlockade G Finset.univ k ((n : ℝ) / (k : ℝ) ^ (2 * B)))) : EH H :=
  _root_.SixVertexEH.lem_3_2 H B x₀ hyp

theorem OriginalStatements.lem_3_3 [Fintype U] (H : SimpleGraph U) (b D : ℝ)
    (hyp : 4 ≤ b ∧
      4 ≤ D ∧
      (∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
      ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      ∀ S : SimpleGraph (Fin n), (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
        RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
        (∃ k : ℕ, 1 / y ≤ (k : ℝ) ∧ HomogeneousBlockade G Finset.univ k (y ^ D * n)) ∨
        LargePair S Finset.univ (y ^ D * n) ((1 - b * y) * n))) : EH H :=
  _root_.SixVertexEH.lem_3_3 H b D hyp

theorem OriginalStatements.lem_3_4 (v : ℝ)
    (hyp : 0 < v ∧
      v ≤ 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)),
      Z.Nonempty → ¬ RestrictionIn G Z ((m : ℝ) ^ (-v / 2)) (sz Z / (m : ℝ) ^ 2) →
      2 * hitCount G Z m ⌊(m : ℝ) ^ v⌋₊ < Z.card ^ m :=
  _root_.SixVertexEH.lem_3_4 v hyp

theorem OriginalStatements.lem_3_5 [Fintype U] (F : SimpleGraph U)
    (hyp : EH F ∧
      2 ≤ Fintype.card U) :
    ∃ b : ℝ, Viral F b :=
  _root_.SixVertexEH.lem_3_5 F hyp

theorem OriginalStatements.lem_3_6 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (b : ℝ)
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
  _root_.SixVertexEH.lem_3_6 F H p b y n G hyp

end

-- SixVertexEH/Transfer.lean
section
open SimpleGraph
open scoped Classical
variable {U V W : Type}

theorem OriginalStatements.thm_4_1 [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
    (H : SimpleGraph V) (p : U) (D x₀ : ℝ) (K : SimpleGraph W)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      EH K ∧
      TraceCondition H D ∧
      MixingCondition H K x₀) : EH H :=
  _root_.SixVertexEH.thm_4_1 F H p D x₀ K hyp

theorem OriginalStatements.lem_4_2 [Fintype V] (H : SimpleGraph V) (D : ℝ) (ha : TraceCondition H D) :
    let u := 1 / (8 * D)
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ T : ℕ, 2 ≤ T → ∀ (w : ℕ) (B : Fin T → Finset (Fin n)) (e : Fin T → Fin n) (r : Fin n),
    RootedComb Gᶜ Finset.univ B e r w → (∀ i, (B i).card = w) →
    RestrictionIn G Finset.univ ((m : ℝ) ^ (-u / 2)) ((w : ℝ) / (2 * (m : ℝ) ^ 2)) ∨
    ∃ (s : ℕ) (C : Fin T → Finset (Fin n)), (w : ℝ) / (8 * (m : ℝ) ^ 2) ≤ (s : ℝ) ∧
      (∀ i, C i ⊆ B i ∧ (C i).card = s) ∧
      Pairwise (fun i j => density G (C i) (C j) ≤ 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ∨
        1 - 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ≤ density G (C i) (C j)) :=
  _root_.SixVertexEH.lem_4_2 H D ha

theorem OriginalStatements.lem_4_3 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (q ξ : ℝ)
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
  _root_.SixVertexEH.lem_4_3 G R P q ξ hyp

theorem OriginalStatements.lem_4_4 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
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
  _root_.SixVertexEH.lem_4_4 F H p D hyp

theorem OriginalStatements.lem_4_5 (x y : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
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
  _root_.SixVertexEH.lem_4_5 x y n J hyp

theorem OriginalStatements.lem_4_6 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      TraceCondition H D) :
    ∃ d x₀ : ℝ, 8 ≤ d ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∀ n : ℕ, x ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      RestrictionIn G Finset.univ x (x ^ d * n) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
        LayoutIn Gᶜ Finset.univ k ((n : ℝ) / (k : ℝ) ^ d) x :=
  _root_.SixVertexEH.lem_4_6 F H p D hyp

theorem OriginalStatements.lem_4_7 (d ε : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 1 ≤ d ∧
      0 < ε ∧
      ε < 1 / 2 ∧
      ε ^ (-10 * d ^ 2) ≤ (n : ℝ) ∧
      (∀ X : Finset (Fin n), ε ^ d * n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧
        ∃ l : ℕ, k ≤ l ∧ LayoutIn J X l (sz X / (k : ℝ) ^ d) (ε ^ (5 * d)))) :
    ∃ k : ℕ, 1 / ε ≤ (k : ℝ) ∧
      LayoutIn J Finset.univ k (ε ^ (10 * d ^ 2) * n) (ε ^ d) :=
  _root_.SixVertexEH.lem_4_7 d ε n J hyp

end

-- SixVertexEH/Words.lean
section
open SimpleGraph Filter
open scoped Classical


theorem OriginalStatements.prop_18_1 (s : Scale) (H : Hierarchy s) (r : ℕ) (D : WordData s H r)
    (F : SimpleGraph (s.Word r))
    (hyp : s.Valid ∧
      H.Valid ∧
      s.expn < r ∧
      D.Valid ∧
      D.Realizes F) :
    ∃ X : Finset (s.Word r), s.fill r ^ (s.rows - 1) ≤ X.card ∧
    (subgraphOn F X).cliqueNum ≤ 2 ^ s.levels ∧
    (∃ f : Labelling (subgraphOn F X) H.Label, ThreeRules f ∧ RuleD f ∧
      ∀ x y h P L, D.Edge P L x.val y.val → (f.val x y h).val = (P, L.biUnion id)) ∧
    ∀ Y ⊆ X, let G := (subgraphOn F Y)ᶜ
             ¬ Rotation G ∧ Avoids G graphA ∧ (∀ l, 6 ≤ l → Avoids G (cycleGraph l)) ∧
               G.indepNum ≤ 2 ^ s.levels :=
  _root_.SixVertexEH.prop_18_1 s H r D F hyp

theorem OriginalStatements.wordChoices (g : ℕ) (hg : 200 ≤ g) :
    ∃ s : Scale, s.g = g ∧ s.Valid ∧ ∃ H : Hierarchy s, H.Valid ∧ Recovery H ∧
    ∀ᶠ r : ℕ in atTop, ∃ D : WordData s H r, D.Valid ∧ ShortLists D ∧
      ∃ F : SimpleGraph (s.Word r), D.Realizes F :=
  _root_.SixVertexEH.wordChoices g hg

end

end SixVertexEH
