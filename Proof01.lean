import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import ProofCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Restriction, iteration and sampling
All block lengths are integral. For uniform sampling with replacement we count the
successful maps out of Fin m, with no injectivity restriction on the draws.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}

/-- A restricted subset of X meeting a real size threshold. -/
def RestrictionIn (G : SimpleGraph V) (X : Finset V) (x w : ℝ) : Prop :=
  ∃ Y ⊆ X, w ≤ sz Y ∧ Restricted G x Y

/-- A complete or anticomplete blockade of actual length k. -/
def HomogeneousBlockade (G : SimpleGraph V) (X : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧ HomBlocks G B

/-- Disjoint anticomplete sets of sizes bounded below by a and b. -/
def LargePair (G : SimpleGraph V) (X : Finset V) (a b : ℝ) : Prop :=
  ∃ Y Z : Finset V, Y ⊆ X ∧ Z ⊆ X ∧ Disjoint Y Z ∧
    a ≤ sz Y ∧ b ≤ sz Z ∧ Anticomplete G Y Z

namespace Fixed

/-- The discarded choices when a future candidate set must retain at least 1/D
of its current size. -/
def bad (G : SimpleGraph V) (X Y : Finset V) (D : ℕ) : Finset V :=
  X.filter fun v => D * degIn G v Y < Y.card

/-- A large set of discarded choices and its associated candidate set. -/
def Failure (G : SimpleGraph V) (X : Finset V) (D L : ℕ) : Prop :=
  ∃ Y ⊆ X, L ≤ Y.card ∧ L ≤ (bad G X Y D).card

/-- The graph whose edges realize the required relation. Both choices are
loopless, so selecting an edge also prevents reuse of the earlier vertex. -/
def orient (H : SimpleGraph U) (G : SimpleGraph V) (i j : U) : SimpleGraph V :=
  if H.Adj i j then G else Gᶜ

theorem orient_spec {H : SimpleGraph U} {G : SimpleGraph V} {i j : U} {x y : V}
    (h : (orient H G i j).Adj x y) : x ≠ y ∧ (G.Adj x y ↔ H.Adj i j) := by
  refine ⟨h.ne,?_⟩
  unfold orient at h
  split at h
  · exact iff_of_true h (by assumption)
  · exact iff_of_false ((G.compl_adj _ _).mp h).2 (by assumption)

/-- Choose an image for i that leaves all later candidate sets large enough. -/
theorem chooseNext (H : SimpleGraph U) (G : SimpleGraph V) (X : Finset V) (D L : ℕ)
    (hf : ¬ Failure G X D L) (hf' : ¬ Failure Gᶜ X D L)
    (i : U) (S : Finset U) (C : U → Finset V)
    (hsize : S.card * L < (C i).card) (hi : C i ⊆ X)
    (hs : ∀ j ∈ S, C j ⊆ X ∧ L ≤ (C j).card) :
    ∃ x ∈ C i, ∀ j ∈ S, (C j).card ≤ D * degIn (orient H G i j) x (C j) := by
  let B := fun j => bad (orient H G i j) X (C j) D
  have hB : (S.biUnion B).card ≤ S.card * L := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ S, L := by
        apply Finset.sum_le_sum
        intro j hj
        have hn : ¬ Failure (orient H G i j) X D L := by
          unfold orient
          split <;> assumption
        exact le_of_not_ge (fun h => hn ⟨_,(hs j hj).1,(hs j hj).2,h⟩)
      _ = _ := by simp
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (show ¬ C i ⊆ S.biUnion B from
    fun h => (hB.trans_lt hsize).not_ge (Finset.card_le_card h))
  refine ⟨x,hx,fun j hj => le_of_not_gt ?_⟩
  intro h
  exact hx' (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hi hx,h⟩⟩)

/-- If neither orientation has a sparse pair, the vertex-by-vertex embedding succeeds. -/
theorem place [Nonempty V] (H : SimpleGraph U) (G : SimpleGraph V) (X : Finset V)
    (D L R : ℕ) (hd : 1 ≤ D) (hf : ¬ Failure G X D L) (hf' : ¬ Failure Gᶜ X D L)
    (S : Finset U) (C : U → Finset V) (hr : S.card * L < R)
    (hs : ∀ j ∈ S, C j ⊆ X ∧ D ^ S.card * R ≤ (C j).card) :
    ∃ f : U → V, (∀ j ∈ S, f j ∈ C j) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ H.Adj i j) := by
  induction S using Finset.induction_on generalizing C with
  | empty => exact ⟨fun _ => Classical.arbitrary _,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hr hs
    have hR : R ≤ D ^ (S.card+1) * R := Nat.le_mul_of_pos_left _ (pow_pos hd _)
    have hr' : S.card * L < R := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hr
    have hL : L ≤ R := by rw [Nat.succ_mul] at hr; omega
    obtain ⟨x,hx,ht⟩ := chooseNext H G X D L hf hf' i S C
      (hr'.trans_le (hR.trans (hs i (by simp)).2)) (hs i (by simp)).1
      (fun j hj => ⟨(hs j (Finset.mem_insert_of_mem hj)).1,
        hL.trans (hR.trans (hs j (Finset.mem_insert_of_mem hj)).2)⟩)
    let C' := fun j => trace (orient H G i j) x (C j)
    have hs' : ∀ j ∈ S, C' j ⊆ X ∧ D ^ S.card * R ≤ (C' j).card := by
      intro j hj
      obtain ⟨hsub,hn⟩ := hs j (Finset.mem_insert_of_mem hj)
      refine ⟨(Finset.filter_subset _ _).trans hsub,?_⟩
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← mul_assoc, ← pow_succ']
      exact hn.trans (ht j hj)
    obtain ⟨f,hfmem,hfadj⟩ := ih C' hr' hs'
    let g := Function.update f i x
    have gi : g i = x := Function.update_self ..
    have gj (j) (hj : j ∈ S) : g j = f j :=
      Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
    have hadj (j) (hj : j ∈ S) :
        g i ≠ g j ∧ (G.Adj (g i) (g j) ↔ H.Adj i j) := by
      rw [gi,gj j hj]
      exact orient_spec (Finset.mem_filter.mp (hfmem j hj)).2
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rwa [gi]
      · rw [gj j h]; exact (Finset.mem_filter.mp (hfmem j h)).1
    · intro a ha0 b hb0 hab
      rcases Finset.mem_insert.mp ha0 with rfl|ha <;> rcases Finset.mem_insert.mp hb0 with rfl|hb
      · exact (hab rfl).elim
      · exact hadj b hb
      · rw [G.adj_comm,H.adj_comm]
        exact ⟨(hadj a ha).1.symm,(hadj a ha).2⟩
      · rw [gj a ha,gj b hb]; exact hfadj _ ha _ hb hab

/-- A forbidden graph forces a large set of bad choices in one orientation. -/
theorem sparsePair [Fintype U] [Nonempty V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hg : Avoids G H) (X : Finset V) (D L : ℕ) (hd : 1 ≤ D) (hl : 1 ≤ L)
    (hs : D ^ Fintype.card U * ((Fintype.card U + 1) * L) ≤ X.card) :
    Failure G X D L ∨ Failure Gᶜ X D L := by
  by_contra! hf
  obtain ⟨f,_,h⟩ := place H G X D L ((Fintype.card U + 1) * L) hd hf.1 hf.2
    Finset.univ (fun _ => X) (by rw [Finset.card_univ,Nat.succ_mul]; omega)
      (by intro j _; rw [Finset.card_univ]; exact ⟨Finset.Subset.refl _,hs⟩)
  apply hg
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j he
    by_contra hn
    exact (h _ (Finset.mem_univ _) _ (Finset.mem_univ _) hn).1 he
  · intro i j
    change G.Adj (f i) (f j) ↔ H.Adj i j
    by_cases he : i = j
    · subst j; simp
    exact (h _ (Finset.mem_univ _) _ (Finset.mem_univ _) he).2

/-- Sum of degrees into Y, counting each ordered edge once. -/
def mass (G : SimpleGraph V) (X Y : Finset V) : ℕ := ∑ x ∈ X, degIn G x Y

theorem massSwap (G : SimpleGraph V) (X Y : Finset V) : mass G X Y = mass G Y X := by
  simp only [mass, degIn, trace, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j _ => by rw [G.adj_comm]))

theorem massAdd (G : SimpleGraph V) {X Y : Finset V} (hd : Disjoint X Y) (Z : Finset V) :
    mass G (X ∪ Y) Z = mass G X Z + mass G Y Z :=
  Finset.sum_union hd

theorem squareAdd (G : SimpleGraph V) {X Y : Finset V} (hd : Disjoint X Y) :
    mass G (X ∪ Y) (X ∪ Y) = mass G X X + mass G Y Y + 2 * mass G Y X := by
  rw [massAdd G hd, massSwap G X (X ∪ Y), massSwap G Y (X ∪ Y), massAdd G hd,
    massAdd G hd, massSwap G X Y]
  omega

theorem massBound (G : SimpleGraph V) (X : Finset V) : mass G X X ≤ X.card ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ X, X.card := Finset.sum_le_sum fun _ _ =>
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp [sq]

theorem massMono {G : SimpleGraph V} {X Y : Finset V} (hs : X ⊆ Y) (Z : Finset V) :
    mass G X Z ≤ mass G Y Z :=
  Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; omega)

theorem heavy {G : SimpleGraph V} {X Y : Finset V} (a b : ℕ) :
    (Y.filter (fun y => b < a * degIn G y X)).card * b ≤ a * mass G Y X := by
  let Z := Y.filter (fun y => b < a * degIn G y X)
  calc
    _ = ∑ _i ∈ Z, b := by simp [Z]
    _ ≤ ∑ i ∈ Z, a * degIn G i X := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
    _ = a * mass G Z X := by rw [mass,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (massMono (Finset.filter_subset _ _) X)

/-- The union of a blocks of size m, retaining just its size and edge budget. -/
def Budget (G : SimpleGraph V) (X : Finset V) (a m : ℕ) : Prop :=
  ∃ T ⊆ X, T.card = a * m ∧ mass G T T ≤ 2 * a * m ^ 2

theorem grow {G : SimpleGraph V} {X Y : Finset V} {a m k : ℕ}
    (hm : 0 < m) (ha : a < k) (hy : Y ⊆ X) (hn : 4 * k * m ≤ Y.card)
    (ht : Budget G (bad G X Y (4*k)) a m) : Budget G X (a+1) m := by
  obtain ⟨T,ht,hT,hb⟩ := ht
  have hs : T ⊆ X := ht.trans (Finset.filter_subset _ _)
  have he : 4*k * mass G Y T ≤ k*m * Y.card := by
    rw [massSwap,mass,Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ T, Y.card := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (ht hx)).2.le
      _ = a*m * Y.card := by simp [hT]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m ha.le)
  let B := Y.filter (fun y => m < 2 * degIn G y T)
  have hB : 2 * B.card ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k*m from Nat.mul_pos (by omega) hm)
    calc
      _ = (2*k) * (B.card * m) := by ring
      _ ≤ (2*k) * (2 * mass G Y T) := Nat.mul_le_mul_left _ (heavy 2 m)
      _ = 4*k * mass G Y T := by ring
      _ ≤ _ := he
  have hY : m ≤ (Y \ (T ∪ B)).card := by
    have hd := Finset.card_union_le T B
    have h' := Finset.le_card_sdiff (s := T ∪ B) (t := Y)
    have h₁ := Nat.mul_le_mul_right m ha.le
    have h₂ := Nat.mul_le_mul_right m (show 1 ≤ k by omega)
    rw [mul_assoc] at hn
    omega
  obtain ⟨Z,hZ,hz⟩ := Finset.exists_subset_card_eq hY
  have hd : Disjoint T Z := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzt hzz
    exact (Finset.mem_sdiff.mp (hZ hzz)).2 (Finset.mem_union_left _ hzt)
  have hz' : 2 * mass G Z T ≤ m ^ 2 := by
    rw [mass,Finset.mul_sum]
    calc
      _ ≤ ∑ _z ∈ Z, m := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hy',hn'⟩ := Finset.mem_sdiff.mp (hZ hz)
        exact le_of_not_gt fun h => hn' (Finset.mem_union_right _
          (show z ∈ B from Finset.mem_filter.mpr ⟨hy',h⟩))
      _ = _ := by simp [hz,sq]
  refine ⟨T ∪ Z,Finset.union_subset hs (hZ.trans (Finset.sdiff_subset.trans hy)),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd,hT,hz,Nat.succ_mul]
  · have hz'' := massBound G Z
    rw [hz] at hz''
    rw [squareAdd G hd]
    nlinarith

/-- At each stage, enough room for a further embedding attempt inside the bad rows. -/
theorem budgets [Fintype U] [Nonempty V] {H : SimpleGraph U} {G : SimpleGraph V}
    (hg : Avoids G H) (k m : ℕ) (hk : 1 ≤ k) (hm : 0 < m)
    (t a b : ℕ) (hab : a+b ≤ t) (ha : a ≤ k) (hb : b ≤ k) (X : Finset V)
    (hn : ((4*k) ^ Fintype.card U * (Fintype.card U + 1)) ^ t * (4*k) * m ≤ X.card) :
    Budget G X a m ∨ Budget Gᶜ X b m := by
  have zero (F : SimpleGraph V) (Y : Finset V) : Budget F Y 0 m :=
    ⟨∅, Finset.empty_subset _, by simp, by simp [mass]⟩
  induction t generalizing a b X with
  | zero => have : a = 0 := by omega
            subst a
            exact .inl (zero G X)
  | succ t ih =>
    cases a with
    | zero => exact .inl (zero G X)
    | succ a =>
      cases b with
      | zero => exact .inr (zero Gᶜ X)
      | succ b =>
        let r := Fintype.card U
        let L := ((4*k) ^ r * (r+1)) ^ t * (4*k) * m
        have hl : 4*k*m ≤ L := by
          have hp : 1 ≤ ((4*k) ^ r * (r+1)) ^ t := by change 0 < _; positivity
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp)
        have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
        have hn' : (4*k) ^ r * ((r+1)*L) ≤ X.card := by
          rw [pow_succ'] at hn
          simpa only [L,r,mul_assoc] using hn
        rcases sparsePair hg X (4*k) L (by omega) hL hn' with h|h
        · obtain ⟨Y,hy,hY,hB⟩ := h
          rcases ih a (b+1) (by omega) (by omega) hb _ hB with ht|ht
          · exact .inl (grow hm ha hy (hl.trans hY) ht)
          · obtain ⟨T,hs,ht',he⟩ := ht
            exact .inr ⟨T,hs.trans (Finset.filter_subset _ _),ht',he⟩
        · obtain ⟨Y,hy,hY,hB⟩ := h
          rcases ih (a+1) b (by omega) ha (by omega) _ hB with ht|ht
          · obtain ⟨T,hs,ht',he⟩ := ht
            exact .inl ⟨T,hs.trans (Finset.filter_subset _ _),ht',he⟩
          · exact .inr (grow hm hb hy (hl.trans hY) ht)

/-- Trimming the vertices of degree greater than 4m retains at least half
the chosen vertices. -/
theorem trim {G : SimpleGraph V} {X : Finset V} {k m : ℕ} {x : ℝ}
    (hk : 2 ≤ k) (hm : 0 < m) (hx : 8 ≤ x * k) (h : Budget G X k m) :
    ∃ Y ⊆ X, m ≤ Y.card ∧ Sparse G x Y := by
  obtain ⟨T,ht,hT,hb⟩ := h
  let B := T.filter (fun y => 4*m < 1 * degIn G y T)
  have he : B.card * (4*m) ≤ 1 * mass G T T := heavy 1 (4*m)
  have hB : 2 * B.card ≤ k*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*m by positivity)
    nlinarith
  let Y := T \ B
  have hy : k*m ≤ 2*Y.card := by
    have := Finset.le_card_sdiff B T
    dsimp [Y]
    omega
  have hk' := Nat.mul_le_mul_right m hk
  refine ⟨Y,Finset.sdiff_subset.trans ht,by omega,?_⟩
  intro v hv
  obtain ⟨hv',hn⟩ := Finset.mem_sdiff.mp hv
  have hd : degIn G v T ≤ 4*m :=
    le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hv',by simpa⟩))
  have hdeg : degIn G v Y ≤ degIn G v T :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ x * (k:ℝ))
    (by positivity)
  have h₁ : (k:ℝ)*m ≤ 2*(Y.card:ℝ) := by exact_mod_cast hy
  have h₂ : (degIn G v Y : ℝ) ≤ 4*m := by exact_mod_cast hdeg.trans hd
  unfold sz
  nlinarith [mul_le_mul_of_nonneg_left h₁ hx',mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) m)]

end Fixed

/-- Lemma 3.1. Fixed-parameter restriction for induced-H-free hosts. -/
theorem lem_3_1 [Fintype U] (H : SimpleGraph U) (x : ℝ) (hx : 0 < x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
      Avoids G H → RestrictionIn G Finset.univ x (μ * n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (8/x) (2:ℝ))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  have hk' : 2 ≤ k := by exact_mod_cast h₂.le
  have h₃ : 8 ≤ x * k := by rw [mul_comm]; exact ((div_lt_iff₀ hx).mp h₁).le
  let C := ((4*k) ^ Fintype.card U * (Fintype.card U + 1)) ^ (k+k) * (4*k)
  have hc : 0 < C := by dsimp [C]; positivity
  have hc' : (0:ℝ) < 2*C := by positivity
  refine ⟨1/(2*C),by positivity,?_⟩
  intro n hn G hg
  have hd (Y : Finset (Fin n)) (hy : n ≤ 2*C*Y.card) : 1/(2*(C:ℝ))*n ≤ sz Y := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hc',mul_comm (sz Y)]
    unfold sz
    exact_mod_cast hy
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases hl : C ≤ n
  · let m := n / C
    have hm : 0 < m := Nat.div_pos hl hc
    have hmn : C*m ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa [m,mul_comm] using Nat.div_mul_le_self n C
    have hu : n ≤ 2*C*m := by
      have ht : n < (m+1)*C := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self m)
      nlinarith [Nat.mul_le_mul_right C (show 1 ≤ m from hm)]
    rcases Fixed.budgets hg k m (by omega) hm (k+k) k k le_rfl le_rfl le_rfl _ hmn with h|h
    · obtain ⟨Y,hy,hY,hs⟩ := Fixed.trim hk' hm h₃ h
      exact ⟨Y,hy,hd Y (hu.trans (Nat.mul_le_mul_left _ hY)),.inl hs⟩
    · obtain ⟨Y,hy,hY,hs⟩ := Fixed.trim hk' hm h₃ h
      exact ⟨Y,hy,hd Y (hu.trans (Nat.mul_le_mul_left _ hY)),.inr hs⟩
  · let v : Fin n := ⟨0,hn⟩
    refine ⟨{v},Finset.subset_univ _,hd _ (by rw [Finset.card_singleton]; omega),Or.inl ?_⟩
    simpa [Sparse,degIn,trace,sz,Finset.filter_singleton] using hx.le

end SixVertexEH

namespace SixVertexEH.Bootstrap
variable {V W U : Type}

/-- Product of the two homogeneous parameters. -/
def prodNum (G : SimpleGraph V) : ℕ := G.indepNum * G.cliqueNum

theorem prodCompl (G : SimpleGraph V) : prodNum Gᶜ = prodNum G := by
  simp [prodNum,mul_comm]

theorem prodPos [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 < prodNum G := by
  have h := Gᶜ.cliqueNum_ne_zero_of_finite
  rw [cliqueNum_compl] at h
  exact Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)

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

theorem prodMono [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W} (f : G ↪g K) :
    prodNum G ≤ prodNum K := by
  have hi := cliqueNum_le_embedding (Embedding.complEquiv f)
  rw [cliqueNum_compl,cliqueNum_compl] at hi
  exact Nat.mul_le_mul hi (cliqueNum_le_embedding f)

theorem prodTwo [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    2 ≤ prodNum G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ : Finset V).card by simpa)
  have aux (H : SimpleGraph V) (h : H.Adj i j) : 2 ≤ prodNum H := by
    have ht : H.IsClique (↑({i,j} : Finset V) : Set V) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      exact fun _ => h
    have hp := Hᶜ.cliqueNum_ne_zero_of_finite
    rw [cliqueNum_compl] at hp
    exact (show 2 ≤ H.cliqueNum by simpa [hij] using ht.card_le_cliqueNum).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp))
  by_cases h : G.Adj i j
  · exact aux G h
  · rw [← prodCompl]
    exact aux Gᶜ ((G.compl_adj i j).mpr ⟨hij,h⟩)

/-- A maximum independent set dominates the host. -/
theorem domination [Fintype V] (G : SimpleGraph V) (x : ℝ) 
    (hs : Sparse G x Finset.univ) :
    (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) * (1 + x * Fintype.card V) := by
  classical
  obtain ⟨D,hD⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hc : D.card = G.indepNum := by simpa using hD.card_eq
  let N := fun v => insert v (trace G v Finset.univ)
  have hcover : (Finset.univ : Finset V) ⊆ D.biUnion N := by
    intro v _
    by_contra hn
    have h : ∀ w ∈ D, v ∉ N w := fun w hw hm => hn (Finset.mem_biUnion.mpr ⟨w,hw,hm⟩)
    have hv : v ∉ D := fun hv => h v hv (Finset.mem_insert_self ..)
    have him : Gᶜ.IsClique (↑(insert v D) : Set V) := by
      rw [Finset.coe_insert]
      apply hD.isClique.insert
      intro w hw hne
      exact (G.compl_adj v w).mpr ⟨hne, fun he => h w hw
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩))⟩
    have hh := him.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hv,hD.card_eq] at hh
    omega
  have bound := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at bound
  calc
    _ ≤ ∑ v ∈ D, ((N v).card : ℝ) := by exact_mod_cast bound
    _ ≤ ∑ _v ∈ D, (1 + x * (Fintype.card V:ℝ)) := by
      apply Finset.sum_le_sum
      intro v _
      have hh := hs v (Finset.mem_univ _)
      rw [sz,Finset.card_univ] at hh
      have ht : (N v).card ≤ degIn G v Finset.univ + 1 := Finset.card_insert_le ..
      have ht' : ((N v).card:ℝ) ≤ (degIn G v Finset.univ:ℝ) + 1 := by exact_mod_cast ht
      linarith
    _ = _ := by simp [hc,mul_add]

theorem sparseBound [Fintype V] [Nonempty V] (G : SimpleGraph V) (x : ℝ) (hx : 0 < x)
    (hs : Sparse G x Finset.univ) :
    (Fintype.card V : ℝ) ≤ (prodNum G : ℝ) * (1 + x * Fintype.card V) := by
  have h : G.indepNum ≤ prodNum G := Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  exact (domination G x hs).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

/-- A restricted host of order at least twice its product cannot be too sparse. -/
theorem lower [Fintype V] [Nonempty V] {G : SimpleGraph V} {x : ℝ} {p : ℕ}
    (hx : 0 < x) (hs : Restricted G x Finset.univ) (hp : prodNum G ≤ p)
    (hn : 2 * p ≤ Fintype.card V) : 1 ≤ 2 * (p:ℝ) * x := by
  have h : (Fintype.card V : ℝ) ≤ (prodNum G : ℝ) * (1 + x * Fintype.card V) := by
    rcases hs with hs|hs
    · exact sparseBound G x hx hs
    · simpa only [prodCompl] using sparseBound Gᶜ x hx hs
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
  have hn' : 2*(p:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card V:ℝ) by positivity)
  linarith

/-- Reindex a vertex set on its cardinality, carrying the whole set along. -/
theorem realise (G : SimpleGraph V) (X : Finset V) :
    ∃ (K : SimpleGraph (Fin X.card)) (e : K ↪g G),
      Finset.univ.map e.toEmbedding = X := by
  let p : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let f : Fin X.card ↪ V := ⟨fun i => (p i).val, fun _ _ h => p.injective (Subtype.ext h)⟩
  refine ⟨G.comap f,⟨f,by intro i j; rfl⟩,?_⟩
  change Finset.univ.map f = X
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (p i).property
  · intro hx
    obtain ⟨i,hi⟩ := p.surjective ⟨x,hx⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

theorem degreeMap {K : SimpleGraph W} {G : SimpleGraph V} (e : K ↪g G) (i : W)
    (X : Finset W) : degIn G (e i) (X.map e.toEmbedding) = degIn K i X := by
  unfold degIn trace
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  exact Finset.filter_congr (fun j _ => e.map_adj_iff)

theorem pullSparse {K : SimpleGraph W} {G : SimpleGraph V} (e : K ↪g G) (X : Finset W)
    {x : ℝ} (hs : Sparse G x (X.map e.toEmbedding)) : Sparse K x X := by
  intro i hi
  have hh := hs (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  rwa [degreeMap,sz,Finset.card_map] at hh

theorem pullRestricted {K : SimpleGraph W} {G : SimpleGraph V} (e : K ↪g G) (X : Finset W)
    {x : ℝ} (hs : Restricted G x (X.map e.toEmbedding)) : Restricted K x X :=
  hs.imp (pullSparse e X) (pullSparse (Embedding.complEquiv e) X)

/-- Across pairwise complete blocks, maximum cliques can be united. -/
theorem joinCliques [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {W : Fin k → Type} {K : ∀ i, SimpleGraph (W i)} (e : ∀ i, K i ↪g G)
    (hc : ∀ i j, i ≠ j → ∀ a b, G.Adj (e i a) (e j b)) :
    ∑ i, (K i).cliqueNum ≤ G.cliqueNum := by
  choose C hC using fun i => (K i).exists_isNClique_cliqueNum
  let T := fun i => (C i).map (e i).toEmbedding
  have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hb
    exact (hc i j hij x y).ne hy.symm
  have ht : G.IsClique (↑(Finset.univ.biUnion T) : Set V) := by
    intro a ha b hb hab
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hj
    by_cases he : i = j
    · subst j
      exact (e i).map_adj_iff.mpr ((hC i).isClique hx hy (fun h => hab (congrArg _ h)))
    · exact hc i j he x y
  have h := ht.card_le_cliqueNum
  rw [Finset.card_biUnion hd] at h
  simpa only [T,Finset.card_map,fun i => (hC i).card_eq] using h

/-- In one block the product is at most 1/k of the ambient product. -/
theorem cheapBlock [Fintype V] {k : ℕ} (hk : 0 < k) {G : SimpleGraph V}
    {W : Fin k → Type} {K : ∀ i, SimpleGraph (W i)} (e : ∀ i, K i ↪g G)
    (hc : ∀ i j, i ≠ j → ∀ a b, G.Adj (e i a) (e j b)) :
    ∃ i, k * prodNum (K i) ≤ prodNum G := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => (K i).cliqueNum) Finset.univ_nonempty
  have hcl : k * (K i).cliqueNum ≤ G.cliqueNum := by
    refine le_trans ?_ (joinCliques e hc)
    simpa using Finset.sum_le_sum hi
  have hin := cliqueNum_le_embedding (Embedding.complEquiv (e i))
  rw [cliqueNum_compl,cliqueNum_compl] at hin
  refine ⟨i,?_⟩
  unfold prodNum
  rw [mul_left_comm]
  exact Nat.mul_le_mul hin hcl

theorem blockProduct [Fintype V] {k : ℕ} (hk : 0 < k) {G : SimpleGraph V}
    {w : ℝ} (hb : HomogeneousBlockade G Finset.univ k w) :
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)), Nonempty (K ↪g G) ∧
      0 < m ∧ w ≤ (m:ℝ) ∧ k * prodNum K ≤ prodNum G := by
  obtain ⟨B,⟨hB,hd⟩,hc⟩ := hb
  choose K e he using fun i => realise G (B i)
  have hm (i) (a) : e i a ∈ B i := by
    exact (show Finset.univ.map (e i).toEmbedding ⊆ B i from (he i).le) (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have h : ∃ i, k * prodNum (K i) ≤ prodNum G := by
    rcases hc with hc|hc
    · exact cheapBlock hk e (fun i j hij a b => hc hij _ (hm i a) _ (hm j b))
    · have h' := cheapBlock hk (fun i => Embedding.complEquiv (e i))
        (fun i j hij a b => (G.compl_adj _ _).mpr
          ⟨fun eq => Finset.disjoint_left.mp (hd hij) (hm i a) (eq.symm ▸ hm j b),
            hc hij _ (hm i a) _ (hm j b)⟩)
      simpa only [prodCompl] using h'
  obtain ⟨i,hi⟩ := h
  exact ⟨_,K i,⟨e i⟩,Finset.card_pos.mpr (hB i).2.1,(hB i).2.2,hi⟩

/-- A uniform exponent that pays for squaring the density parameter. -/
def cost (a s : ℕ) := a * (2*s) + 2

theorem room {p n a s : ℕ} {x : ℝ} (hp : 2 ≤ p) (hx : 0 < x)
    (hlo : 1 ≤ (p:ℝ)^a * x) (hn : p ^ cost a s < n) :
    2*(p:ℝ) ≤ (x^2)^s * n := by
  have hn' : (p:ℝ) ^ cost a s ≤ n := by exact_mod_cast hn.le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (p:ℝ)^2 := by nlinarith
    _ ≤ ((p:ℝ)^a * x) ^ (2*s) * (p:ℝ)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hlo)
    _ = (x^2)^s * (p:ℝ) ^ cost a s := by
      rw [cost,pow_add,pow_mul (p:ℝ),mul_pow,pow_mul x]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn' (by positivity)

/-- The size loss on moving into a block is bounded by a power of its length. -/
theorem blockWidth {B x : ℝ} {s k n m r a : ℕ} (ha : 2 ≤ a)
    (hx : 0 < x) (hx' : x < 1) (hs : B ≤ (s:ℝ))
    (hm : x ^ s * n ≤ (m:ℝ)) (hk : x ^ (-(1:ℝ)/2) ≤ (k:ℝ))
    (hr : (m:ℝ) / (k:ℝ) ^ (2*B) ≤ (r:ℝ)) :
    1 < k ∧ n ≤ k ^ cost a s * r := by
  have hi : (1:ℝ) < (k:ℝ) := lt_of_lt_of_le
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx hx' (by norm_num)) hk
  have hki : 1 < k := by exact_mod_cast hi
  refine ⟨hki,?_⟩
  have hki' : 0 < (k:ℝ) := by linarith
  have hkx : 1 ≤ (k:ℝ)^2 * x := by
    rw [← div_le_iff₀ hx, one_div, ← Real.rpow_neg_one]
    calc
      _ = (x ^ (-(1:ℝ)/2)) ^ (2:ℕ) := by
        rw [← Real.rpow_mul_natCast hx.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hk _
  have hm' : (n:ℝ) ≤ (k:ℝ)^(2*s) * m := by
    calc
      _ ≤ ((k:ℝ)^2*x)^s * n := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hkx)
      _ = (k:ℝ)^(2*s) * (x^s * n) := by rw [mul_pow,pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hr' : (m:ℝ) ≤ (k:ℝ)^(2*s) * r := by
    rw [div_le_iff₀ (by positivity),mul_comm (r:ℝ)] at hr
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hi.le
    push_cast
    linarith
  have hc : 2*s+2*s ≤ cost a s := by
    unfold cost
    have := Nat.mul_le_mul_right (2*s) ha
    omega
  have hh : (n:ℝ) ≤ (k:ℝ) ^ cost a s * r := by
    refine hm'.trans ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans ?_)
    rw [← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi.le hc) (by positivity)
  exact_mod_cast hh

/-- Data retained while the restriction parameter is squared. -/
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) (x : ℝ) : Prop :=
  ∃ (m : ℕ) (K : SimpleGraph (Fin m)), Nonempty (K ↪g G) ∧ Restricted K x Finset.univ ∧
    x^s * n ≤ (m:ℝ) ∧ 2*prodNum G ≤ m

theorem makeGood {m n : ℕ} {G : SimpleGraph (Fin n)} {K : SimpleGraph (Fin m)}
    (e : K ↪g G) {s : ℕ} {x z : ℝ} (h : RestrictionIn K Finset.univ x z)
    (hw : x^s * n ≤ z) (hp : 2 * (prodNum G : ℝ) ≤ x^s * n) : Good G s x := by
  obtain ⟨Y,_,hY,hy⟩ := h
  obtain ⟨F,f,hf⟩ := realise K Y
  have hsz : x^s * n ≤ (Y.card:ℝ) := hw.trans hY
  refine ⟨_,F,⟨e.comp f⟩,pullRestricted f _ ?_,hsz,?_⟩
  · rw [hf]; exact hy
  · exact_mod_cast hp.trans hsz

theorem goodLower {n s : ℕ} {G : SimpleGraph (Fin n)} {x : ℝ} (hp : 2 ≤ prodNum G)
    (hx : 0 < x) (h : Good G s x) : 1 ≤ 2 * (prodNum G:ℝ) * x := by
  obtain ⟨m,K,⟨f⟩,hs,_,hm⟩ := h
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact lower hx hs (prodMono f) (by simpa using hm)

/-- The local dichotomy in Lemma 3.2. -/
def Step (H : SimpleGraph U) (B x₀ : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ n : ℕ, x ^ (-B) ≤ (n : ℝ) →
    ∀ G : SimpleGraph (Fin n), Avoids G H → Restricted G x Finset.univ →
      RestrictionIn G Finset.univ (x ^ 2) (x ^ B * n) ∨
      ∃ k : ℕ, x ^ (-(1:ℝ) / 2) ≤ (k : ℝ) ∧
        HomogeneousBlockade G Finset.univ k ((n : ℝ) / (k : ℝ) ^ (2 * B))

/-- In a counterexample minimal in the product, the blockade alternative
is impossible. A further squaring therefore always succeeds. -/
theorem advance {H : SimpleGraph U} {B x₀ x : ℝ} {s a n : ℕ}
    (hs : B ≤ s) (ha : 2 ≤ a) (hstep : Step H B x₀)
    (G : SimpleGraph (Fin n)) (hg : Avoids G H) (hp : 2 ≤ prodNum G)
    (hn : prodNum G ^ cost a s < n)
    (ih : ∀ {r : ℕ} (F : SimpleGraph (Fin r)), Avoids F H → prodNum F < prodNum G →
      r ≤ prodNum F ^ cost a s)
    (hx : 0 < x) (hx₁ : x < 1) (hx₀ : x ≤ x₀) (h : Good G s x) :
    Good G s (x^2) := by
  have hlo : 1 ≤ (prodNum G:ℝ)^a*x := by
    refine (goodLower hp hx h).trans (mul_le_mul_of_nonneg_right ?_ hx.le)
    have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
    exact le_trans (by nlinarith : 2*(prodNum G:ℝ) ≤ (prodNum G:ℝ)^2)
      (pow_le_pow_right₀ (by linarith) ha)
  have hroom := room hp hx hlo hn
  obtain ⟨m,K,⟨f⟩,hK,hm,_⟩ := h
  have hsize : (x^2)^s * n ≤ x^B * m := by
    calc
      _ = x^s * (x^s * n) := by rw [← pow_mul,mul_comm 2,pow_mul,sq,mul_assoc]
      _ ≤ _ := mul_le_mul (by rw [← Real.rpow_natCast]; exact
        Real.rpow_le_rpow_of_exponent_ge hx hx₁.le hs) hm (by positivity) (by positivity)
  have hth : x^(-B) ≤ (m:ℝ) := by
    rw [Real.rpow_neg hx.le,← one_div,div_le_iff₀ (by positivity),mul_comm]
    have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
    exact le_trans (by linarith) (hroom.trans hsize)
  have hav : Avoids K H := fun ⟨g⟩ => hg ⟨f.comp g⟩
  rcases hstep x hx hx₀ m hth K hav hK with h' | ⟨k,hk,hb⟩
  · exact makeGood f h' hsize hroom
  · have hk' : 0 < k := by
      exact_mod_cast (show (0:ℝ) < k from lt_of_lt_of_le (by positivity) hk)
    obtain ⟨r,F,⟨e⟩,hr,hwidth,hprod⟩ := blockProduct hk' hb
    obtain ⟨hk₂,hbound⟩ := blockWidth ha hx hx₁ hs hm hk hwidth
    have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    have hl := hprod.trans (prodMono f)
    have hlt : prodNum F < prodNum G :=
      lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right hk₂ (prodPos F)) hl
    have hr' := ih F (fun ⟨g⟩ => hav ⟨e.comp g⟩) hlt
    apply False.elim
    apply hn.not_ge
    refine hbound.trans ((Nat.mul_le_mul_left _ hr').trans ?_)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hl _

/-- Repeated squaring eventually contradicts the fixed positive lower bound. -/
theorem impossible {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {y : ℝ}
    (hp : 2 ≤ prodNum G) (hy : 0 < y) (hy' : y < 1) (h : Good G s y)
    (step : ∀ x, 0 < x → x ≤ y → Good G s x → Good G s (x^2)) : False := by
  have hall (j : ℕ) : Good G s (y^(2^j : ℕ)) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [pow_succ,pow_mul]
      apply step _ (by positivity) _ ih
      exact pow_le_of_le_one hy.le hy'.le (by positivity)
  have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
  have hp'' : 0 < 2*(prodNum G:ℝ) := by linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hp'') hy'
  have ht := pow_le_pow_of_le_one hy.le hy'.le (Nat.lt_two_pow_self (n := j)).le
  have hh := goodLower hp (by positivity) (hall j)
  rw [lt_div_iff₀ hp'',mul_comm] at hj
  exact hh.not_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hp''.le) hj)

/-- Induct on the product instead of the vertex count. -/
theorem polynomial [Fintype U] {H : SimpleGraph U} {B x₀ : ℝ}
    (hx₀ : 0 < x₀) (hstep : Step H B x₀) :
    ∃ u : ℕ, 0 < u ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H → n ≤ prodNum G ^ u := by
  let y := min x₀ (1/2)
  have hy : 0 < y := lt_min hx₀ (by norm_num)
  have hy' : y < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  obtain ⟨μ,hμ,hfixed⟩ := lem_3_1 H y hy
  obtain ⟨d,hd⟩ := exists_nat_gt B
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one hμ hy'
  let s := max d l
  have hS : B ≤ (s:ℝ) := hd.le.trans (Nat.cast_le.mpr (le_max_left ..))
  have hμ' : y^s ≤ μ := (pow_le_pow_of_le_one hy.le hy'.le (le_max_right ..)).trans hl.le
  obtain ⟨a₀,ha₀⟩ := exists_pow_lt_of_lt_one hy (by norm_num : (1:ℝ)/2 < 1)
  let a := max 2 a₀
  have ha : 2 ≤ a := le_max_left ..
  refine ⟨cost a s, by unfold cost; omega,?_⟩
  suffices hh : ∀ p : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), prodNum G = p →
      Avoids G H → n ≤ prodNum G ^ cost a s from fun n G => hh _ n G rfl
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro n G he hg
    by_cases hn : 2 ≤ n
    · have hp := prodTwo G (by simpa using hn)
      by_contra! hbad
      have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
      have hlo : 1 ≤ (prodNum G:ℝ)^a * y := by
        rw [div_pow,one_pow,div_lt_iff₀ (by positivity),mul_comm y] at ha₀
        refine ha₀.le.trans (mul_le_mul_of_nonneg_right ?_ hy.le)
        exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right 2 a₀))
          (pow_le_pow_left₀ (by norm_num) hp' _)
      have hroom := room hp hy hlo hbad
      have hstart : Good G s y := by
        apply makeGood (show G ↪g G from ⟨Function.Embedding.refl _,by intro i j; rfl⟩)
          (hfixed n (by omega) G hg) (mul_le_mul_of_nonneg_right hμ' (by positivity))
        exact hroom.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by nlinarith : y^2 ≤ y) _) (by positivity))
      apply impossible hp hy hy' hstart
      intro x hx hxy hgood
      apply advance hS ha hstep G hg hp hbad _ hx (hxy.trans_lt hy')
        (hxy.trans (min_le_left ..)) hgood
      intro r F hf hlt
      exact ih _ (hlt.trans_eq he) r F rfl hf
    · by_cases h : n = 0
      · omega
      have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
      exact le_trans (by omega : n ≤ 1) (one_le_pow₀ (prodPos G))

end SixVertexEH.Bootstrap

namespace SixVertexEH
variable {U : Type}
/-- Lemma 3.2. Iteration from a one-step restriction or a homogeneous blockade. -/
theorem lem_3_2 [Fintype U] (H : SimpleGraph U) (B x₀ : ℝ)
    (hyp : 1 ≤ B ∧
      0 < x₀ ∧
      (∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ n : ℕ, x ^ (-B) ≤ (n : ℝ) →
      ∀ G : SimpleGraph (Fin n), Avoids G H → Restricted G x Finset.univ →
        RestrictionIn G Finset.univ (x ^ 2) (x ^ B * n) ∨
        ∃ k : ℕ, x ^ (-(1:ℝ) / 2) ≤ (k : ℝ) ∧
          HomogeneousBlockade G Finset.univ k ((n : ℝ) / (k : ℝ) ^ (2 * B)))) : EH H := by
  obtain ⟨_,hx,h⟩ := hyp
  obtain ⟨u,hu,hh⟩ := Bootstrap.polynomial (H := H) hx (B := B) h
  have hp : 0 < (↑(2*u) : ℝ) := by positivity
  refine ⟨(↑(2*u) : ℝ)⁻¹, by positivity, ?_⟩
  intro n hn G hg
  have hb : Bootstrap.prodNum G ≤ homNum G ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
  have ht := (hh n G hg).trans (Nat.pow_le_pow_left hb u)
  rw [← pow_mul] at ht
  have hr : (n:ℝ) ≤ (homNum G:ℝ) ^ (2*u) := by exact_mod_cast ht
  have hr' := Real.rpow_le_rpow (by positivity) hr (inv_nonneg.mpr hp.le)
  rwa [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ hp.ne',Real.rpow_one] at hr'

end SixVertexEH

namespace SixVertexEH.Bulk
open Bootstrap
variable {U V W : Type} {K : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}

theorem sparseMap (e : K ↪g G) {X : Finset W} {x z : ℝ} (hs : Sparse K x X)
    (hx : x ≤ z) : Sparse G z (X.map e.toEmbedding) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
  change (degIn G (e i) _ : ℝ) ≤ _
  rw [degreeMap,sz,Finset.card_map]
  exact (hs _ hi).trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))

theorem restrMap [Fintype W] [Fintype V] (e : K ↪g G) {x z w b : ℝ}
    (h : RestrictionIn K Finset.univ x w) (hx : x ≤ z) (hb : b ≤ w) :
    RestrictionIn G Finset.univ z b := by
  obtain ⟨Y,_,hy,hr⟩ := h
  refine ⟨Y.map e.toEmbedding,Finset.subset_univ _,?_,?_⟩
  · rw [sz,Finset.card_map]
    exact hb.trans hy
  · exact hr.imp (fun h => sparseMap e h hx) (fun h => sparseMap (Embedding.complEquiv e) h hx)

theorem mapDisjoint (f : W ↪ V) {Y Z : Finset W} (hd : Disjoint Y Z) :
    Disjoint (Y.map f) (Z.map f) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,h⟩ := Finset.mem_map.mp hb
  exact Finset.disjoint_left.mp hd hx (f.injective h ▸ hy)

theorem antiMap (e : K ↪g G) {Y Z : Finset W} (ha : Anticomplete K Y Z) :
    Anticomplete G (Y.map e.toEmbedding) (Z.map e.toEmbedding) := by
  intro a ha' b hb' hab
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb'
  exact ha _ hi _ hj (e.map_adj_iff.mp hab)

theorem homMap [Fintype W] [Fintype V] (e : K ↪g G) {w b : ℝ} (h : HomogeneousBlockade K Finset.univ k w)
    (hb : b ≤ w) : HomogeneousBlockade G Finset.univ k b := by
  obtain ⟨B,⟨hB,hd⟩,hc⟩ := h
  refine ⟨fun i => (B i).map e.toEmbedding, ⟨?_,fun _ _ hij => mapDisjoint _ (hd hij)⟩,?_⟩
  · intro i
    refine ⟨Finset.subset_univ _,(hB i).2.1.map,?_⟩
    rw [sz,Finset.card_map]; exact hb.trans (hB i).2.2
  · rcases hc with hc|hc
    · left
      intro i j hij a ha b hb
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      exact e.map_adj_iff.mpr (hc hij u hu v hv)
    · exact Or.inr fun _ _ hij => antiMap e (hc hij)

theorem pairMap [Fintype W] (e : K ↪g G) {a b : ℝ} (h : LargePair K Finset.univ a b) :
    LargePair G (Finset.univ.map e.toEmbedding) a b := by
  obtain ⟨Y,Z,hY,hZ,hd,hy,hz,ha⟩ := h
  refine ⟨Y.map e.toEmbedding,Z.map e.toEmbedding,Finset.map_subset_map.mpr hY,Finset.map_subset_map.mpr hZ,
    mapDisjoint _ hd, ?_, ?_,antiMap e ha⟩
  · rw [sz,Finset.card_map]; exact hy
  · rw [sz,Finset.card_map]; exact hz

/-- Prepend a new side anticomplete to the set containing the old blocks. -/
theorem prepend {Y Z X : Finset V} {w : ℝ} {B : Fin k → Finset V}
    (hy : Y ⊆ X) (hz : Z ⊆ X) (hd : Disjoint Y Z) (ha : Anticomplete G Y Z)
    (hn : Y.Nonempty) (hw : w ≤ sz Y) (hB : Blocks Z B w)
    (hc : Pairwise (fun i j => Anticomplete G (B i) (B j))) :
    ∃ C : Fin (k+1) → Finset V, Blocks X C w ∧
      Pairwise (fun i j => Anticomplete G (C i) (C j)) := by
  let C : Fin (k+1) → Finset V := Fin.cons Y B
  have h₀ : C 0 = Y := rfl
  have h₁ (i : Fin k) : C i.succ = B i := by simp [C]
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hy,hn,hw⟩
    | succ i => rw [h₁]; exact ⟨(hB.1 i).1.trans hz,(hB.1 i).2⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact hd.mono_right (hB.1 _).1
    · exact hd.symm.mono_left (hB.1 _).1
    · exact hB.2 (fun h => hij (congrArg Fin.succ h))
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact fun _ hx _ hy => ha _ hx _ ((hB.1 _).1 hy)
    · exact fun _ hx _ hy h => ha _ hy _ ((hB.1 _).1 hx) h.symm
    · exact hc (fun h => hij (congrArg Fin.succ h))

/-- The alternatives in the hypothesis with y held fixed. -/
def Offers (H : SimpleGraph U) (b D y : ℝ) : Prop :=
  ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
    ∀ S : SimpleGraph (Fin n), (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
    RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
    (∃ k : ℕ, 1 / y ≤ (k : ℝ) ∧ HomogeneousBlockade G Finset.univ k (y ^ D * n)) ∨
    LargePair S Finset.univ (y ^ D * n) ((1 - b * y) * n)

/-- A usable output on the original graph. -/
def Done [Fintype V] (G : SimpleGraph V) (w y : ℝ) : Prop :=
  RestrictionIn G Finset.univ (y ^ 4) w ∨
    ∃ l : ℕ, 1/y ≤ (l:ℝ) ∧ HomogeneousBlockade G Finset.univ l w

/-- Lift the three alternatives from an induced subgraph, keeping the
orientation and the original size requirement. -/
theorem localStep [Fintype V] {S : SimpleGraph V} {H : SimpleGraph U} {b D y w : ℝ}
    (hy : 0 < y) (ho : Offers H b D y) (hg : Avoids G H)
    (hs : S = G ∨ S = Gᶜ) (X : Finset V) (hw : 1 ≤ w)
    (hX : w ≤ y ^ D * sz X) (hsp : Sparse S y X) :
    Done G w y ∨ LargePair S X w ((1 - b*y) * sz X) := by
  obtain ⟨F,e,he⟩ := realise G X
  have hf : Avoids F H := fun ⟨i⟩ => hg ⟨e.comp i⟩
  have hx : y ^ (-D) ≤ (X.card:ℝ) := by
    rw [Real.rpow_neg hy.le,← one_div,div_le_iff₀ (by positivity),mul_comm]
    exact hw.trans hX
  have aux : ∃ T : SimpleGraph (Fin X.card), (T = F ∨ T = Fᶜ) ∧
      ∃ f : T ↪g S, Finset.univ.map f.toEmbedding = X := by
    rcases hs with rfl|rfl
    · exact ⟨_,.inl rfl,e,he⟩
    · exact ⟨_,.inr rfl,Embedding.complEquiv e,he⟩
  obtain ⟨T,ht,f,hf'⟩ := aux
  have hs' := pullSparse f Finset.univ (x := y) (by rw [hf']; exact hsp)
  rcases ho X.card hx F hf T ht hs' with h|⟨l,hl,h⟩|h
  · exact .inl (.inl (restrMap e h le_rfl hX))
  · exact .inl (.inr ⟨l,hl,homMap e h hX⟩)
  · have hp := pairMap f h
    rw [hf'] at hp
    obtain ⟨Y,Z,hy',hz,hd,hy₁,hz₁,ha⟩ := hp
    exact .inr ⟨Y,Z,hy',hz,hd,hX.trans hy₁,hz₁,ha⟩

/-- A linear estimate for the total loss suffices when the number of steps
times b y is at most one half. -/
theorem iterate [Fintype V] {S : SimpleGraph V} {H : SimpleGraph U} {x b D y w : ℝ}
    (hb : 0 < b) (hy : 0 < y) (hx : 2*x ≤ y)
    (ho : Offers H b D y) (hg : Avoids G H)
    (hs : S = G ∨ S = Gᶜ) (hsp : Sparse S x Finset.univ)
    (hw : 1 ≤ w) (hw' : w ≤ y ^ D * ((Fintype.card V:ℝ)/2))
    (r : ℕ) (X : Finset V)
    (hX : (Fintype.card V:ℝ)/2 + r*(b*y*Fintype.card V) ≤ sz X) :
    Done G w y ∨ ∃ B : Fin r → Finset V, Blocks X B w ∧
      Pairwise (fun i j => Anticomplete S (B i) (B j)) := by
  induction r generalizing X with
  | zero =>
    exact .inr ⟨Fin.elim0,⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩,fun {i} => Fin.elim0 i⟩
  | succ r ih =>
    have h₁ : (Fintype.card V:ℝ)/2 ≤ sz X := (le_add_of_nonneg_right (by positivity)).trans hX
    have h₂ : sz X ≤ (Fintype.card V:ℝ) := Nat.cast_le.mpr (Finset.card_le_univ X)
    have hsp' : Sparse S y X := by
      intro v hv
      have ht : degIn S v X ≤ degIn S v Finset.univ :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have he := hsp v (Finset.mem_univ _)
      rw [sz, Finset.card_univ] at he
      refine (Nat.cast_le.mpr ht).trans (he.trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left h₁ hy.le,
        mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
    rcases localStep hy ho hg hs X hw
      (hw'.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hsp' with h|h
    · exact .inl h
    obtain ⟨Y,Z,hy',hz,hd,hY,hZ,ha⟩ := h
    have hZ' : (Fintype.card V:ℝ)/2 + r*(b*y*Fintype.card V) ≤ sz Z := by
      push_cast at hX
      nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b*y by positivity)]
    rcases ih Z hZ' with h|⟨B,hB,hc⟩
    · exact .inl h
    have hne : Y.Nonempty := Finset.card_pos.mp (by
      have ht : (0:ℝ) < Y.card := lt_of_lt_of_le (by linarith : 0 < w) hY
      exact_mod_cast ht)
    exact .inr (prepend hy' hz hd ha hne hY hB hc)

/-- Use y = √x/(4b). At most ⌈1/√x⌉ losses of by leave half the host. -/
theorem chooseScale {b y₀ : ℝ} (hb : 4 ≤ b) (hy₀ : 0 < y₀) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∃ (y : ℝ) (k : ℕ), 0 < y ∧ y ≤ y₀ ∧ x ≤ 1/2 ∧ 2*x ≤ y ∧ y^4 ≤ x^2 ∧
        x ^ (-(1:ℝ)/2) ≤ (k:ℝ) ∧ x ^ (-(1:ℝ)/2) ≤ 1/y ∧ (k:ℝ)*(b*y) ≤ 1/2 := by
  have hb' : 0 < b := by linarith
  refine ⟨min (1/2) (min (y₀^2) ((1/(8*b))^2)), by positivity,?_⟩
  intro x hx hx'
  obtain ⟨hx₂,hx'⟩ := le_min_iff.mp hx'
  obtain ⟨hxy,hxb⟩ := le_min_iff.mp hx'
  let z := Real.sqrt x
  have hz : 0 < z := Real.sqrt_pos.mpr hx
  have hz' : z^2 = x := Real.sq_sqrt hx.le
  have hz₁ : z ≤ 1 := by nlinarith
  have hz₂ : z ≤ y₀ := by nlinarith
  have hz₃ : z ≤ 1/(8*b) := by nlinarith [show 0 < 1/(8*b) by positivity]
  let y := z/(4*b)
  have hy : 0 < y := by dsimp [y]; positivity
  have hyz : y ≤ z := by
    rw [show y = z/(4*b) from rfl, div_le_iff₀ (by positivity)]
    nlinarith
  let k := ⌈1/z⌉₊
  have hk : (k:ℝ) < 1/z + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : x ^ (-(1:ℝ)/2) = 1/z := by
    rw [neg_div,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,one_div]
  rw [he]
  refine ⟨y,k,hy,hyz.trans hz₂,hx₂,?_,?_,Nat.le_ceil _,one_div_le_one_div_of_le hy hyz,?_⟩
  · change 2*x ≤ z/(4*b)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hz₃
    rw [← hz']
    nlinarith [mul_le_mul_of_nonneg_left hz₃ hz.le]
  · rw [← hz',← pow_mul]
    exact pow_le_pow_left₀ hy.le hyz _
  · have h₁ : (k:ℝ)*z ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right hk.le hz.le
      rw [add_mul, one_div,inv_mul_cancel₀ hz.ne',one_mul] at h
      linarith
    have h₂ : b*y = z/4 := by dsimp [y]; field_simp
    rw [h₂]
    linarith

theorem width {x B : ℝ} {l n : ℕ} (hx : 0 < x) (hb : 0 ≤ B)
    (hl : x ^ (-(1:ℝ)/2) ≤ (l:ℝ)) :
    (n:ℝ) / (l:ℝ) ^ (2*B) ≤ x^B * n := by
  have hp : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hh := Real.rpow_le_rpow (by positivity) hl (show 0 ≤ 2*B by positivity)
  rw [← Real.rpow_mul hx.le,show -(1:ℝ)/2 * (2*B) = -B by ring, Real.rpow_neg hx.le] at hh
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = x^B * n * (x^B)⁻¹ := by
      have hpos : 0 < x^B := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem applyOffer {H : SimpleGraph U} {b x y D : ℝ} {n k : ℕ}
    (hb : 4 ≤ b) (hd : 4 ≤ D) (hx : 0 < x) (hy : 0 < y) (hx₂ : x ≤ 1/2)
    (hxy : 2*x ≤ y) (hyx : y^4 ≤ x^2)
    (hk : x ^ (-(1:ℝ)/2) ≤ (k:ℝ)) (hl : x ^ (-(1:ℝ)/2) ≤ 1/y)
    (hkb : (k:ℝ)*(b*y) ≤ 1/2) (ho : Offers H b D y)
    (hn : x ^ (-(D+1)) ≤ (n:ℝ)) (G : SimpleGraph (Fin n)) (hg : Avoids G H)
    (hr : Restricted G x Finset.univ) :
    RestrictionIn G Finset.univ (x ^ 2) (x ^ (D+1) * n) ∨
    ∃ l : ℕ, x ^ (-(1:ℝ)/2) ≤ (l:ℝ) ∧
      HomogeneousBlockade G Finset.univ l ((n:ℝ)/(l:ℝ) ^ (2*(D+1))) := by
  let w := x^(D+1)*n
  have hw : 1 ≤ w := by
    rw [Real.rpow_neg hx.le,← one_div,div_le_iff₀ (by positivity),mul_comm] at hn
    exact hn
  have hw' : w ≤ y^D * ((Fintype.card (Fin n):ℝ)/2) := by
    rw [Fintype.card_fin]
    dsimp [w]
    rw [Real.rpow_add hx,Real.rpow_one]
    have h := Real.rpow_le_rpow hx.le (show x ≤ y by linarith) (show 0 ≤ D by linarith)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul h hx₂ hx.le (by positivity)) (by positivity : (0:ℝ) ≤ n)).trans ?_
    exact le_of_eq (by ring)
  obtain ⟨S,hs,hsp⟩ : ∃ S, (S = G ∨ S = Gᶜ) ∧ Sparse S x Finset.univ := by
    rcases hr with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  have hb' : 0 < b := by linarith
  have hh := iterate hb' hy hxy ho hg hs hsp hw hw' k Finset.univ
    (by rw [sz,Finset.card_univ]; nlinarith [mul_le_mul_of_nonneg_right hkb (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n)))])
  let e : G ↪g G := ⟨Function.Embedding.refl _,by intro i j; rfl⟩
  have hD : 0 ≤ D+1 := by linarith
  rcases hh with (h|⟨l,h₁,h₂⟩)|⟨B,hB,hc⟩
  · exact .inl (restrMap e h hyx le_rfl)
  · exact .inr ⟨l,hl.trans h₁,homMap e h₂ (width hx hD (hl.trans h₁))⟩
  · right
    have hh' : HomBlocks G B := by
      rcases hs with rfl|rfl
      · exact .inr hc
      · left
        intro i j hij u hu v hv
        have hne : u ≠ v := fun h => Finset.disjoint_left.mp (hB.2 hij) hu (h.symm ▸ hv)
        by_contra he
        exact hc hij _ hu _ hv ((G.compl_adj u v).mpr ⟨hne,he⟩)
    exact ⟨k,hk,homMap e ⟨B,hB,hh'⟩ (width hx hD hk)⟩

end SixVertexEH.Bulk
namespace SixVertexEH
variable {U : Type}
/-- Lemma 3.3. Three outcomes, each usable in either sparse orientation. -/
theorem lem_3_3 [Fintype U] (H : SimpleGraph U) (b D : ℝ)
    (hyp : 4 ≤ b ∧
      4 ≤ D ∧
      (∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
      ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      ∀ S : SimpleGraph (Fin n), (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
        RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
        (∃ k : ℕ, 1 / y ≤ (k : ℝ) ∧ HomogeneousBlockade G Finset.univ k (y ^ D * n)) ∨
        LargePair S Finset.univ (y ^ D * n) ((1 - b * y) * n))) : EH H := by
  obtain ⟨hb,hd,y₀,hy₀,h⟩ := hyp
  obtain ⟨x₀,hx₀,hscale⟩ := Bulk.chooseScale hb hy₀
  refine lem_3_2 H (D+1) x₀ ⟨by linarith,hx₀,?_⟩
  intro x hx hxx n hn G hg hr
  obtain ⟨y,k,hy,hy',hx₂,hxy,hyx,hk,hl,hkb⟩ := hscale x hx hxx
  exact Bulk.applyOffer hb hd hx hy hx₂ hxy hyx hk hl hkb (h y hy hy') hn G hg hr
end SixVertexEH

namespace SixVertexEH
variable {V : Type}
/-- A successful sample contains r different values forming a homogeneous set.
No constraint is put on other positions. -/
def DrawHit (G : SimpleGraph V) (Z : Finset V) (m r : ℕ) (f : Fin m → Z) : Prop :=
  ∃ Y : Finset V, Y.card = r ∧ (∀ y ∈ Y, ∃ i, (f i).val = y) ∧
    (G.IsClique (Y : Set V) ∨ G.IsIndepSet (Y : Set V))

/-- Number of successful samples among all ordered draws with replacement. -/
def hitCount (G : SimpleGraph V) (Z : Finset V) (m r : ℕ) : ℕ :=
  (Finset.univ.filter (DrawHit G Z m r)).card

end SixVertexEH
namespace SixVertexEH.Draws
variable {V : Type} {G : SimpleGraph V} {X Z : Finset V}

/-- Stable sets of the specified size, without any ordering. -/
def family (G : SimpleGraph V) (X : Finset V) (r : ℕ) : Finset (Finset V) :=
  (X.powersetCard r).filter fun I => G.IsIndepSet I

theorem member {I : Finset V} {r : ℕ} :
    I ∈ family G X r ↔ I ⊆ X ∧ I.card = r ∧ G.IsIndepSet I := by
  simp only [family,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]

theorem crude (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    (family G X r).card ≤ X.card ^ r := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_pow ..

/-- Deletion of an unrecorded vertex, or retention of the vertex as a record.
Removing the open neighborhood in the latter term suffices for an upper bound. -/
theorem splitCount (G : SimpleGraph V) (X : Finset V) (v : V) (r : ℕ) :
    (family G X (r+1)).card ≤ (family G (X.erase v) (r+1)).card +
      (family G (X \ trace G v X) r).card := by
  let A := family G (X.erase v) (r+1)
  let B := family G (X \ trace G v X) r
  have hs : family G X (r+1) ⊆ A ∪ B.image (insert v) := by
    intro I hI
    obtain ⟨hi,hc,ht⟩ := member.mp hI
    rw [Finset.mem_union]
    by_cases hv : v ∈ I
    · right
      refine Finset.mem_image.mpr ⟨I.erase v, member.mpr ⟨?_,?_,?_⟩,Finset.insert_erase hv⟩
      · intro x hx
        obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_sdiff.mpr ⟨hi hx,fun h => ht hv hx hne.symm (Finset.mem_filter.mp h).2⟩
      · rw [Finset.card_erase_of_mem hv,hc,Nat.add_sub_cancel]
      · exact fun _ ha _ hb => ht (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)
    · left
      exact member.mpr ⟨fun a ha => Finset.mem_erase.mpr
        ⟨fun h => hv (h ▸ ha),hi ha⟩,hc,ht⟩
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

/-- No large sparse set at scale θ, after clearing the denominator q. -/
def Dense (G : SimpleGraph V) (Z : Finset V) (θ : ℝ) (q : ℕ) : Prop :=
  ∀ X ⊆ Z, Z.card ≤ X.card * q → ∃ v ∈ X, θ * sz X < (degIn G v X : ℝ)

/-- One layer of the counting recursion. Each possible first record costs
at most C after scaling, and the no-record case contributes at most N^(r+1). -/
theorem layer {q r C : ℕ} {θ : ℝ} (hd : Dense G Z θ q) (hs : X ⊆ Z)
    (later : ∀ Y ⊆ X, sz Y ≤ (1-θ) * sz X →
      (family G Y r).card * q^r ≤ C) (ht : θ ≤ 1) :
    (family G X (r+1)).card * q^(r+1) ≤ Z.card^(r+1) + X.card * (C*q) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hn : Z.card ≤ X.card * q
    · obtain ⟨v,hv,hdeg⟩ := hd X hs hn
      have hh := ih _ (Finset.erase_ssubset hv) ((Finset.erase_subset ..).trans hs)
        (fun Y hy hw => later Y (hy.trans (Finset.erase_subset ..)) (hw.trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
            (Finset.card_le_card (Finset.erase_subset ..))) (by linarith))))
      have hl := later (X \ trace G v X) Finset.sdiff_subset (by
        rw [sz,trace,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
        unfold degIn trace sz at hdeg
        unfold sz
        linarith)
      refine (Nat.mul_le_mul_right _ (splitCount G X v r)).trans ?_
      rw [add_mul]
      have hl' := Nat.mul_le_mul_right q hl
      rw [mul_assoc, ← pow_succ] at hl'
      refine (Nat.add_le_add hh hl').trans ?_
      rw [add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Finset.card_erase_add_one hv]
    · refine (Nat.mul_le_mul_right _ (crude G X _)).trans ?_
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left (le_of_not_ge hn) _).trans (Nat.le_add_right ..)

/-- A budget of b records is enough when b successive fractional losses
would already take the candidate set below the threshold. -/
theorem scaled {θ : ℝ} {q : ℕ} (hd : Dense G Z θ q) (ht : θ ≤ 1)
    (b r : ℕ) (X : Finset V) (hs : X ⊆ Z) (hb : b ≤ r)
    (hsmall : (1-θ)^b * sz X * q < sz Z) :
    (family G X r).card * q^r ≤ (q+1)^b * Z.card^r := by
  induction b generalizing X r with
  | zero =>
    rw [pow_zero,one_mul] at hsmall ⊢
    have hh : X.card * q < Z.card := by unfold sz at hsmall; exact_mod_cast hsmall
    refine (Nat.mul_le_mul_right _ (crude G X _)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hh.le _
  | succ b ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hl : ∀ Y ⊆ X, sz Y ≤ (1-θ)*sz X →
          (family G Y r).card * q^r ≤ (q+1)^b * Z.card^r := by
        intro Y hy hY
        apply ih r Y (hy.trans hs) (by omega)
        refine lt_of_le_of_lt ?_ hsmall
        rw [pow_succ (1-θ),mul_assoc ((1-θ)^b) (1-θ) (sz X)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hY (pow_nonneg (sub_nonneg.mpr ht) b)) (Nat.cast_nonneg q)
      refine (layer hd hs hl ht).trans ?_
      calc
        _ ≤ (q+1)^b * Z.card^(r+1) + Z.card * ((q+1)^b * Z.card^r * q) :=
          Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
            (Nat.mul_le_mul_right _ (Finset.card_le_card hs))
        _ = _ := by ring

/-- Draws which include every member of I. -/
def covers (Z I : Finset V) (m : ℕ) : Finset (Fin m → Z) :=
  Finset.univ.filter fun f => ∀ v ∈ I, ∃ i, (f i).val = v

/-- Draws realizing a fixed injective template at specified positions. -/
def matchesAt {U : Type} [Fintype U] (Z : Finset V) (f : U → V) {m : ℕ}
    (pos : U → Fin m) : Finset (Fin m → Z) :=
  Finset.univ.filter fun a => ∀ u, (a (pos u)).val = f u

theorem fixedCount {U : Type} [Fintype U] (Z : Finset V) (f : U → V)
    (hf : Function.Injective f) {m : ℕ} (pos : U → Fin m) :
    (matchesAt Z f pos).card ≤ Z.card ^ (m - Fintype.card U) := by
  let A := matchesAt Z f pos
  by_cases h : A.Nonempty
  · obtain ⟨a,ha⟩ := h
    have ha' := (Finset.mem_filter.mp ha).2
    have hi : Function.Injective pos := by
      intro u v h
      apply hf
      rw [← ha' u,← ha' v,h]
    let Rest := {i : Fin m // i ∉ Set.range pos}
    have hc : Fintype.card Rest = m - Fintype.card U := by
      dsimp [Rest]
      rw [Fintype.card_subtype_compl (fun i => i ∈ Set.range pos),
        Fintype.card_fin,Fintype.card_congr (Equiv.ofInjective pos hi).symm]
    let code (g : A) (i : Rest) := g.val i.val
    have hin : Function.Injective code := by
      intro g h e
      apply Subtype.ext
      funext i
      by_cases he : i ∈ Set.range pos
      · obtain ⟨x,rfl⟩ := he
        apply Subtype.ext
        exact ((Finset.mem_filter.mp g.property).2 x).trans
          ((Finset.mem_filter.mp h.property).2 x).symm
      · exact congrFun e ⟨i,he⟩
    have hh := Fintype.card_le_of_injective code hin
    rw [Fintype.card_fun,hc,Fintype.card_coe,Fintype.card_coe] at hh
    exact hh
  · have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change A.card ≤ _
    rw [hz,Finset.card_empty]
    exact Nat.zero_le _

theorem coverCount (Z I : Finset V) (m : ℕ) :
    (covers Z I m).card ≤ m ^ I.card * Z.card ^ (m - I.card) := by
  let B := fun g : I → Fin m => matchesAt Z (@Subtype.val V (· ∈ I)) g
  have hs : covers Z I m ⊆ Finset.univ.biUnion B := by
    intro a ha
    have he (x : I) : ∃ i, (a i).val = x.val := (Finset.mem_filter.mp ha).2 _ x.property
    choose pos hp using he
    exact Finset.mem_biUnion.mpr ⟨pos,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _g : I → Fin m, Z.card ^ (m - Fintype.card I) :=
      Finset.sum_le_sum fun g _ => fixedCount Z _ Subtype.val_injective g
    _ = _ := by simp

theorem countHit (G : SimpleGraph V) (Z : Finset V) (m r : ℕ) :
    hitCount G Z m r ≤ ((family G Z r).card + (family Gᶜ Z r).card) *
      (m^r * Z.card^(m-r)) := by
  let A := family G Z r ∪ family Gᶜ Z r
  let F := fun I => covers Z I m
  have hs : Finset.univ.filter (DrawHit G Z m r) ⊆ A.biUnion F := by
    intro a ha
    obtain ⟨I,hi,he,ht⟩ := (Finset.mem_filter.mp ha).2
    have hsub : I ⊆ Z := by
      intro v hv
      obtain ⟨i,rfl⟩ := he v hv
      exact (a i).property
    refine Finset.mem_biUnion.mpr ⟨I,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    rcases ht with hc|hd
    · exact Finset.mem_union_right _ (member.mpr ⟨hsub,hi,by simpa using hc⟩)
    · exact Finset.mem_union_left _ (member.mpr ⟨hsub,hi,hd⟩)
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _I ∈ A, m^r * Z.card^(m-r) := by
      apply Finset.sum_le_sum
      intro I hI
      have he : I.card = r :=
        (Finset.mem_union.mp hI).elim (fun h => (member.mp h).2.1) (fun h => (member.mp h).2.1)
      rw [← he]; exact coverCount Z I m
    _ = A.card * (m^r * Z.card^(m-r)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_union_le ..)

theorem total {m r b : ℕ} {θ : ℝ} (hz : Z.Nonempty) (hm : 0 < m) (hr : r ≤ m)
    (hb : b ≤ r) (hθ : θ ≤ 1) (ht : (1-θ)^b * (m:ℝ)^2 < 1)
    (hsmall : 4 * (m^2+1)^b < m^r)
    (hd : Dense G Z θ (m^2)) (hd' : Dense Gᶜ Z θ (m^2)) :
    2 * hitCount G Z m r < Z.card ^ m := by
  have hp := Finset.card_pos.mpr hz
  have ht' : (1-θ)^b * sz Z * ((m^2:ℕ):ℝ) < sz Z := by
    rw [mul_right_comm,Nat.cast_pow]
    exact mul_lt_of_lt_one_left (by unfold sz; positivity) ht
  have h₁ := scaled hd hθ b r Z (Finset.Subset.refl _) hb ht'
  have h₂ := scaled hd' hθ b r Z (Finset.Subset.refl _) hb ht'
  let a := (family G Z r).card + (family Gᶜ Z r).card
  have h₃ : a * (m^2)^r ≤ 2 * ((m^2+1)^b * Z.card^r) := by
    rw [two_mul]; exact (add_mul ..).le.trans (Nat.add_le_add h₁ h₂)
  apply Nat.lt_of_mul_lt_mul_right (a := (m^2)^r)
  calc
    _ ≤ 2 * (a * (m^r * Z.card^(m-r))) * (m^2)^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (countHit G Z m r))
    _ = 2 * (a * (m^2)^r) * (m^r * Z.card^(m-r)) := by ring
    _ ≤ 2 * (2 * ((m^2+1)^b * Z.card^r)) * (m^r * Z.card^(m-r)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
    _ = (4 * (m^2+1)^b) * (Z.card^m * m^r) := by
      have he : Z.card^m = Z.card^r * Z.card^(m-r) := by rw [← pow_add,Nat.add_sub_of_le hr]
      rw [he]
      ring
    _ < m^r * (Z.card^m * m^r) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = _ := by rw [sq m,mul_pow]; ring

open Filter

theorem loss {m θ : ℝ} {b : ℕ} (hm : 0 < m) (ht : θ ≤ 1)
    (hb : 2 * Real.log m < b * θ) : (1-θ)^b * m^2 < 1 := by
  have he : 1-θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  calc
    _ ≤ Real.exp (-θ)^b * m^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) he _) (sq_nonneg _)
    _ = Real.exp (b * (-θ) + 2 * Real.log m) := by
      rw [Real.exp_add,Real.exp_nat_mul, two_mul,Real.exp_add,Real.exp_log hm,sq]
    _ < _ := Real.exp_lt_one_iff.mpr (by linarith)

theorem costBound {m r : ℕ} (hm : 5 ≤ m) (hr : 4 ≤ r) :
    4 * (m^2+1)^(r/4) < m^r := by
  have h : m^2+1 ≤ m^3 := by nlinarith [Nat.mul_le_mul_left (m^2) hm]
  calc
    _ ≤ 4*(m^3)^(r/4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ < m*(m^3)^(r/4) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem scale {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ m : ℕ in atTop, let θ := (m:ℝ)^(-v/2)
                       let r := ⌊(m:ℝ)^v⌋₊
                       0 < m ∧ r ≤ m ∧ θ ≤ 1 ∧ (1-θ)^(r/4) * (m:ℝ)^2 < 1 ∧
                         4 * (m^2+1)^(r/4) < m^r := by
  have hl := (isLittleO_log_rpow_atTop (show 0 < v/2 by positivity)).bound
    (show (0:ℝ) < 1/32 by norm_num)
  have ht := (tendsto_rpow_atTop hv).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (5:ℕ), ht.eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually hl] with m hm hm' hlog
  change (16:ℝ) ≤ (m:ℝ)^v at hm'
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : (0:ℝ) < m := by linarith
  have hlog' : Real.log m ≤ 1/32 * (m:ℝ)^(v/2) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hm₁),
      abs_of_pos (Real.rpow_pos_of_pos hm₀ (v/2))] using hlog
  let r := ⌊(m:ℝ)^v⌋₊
  have hr : (m:ℝ)^v < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr' : 4 ≤ r := by exact_mod_cast (by linarith : (4:ℝ) ≤ r)
  have hθ : (m:ℝ)^(-v/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by linarith)
  refine ⟨by omega,?_,hθ,loss hm₀ hθ ?_,costBound hm hr'⟩
  · have hu := Real.rpow_le_rpow_of_exponent_le hm₁ hv'
    rw [Real.rpow_one] at hu
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)^v)).trans hu
  · have hb : (r:ℝ) < 4*↑(r/4:ℕ)+4 := by exact_mod_cast (by omega : r < 4*(r/4)+4)
    rw [neg_div,Real.rpow_neg hm₀.le,← div_eq_mul_inv,lt_div_iff₀ (by positivity)]
    have he : (m:ℝ)^(v/2) * (m:ℝ)^(v/2) = (m:ℝ)^v := by
      rw [← Real.rpow_add hm₀,add_halves]
    have hh := mul_le_mul_of_nonneg_right hlog' (show 0 ≤ (m:ℝ)^(v/2) by positivity)
    change _ < ((r/4:ℕ):ℝ)
    linarith

theorem denseIfNo {θ : ℝ} {m : ℕ} (hm : 0 < m)
    (h : ∀ X ⊆ Z, sz Z / (m:ℝ)^2 ≤ sz X → ¬ Sparse G θ X) :
    Dense G Z θ (m^2) := by
  intro X hx hh
  have hle : sz Z / (m:ℝ)^2 ≤ sz X := by
    rw [div_le_iff₀ (by positivity)]
    unfold sz
    exact_mod_cast hh
  have ht := h X hx hle
  unfold Sparse at ht
  push Not at ht
  exact ht

end SixVertexEH.Draws
namespace SixVertexEH
section
open Filter
/-- Lemma 3.4. After clearing the positive sample-space denominator, the probability
bound reads twice the number of successful samples is less than the number of draws. -/
theorem lem_3_4 (v : ℝ)
    (hyp : 0 < v ∧
      v ≤ 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)),
      Z.Nonempty → ¬ RestrictionIn G Z ((m : ℝ) ^ (-v / 2)) (sz Z / (m : ℝ) ^ 2) →
      2 * hitCount G Z m ⌊(m : ℝ) ^ v⌋₊ < Z.card ^ m := by
  obtain ⟨m₀,h⟩ := eventually_atTop.1 (Draws.scale hyp.1 hyp.2)
  refine ⟨m₀,?_⟩
  intro m hm n G Z hz hno
  obtain ⟨hm',hr,hθ,ht,hs⟩ := h m hm
  refine Draws.total hz hm' hr (Nat.div_le_self _ 4) hθ ht hs ?_ ?_
  · exact Draws.denseIfNo hm' (fun X hx hX ha => hno ⟨X,hx,hX,.inl ha⟩)
  · exact Draws.denseIfNo hm' (fun X hx hX ha => hno ⟨X,hx,hX,.inr ha⟩)

end
end SixVertexEH
namespace SixVertexEH
variable {U V : Type}
/-- Labelled induced copies. Two placements related by an automorphism are still
different placements if the functions differ. -/
def copies [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun f : U → V =>
    Function.Injective f ∧ ∀ u v, (F.Adj u v ↔ G.Adj (f u) (f v)))).card

/-- The exponent condition in Lemma 3.5, including the lower bound on b. -/
def Viral [Fintype U] (F : SimpleGraph U) (b : ℝ) : Prop :=
  2 ≤ b ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    RestrictionIn G Finset.univ γ (γ ^ b * n) ∨
    γ ^ b * (n : ℝ) ^ Fintype.card U ≤ (copies F G : ℝ)

end SixVertexEH
namespace SixVertexEH.Draws
variable {U V : Type} {n m : ℕ}

def repeats (Z : Finset V) (m : ℕ) : Finset (Fin m → Z) :=
  Finset.univ.filter fun a => ¬ Function.Injective a

/-- Fixing one collision removes one free coordinate. -/
theorem collision (Z : Finset V) (i j : Fin m) (hne : i ≠ j) :
    (Finset.univ.filter (fun a : Fin m → Z => a i = a j)).card ≤ Z.card ^ (m-1) := by
  let A := Finset.univ.filter (fun a : Fin m → Z => a i = a j)
  let code (a : A) (p : {l : Fin m // l ≠ i}) := a.val p.val
  have hi : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    funext l
    by_cases h : l = i
    · subst l
      rw [(Finset.mem_filter.mp a.property).2,(Finset.mem_filter.mp b.property).2]
      exact congrFun he ⟨j,hne.symm⟩
    · exact congrFun he ⟨l,h⟩
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_fun,Fintype.card_subtype_compl (fun l => l = i),Fintype.card_subtype_eq,
    Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at h
  exact h

theorem repeatCount (Z : Finset V) (m : ℕ) :
    (repeats Z m).card ≤ m^2 * Z.card^(m-1) := by
  let P := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
  let E := fun p : Fin m × Fin m => Finset.univ.filter (fun a : Fin m → Z => a p.1 = a p.2)
  have h : repeats Z m ⊆ P.biUnion E := by
    intro a ha
    have hf := (Finset.mem_filter.mp ha).2
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i,j,he,hne⟩ := hf
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _p ∈ P, Z.card^(m-1) :=
      Finset.sum_le_sum fun p hp => collision Z _ _ (Finset.mem_filter.mp hp).2
    _ = P.card * Z.card^(m-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [sq] using Finset.card_le_univ P)

def placements [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V) : Finset (U → V) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ u v, (F.Adj u v ↔ G.Adj (f u) (f v))

def sampled [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V) (m : ℕ) :
    Finset (Fin m → (Finset.univ : Finset V)) :=
  (placements F G).biUnion fun f =>
    Finset.univ.biUnion fun pos : U → Fin m => matchesAt Finset.univ f pos

theorem sampledCount [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V) (m : ℕ) :
    (sampled F G m).card ≤ copies F G * (m^Fintype.card U * Fintype.card V^(m - Fintype.card U)) := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _f ∈ placements F G, m^Fintype.card U * Fintype.card V^(m - Fintype.card U) := by
      apply Finset.sum_le_sum
      intro f hf
      refine Finset.card_biUnion_le.trans ?_
      have hi := (Finset.mem_filter.mp hf).2.1
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (pos : U → Fin m) _ =>
        fixedCount Finset.univ f hi pos)
      simpa using h
    _ = _ := by simp [placements,copies]

theorem homWitness (K : SimpleGraph (Fin m)) (r : ℕ) (h : r ≤ homNum K) :
    ∃ I : Finset (Fin m), I.card = r ∧ (K.IsClique I ∨ K.IsIndepSet I) := by
  have step (H : SimpleGraph (Fin m)) (hr : r ≤ H.cliqueNum) :
      ∃ I : Finset (Fin m), I.card = r ∧ H.IsClique I := by
    obtain ⟨C,hC⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨I,hI,hc⟩ := Finset.exists_subset_card_eq (hr.trans_eq hC.card_eq.symm)
    exact ⟨I,hc,fun _ ha _ hb => hC.isClique (hI ha) (hI hb)⟩
  rcases le_max_iff.mp h with h|h
  · obtain ⟨I,hi,hI⟩ := step Kᶜ (by rwa [cliqueNum_compl])
    exact ⟨I,hi,.inr (by simpa using hI)⟩
  · obtain ⟨I,hi,hI⟩ := step K h
    exact ⟨I,hi,.inl hI⟩

theorem trichotomy [Fintype V] [Fintype U] (F : SimpleGraph U) {v : ℝ} (h : Works F v)
    (G : SimpleGraph V) (hm : 0 < m) :
    (Fintype.card V)^m ≤ hitCount G Finset.univ m ⌊(m:ℝ)^v⌋₊ + m^2*(Fintype.card V)^(m-1) +
      copies F G * (m^Fintype.card U * (Fintype.card V)^(m-Fintype.card U)) := by
  let Z := (Finset.univ : Finset V)
  let r := ⌊(m:ℝ)^v⌋₊
  let A := Finset.univ.filter (DrawHit G Z m r)
  have hs : (Finset.univ : Finset (Fin m → Z)) ⊆ (A ∪ repeats Z m) ∪ sampled F G m := by
    intro a _
    by_cases hi : Function.Injective a
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    let e : Fin m ↪ V := ⟨fun i => (a i).val,fun _ _ he => hi (Subtype.ext he)⟩
    let K := G.comap e
    by_cases hf : Nonempty (F ↪g K)
    · obtain ⟨f⟩ := hf
      apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨fun u => e (f u),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,e.injective.comp f.injective,fun _ _ => f.map_adj_iff.symm⟩,
        Finset.mem_biUnion.mpr ⟨⇑f,Finset.mem_univ _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,fun _ => rfl⟩⟩⟩
    have hr : r ≤ homNum K := Nat.floor_le_of_le (h.2 m hm K hf)
    obtain ⟨I,hi,hI⟩ := homWitness K r hr
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,I.map e,by rwa [Finset.card_map],?_,?_⟩))
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨i,rfl⟩
    · rcases hI with hI|hI
      · left
        intro x hx y hy hne
        obtain ⟨i,hx₁,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j,hy₁,rfl⟩ := Finset.mem_map.mp hy
        exact hI hx₁ hy₁ (fun h => hne (congrArg _ h))
      · right
        intro x hx y hy hne
        obtain ⟨i,hx₁,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j,hy₁,rfl⟩ := Finset.mem_map.mp hy
        exact hI hx₁ hy₁ (fun h => hne (congrArg _ h))
  have h₁ := (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add (le_refl _) (repeatCount Z m))) (sampledCount F G m)))
  simpa [hitCount,A,Z,r] using h₁

theorem manyCopies [Fintype U] (F : SimpleGraph U) {v : ℝ} (h : Works F v)
    (G : SimpleGraph (Fin n)) (hm : 0 < m) (hf : Fintype.card U ≤ m)
    (hn : 4*m^2 < n) (hh : 2 * hitCount G Finset.univ m ⌊(m:ℝ)^v⌋₊ < n^m) :
    n^Fintype.card U ≤ 4*m^Fintype.card U * copies F G := by
  have h₁ := trichotomy F h G hm
  rw [Fintype.card_fin] at h₁
  have hp : 0 < n := by omega
  have h₂ : 4*(m^2*n^(m-1)) ≤ n^m := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ hn.le).trans ?_
    rw [← pow_succ',Nat.sub_add_cancel hm]
  have h₃ : n^m ≤ 4 * (copies F G * (m^Fintype.card U * n^(m-Fintype.card U))) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^(m-Fintype.card U) by positivity)
  rw [← pow_add,Nat.add_sub_of_le hf]
  exact h₃.trans_eq (by ring)

theorem parameters {v : ℝ} (hv : 0 < v) (f m₀ : ℕ) (hf : 2 ≤ f) :
    ∃ b : ℝ, 2 ≤ b ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∃ m : ℕ,
      m₀ ≤ m ∧ f ≤ m ∧ (m:ℝ)^(-v/2) ≤ γ ∧ 4*(m:ℝ)^f * γ^b ≤ 1 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/v)
  let a := l + m₀ + f
  let b := (a+1)*f+2
  refine ⟨(b:ℝ),by exact_mod_cast (by dsimp [b];omega : 2 ≤ b),?_⟩
  intro γ hγ hγ'
  have htwo : (2:ℝ) ≤ γ⁻¹ := by rw [← one_div,le_div_iff₀ hγ]; linarith
  let m := ⌈γ⁻¹ ^ a⌉₊
  have hml : γ⁻¹ ^ a ≤ (m:ℝ) := Nat.le_ceil _
  have hpow : (2:ℝ)^a ≤ (m:ℝ) := (pow_le_pow_left₀ (by norm_num) htwo _).trans hml
  have hm : 2^a ≤ m := by exact_mod_cast hpow
  have ham := (Nat.lt_two_pow_self (n := a)).trans_le hm
  have hmf : f ≤ m := by dsimp [a] at ham; omega
  refine ⟨m,by dsimp [a] at ham; omega,hmf,?_,?_⟩
  · have he : 1 ≤ (a:ℝ) * (v/2) := by
      have h := (div_lt_iff₀ hv).mp hl
      have h' : (l:ℝ) ≤ a := by exact_mod_cast (by unfold a;omega : l ≤ a)
      nlinarith
    have ht := Real.rpow_le_rpow (by positivity) hml (show 0 ≤ v/2 by positivity)
    rw [← Real.rpow_natCast_mul (by positivity)] at ht
    have hb : γ⁻¹ ≤ (m:ℝ)^(v/2) := by
      refine le_trans ?_ ht
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ γ⁻¹) he
    rw [neg_div,Real.rpow_neg (by positivity)]
    simpa using one_div_le_one_div_of_le (inv_pos.mpr hγ) hb
  · have hu : (m:ℝ) ≤ γ⁻¹ ^ (a+1) := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ γ⁻¹ ^ a by positivity)
      change (m:ℝ) < _ at h
      rw [pow_succ]
      nlinarith [one_le_pow₀ (by linarith : 1 ≤ γ⁻¹) (n := a)]
    rw [Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu f) (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans ?_
    unfold b
    rw [← pow_mul,inv_pow,pow_add,← mul_assoc,mul_assoc 4,inv_mul_cancel₀ (by positivity)]
    nlinarith

theorem weaken {x y t s : ℝ} {G : SimpleGraph V} {X : Finset V} (h : RestrictionIn G X x t)
    (hxy : x ≤ y) (hst : s ≤ t) : RestrictionIn G X y s := by
  obtain ⟨Y,hy,hY,hs⟩ := h
  have step (H : SimpleGraph V) (ha : Sparse H x Y) : Sparse H y Y :=
    fun v hv => (ha _ hv).trans (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
  exact ⟨Y,hy,hst.trans hY,hs.imp (step _) (step _)⟩

theorem singleton (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) {x w : ℝ} (hx : 0 ≤ x)
    (hw : w ≤ 1) : RestrictionIn G Finset.univ x w := by
  let v : Fin n := ⟨0,hn⟩
  refine ⟨{v},Finset.subset_univ _,by simpa [sz],Or.inl ?_⟩
  simpa [Sparse,degIn,trace,sz,Finset.filter_singleton] using hx

end SixVertexEH.Draws

namespace SixVertexEH
variable {U : Type}
/-- Lemma 3.5. The polynomial counting alternative follows from EH. -/
theorem lem_3_5 [Fintype U] (F : SimpleGraph U)
    (hyp : EH F ∧
      2 ≤ Fintype.card U) :
    ∃ b : ℝ, Viral F b := by
  obtain ⟨⟨c,hc,he⟩,hf⟩ := hyp
  let v := min c 1
  have hv : 0 < v := lt_min hc zero_lt_one
  have hh : Works F v := by
    refine ⟨hv,fun n hn G hg => ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (min_le_left ..)).trans (he n hn G hg)
  obtain ⟨m₀,h₀⟩ := lem_3_4 v ⟨hv,min_le_right ..⟩
  obtain ⟨b,hb,hp⟩ := Draws.parameters hv _ m₀ hf
  refine ⟨b,hb,?_⟩
  intro γ hγ hγ' n hn G
  obtain ⟨m,hm,hmf,ht,hb'⟩ := hp γ hγ hγ'
  have hm' : 0 < m := by omega
  have hmn : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have hsmall : 4*(m:ℝ)^2 * γ^b ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hmn hf) (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) hb'
  by_cases hx : RestrictionIn G Finset.univ γ (γ^b*n)
  · exact .inl hx
  right
  have hgt : 1 < γ^b*n := lt_of_not_ge (fun hw => hx (Draws.singleton G hn hγ.le hw))
  have hn' : 4*m^2 < n := by
    have h : 4*(m:ℝ)^2 < n := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ γ^b)
      exact hsmall.trans_lt (by rwa [mul_comm (n:ℝ)])
    exact_mod_cast h
  have hno : ¬ RestrictionIn G Finset.univ ((m:ℝ)^(-v/2)) (sz (Finset.univ : Finset (Fin n))/(m:ℝ)^2) := by
    intro h
    apply hx
    apply Draws.weaken h ht
    simp only [sz,Finset.card_univ,Fintype.card_fin]
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [show 0 ≤ γ^b*(n:ℝ)*(m:ℝ)^2 by positivity]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hd := h₀ m hm n G Finset.univ Finset.univ_nonempty hno
  rw [Finset.card_univ,Fintype.card_fin] at hd
  have hcopy := Draws.manyCopies F hh G hm' hmf hn' hd
  have hcopy' : (n:ℝ)^Fintype.card U ≤ 4*(m:ℝ)^Fintype.card U * copies F G := by
    exact_mod_cast hcopy
  calc
    _ ≤ γ^b*(4*(m:ℝ)^Fintype.card U * copies F G) :=
      mul_le_mul_of_nonneg_left hcopy' (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm (γ^b)]
      exact mul_le_of_le_one_left (by positivity) hb'

end SixVertexEH

namespace SixVertexEH.LeafStep
variable {U V W : Type} {F : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}
  {p : U}

/-- Complete an induced embedding with one prescribed new leaf. -/
theorem extend (ha : AddsLeaf F H p) (f : F ↪g G) (z : W)
    (hd : ∀ u, z ≠ f u) (hc : ∀ u, G.Adj z (f u) ↔ u = p) :
    Nonempty (H ↪g G) := by
  obtain ⟨i,a,_,hall,hcross⟩ := ha
  let b : Option U → V := fun o => o.elim a i
  let c : Option U → W := fun o => o.elim z f
  have hb : Function.Surjective b := by
    intro w
    rcases hall w with rfl | ⟨u,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some u,rfl⟩
  have hi : Function.Injective c := by
    rintro (_|x) (_|y) he
    · rfl
    · exact (hd _ he).elim
    · exact (hd _ he.symm).elim
    · exact congrArg some (f.injective he)
  have hrel : ∀ x y, G.Adj (c x) (c y) ↔ H.Adj (b x) (b y) := by
    rintro (_|x) (_|y)
    · simp
    · exact (hc y).trans (hcross y).symm
    · rw [G.adj_comm,H.adj_comm]
      exact (hc x).trans (hcross x).symm
    · exact f.map_adj_iff.trans i.map_adj_iff.symm
  choose r hr using hb
  have hir : Function.Injective r := Function.LeftInverse.injective (g := b) hr
  refine ⟨⟨⟨c ∘ r, hi.comp hir⟩, ?_⟩⟩
  intro x y
  change G.Adj (c (r x)) (c (r y)) ↔ H.Adj x y
  rw [hrel,hr,hr]

/-- Choose many placements agreeing off p. Their evaluation at p is injective. -/
theorem pin [Fintype U] [Fintype W] [Nonempty W] (p : U) {a : ℝ}
    (h : a * (Fintype.card W : ℝ) ^ Fintype.card U ≤ copies F G) :
    ∃ (g : {u // u ≠ p} → W) (X : Finset W), a * Fintype.card W ≤ sz X ∧
      ∀ x ∈ X, ∃ f : F ↪g G, f p = x ∧ ∀ u : {u // u ≠ p}, f u.val = g u := by
  let R := Draws.placements F G
  let key := fun f : U → W => fun u : {u // u ≠ p} => f u.val
  let B := (Finset.univ : Finset ({u // u ≠ p} → W))
  have hu : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨p⟩
  have htot : B.card • (a * (Fintype.card W : ℝ)) ≤ ∑ _f ∈ R, (1:ℝ) := by
    unfold B
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_subtype_compl (fun u => u = p),
      Fintype.card_subtype_eq,nsmul_eq_mul,Nat.cast_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [← Nat.sub_add_cancel hu,pow_succ] at h
    refine le_trans ?_ h
    change _ ≤ a * _
    exact le_of_eq (by ring)
  obtain ⟨g,_,hg⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := key) (fun _ _ => Finset.mem_univ _) (show B.Nonempty from Finset.univ_nonempty) htot
  let T := R.filter (fun f => key f = g)
  let ev := fun f : U → W => f p
  have hi : Set.InjOn ev (T : Set (U → W)) := by
    intro f hf f' hf' he
    funext u
    by_cases h : u = p
    · subst u
      exact he
    · exact congrFun ((Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hf').2.symm) ⟨u,h⟩
  refine ⟨g,T.image ev,?_,?_⟩
  · rw [sz,Finset.card_image_of_injOn hi]
    simpa [T] using hg
  · intro x hx
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hf
    obtain ⟨hinj,hrel⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨⟨⟨f,hinj⟩,fun {u v} => (hrel u v).symm⟩,rfl,fun u => congrFun hg u⟩

/-- Vertices outside the closed neighborhoods of a small family of pins. -/
theorem clean [Fintype W] [Fintype U] (g : U → W) {y : ℝ}
    (hG : Sparse G y Finset.univ) (hy : 1 ≤ y * Fintype.card W) :
    ∃ Y : Finset W, (1-2*Fintype.card U*y)*Fintype.card W ≤ sz Y ∧
      ∀ z ∈ Y, ∀ u, z ≠ g u ∧ ¬ G.Adj z (g u) := by
  let E := fun u => insert (g u) (trace G (g u) Finset.univ)
  let T := Finset.univ.biUnion E
  have hE (u : U) : sz (E u) ≤ 2*y*Fintype.card W := by
    have h := hG (g u) (Finset.mem_univ _)
    simp only [degIn,sz,Finset.card_univ] at h
    have hb : (E u).card ≤ (trace G (g u) Finset.univ).card + 1 :=
      Finset.card_insert_le ..
    unfold sz
    exact (Nat.cast_le.mpr hb).trans (by push_cast; linarith)
  have hT : sz T ≤ Fintype.card U * (2*y*Fintype.card W) := by
    calc
      _ ≤ ((∑ u, (E u).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ u, sz (E u) := by simp [sz]
      _ ≤ ∑ _u : U, 2*y*Fintype.card W := Finset.sum_le_sum fun u _ => hE u
      _ = _ := by simp
  refine ⟨Tᶜ,?_,?_⟩
  · have he : sz Tᶜ + sz T = Fintype.card W := by
      unfold sz
      exact_mod_cast Finset.card_compl_add_card T
    linarith
  · intro z hz u
    have h : z ∉ E u := fun he => Finset.mem_compl.mp hz
      (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ u,he⟩)
    simpa [E,trace,G.adj_comm (g u)] using h

end SixVertexEH.LeafStep
namespace SixVertexEH
variable {U V : Type}
/-- Lemma 3.6. Sparse orientation of the leaf extension step. -/
theorem lem_3_6 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (b : ℝ)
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
    LargePair G Finset.univ (y ^ (4 * b) * n) ((1 - 2 * Fintype.card U * y) * n) := by
  obtain ⟨_,⟨q,hq⟩,ha,hviral,hy,hyf,hny,hfree,hs⟩ := hyp
  have hf : (1:ℝ) ≤ Fintype.card U := by
    exact_mod_cast (show 1 ≤ Fintype.card U from Fintype.card_pos_iff.mpr ⟨p⟩)
  have hy' := (le_div_iff₀ (by positivity)).mp hyf
  have hye : y ≤ 1/4 := by nlinarith
  have hny' : 1 ≤ y*(n:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hy).mp hny
  have hn : 1 ≤ n := by
    by_contra! hn
    rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at hny'
    norm_num at hny'
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hγ : y^4 ≤ 1/2 := by
    exact (pow_le_pow_left₀ hy.le hye 4).trans (by norm_num)
  have hpow : (y^4)^b = y^(4*b) := by
    simpa using (Real.rpow_natCast_mul hy.le 4 b).symm
  rcases hviral.2 _ (by positivity) hγ n hn G with hr|hc
  · exact .inl (by rwa [← hpow])
  rw [hpow] at hc
  have hc' : y^(4*b) * (Fintype.card (Fin n):ℝ)^Fintype.card U ≤ copies F G := by simpa using hc
  obtain ⟨g,X,hX,he⟩ := LeafStep.pin p hc'
  obtain ⟨Y,hY,hc'⟩ := LeafStep.clean g hs (by simpa using hny')
  rw [Fintype.card_fin] at hX hY
  refine .inr ⟨X,Y,Finset.subset_univ _,Finset.subset_univ _,?_,hX,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hyx
    obtain ⟨f,rfl,heq⟩ := he x hx
    have h := (hc' _ hyx ⟨q,hq.ne.symm⟩).2
    rw [← heq] at h
    exact h (f.map_adj_iff.mpr hq)
  · have hle : (Fintype.card {u // u ≠ p} : ℝ) ≤ Fintype.card U := by
      exact_mod_cast Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun u => u ≠ p))
    exact le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) hy.le) _) (Nat.cast_nonneg _)) hY
  · intro x hx z hz hadj
    obtain ⟨f,rfl,heq⟩ := he x hx
    apply hfree
    apply LeafStep.extend ha f z
    · intro u
      by_cases h : u = p
      · exact h.symm ▸ hadj.ne.symm
      · exact (heq ⟨u,h⟩).symm ▸ (hc' _ hz ⟨u,h⟩).1
    · intro u
      constructor
      · intro h
        by_contra hn
        apply (hc' _ hz ⟨u,hn⟩).2
        rwa [← heq]
      · rintro rfl
        exact hadj.symm

end SixVertexEH
