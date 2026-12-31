import Proof06

-- Source Bundles.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Split
variable {V : Type} {G : SimpleGraph V} {X Y T : Finset V} {r : V → V}
  {i j : V} {Q : Finset (Finset V)}

def fiber (X : Finset V) (r : V → V) (i : V) := X.filter (fun v => r v = i)

namespace QuotientOn

theorem own (h : QuotientOn G X Y r) (hi : i ∈ Y) : i ∈ fiber X r i :=
  Finset.mem_filter.mpr ⟨h.sub hi,h.fixed _ hi⟩

theorem separated (X : Finset V) (r : V → V) (hne : i ≠ j) :
    Disjoint (fiber X r i) (fiber X r j) :=
  Finset.disjoint_left.mpr fun _ hv hw =>
    hne ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)

theorem across (h : QuotientOn G X Y r) (hne : i ≠ j) {u v : V}
    (hu : u ∈ fiber X r i) (hv : v ∈ fiber X r j) : G.Adj u v ↔ G.Adj i j := by
  obtain ⟨hu',hu₁⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv',hv₁⟩ := Finset.mem_filter.mp hv
  rw [← hu₁,← hv₁] at hne ⊢
  exact h.pair _ hu' _ hv' hne

theorem smaller (h : QuotientOn G X Y r) (hy : 2 ≤ Y.card) (_hi : i ∈ Y) :
    fiber X r i ⊂ X := by
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne hy i
  exact ⟨Finset.filter_subset _ _,fun hs => Finset.disjoint_left.mp
    (separated X r hne) (h.own hj) (hs (h.sub hj))⟩

theorem total (h : QuotientOn G X Y r) :
    X.card = ∑ i ∈ Y, (fiber X r i).card := by
  have he : Y.biUnion (fiber X r) = X := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hi).1
    · exact fun hv => Finset.mem_biUnion.mpr ⟨r v,h.into _ hv,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  exact (congrArg Finset.card he).symm.trans
    (Finset.card_biUnion (fun _ _ _ _ hij => separated X r hij))

theorem count (h : QuotientOn G X Y r) (T : Finset V)
    (ht : T = Y.filter (fun i => 2 ≤ (fiber X r i).card)) :
    X.card ≤ Y.card + ∑ i ∈ T, (fiber X r i).card := by
  have hs : T ⊆ Y := ht.le.trans (Finset.filter_subset _ _)
  have hv : ∑ i ∈ Y \ T, (fiber X r i).card ≤ ∑ _i ∈ Y \ T, (1:ℕ) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    by_contra! hl
    exact hn (ht.ge (Finset.mem_filter.mpr ⟨hi,hl⟩))
  rw [h.total,← Finset.sum_sdiff hs]
  apply Nat.add_le_add_right
  refine hv.trans ?_
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_le_card Finset.sdiff_subset

end QuotientOn

/-- A collection of disjoint nonsingletons with constant adjacency across pairs. -/
structure Bundle (G : SimpleGraph V) (X : Finset V) (Q : Finset (Finset V)) : Prop where
  sub : ∀ A ∈ Q, A ⊆ X
  big : ∀ A ∈ Q, 2 ≤ A.card
  sep : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B
  pair : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
    (G.Adj a b ↔ G.Adj c d)

theorem merge (h : QuotientOn G X Y r) (T : Finset V) {P : V → Finset (Finset V)}
    (hP : ∀ i ∈ T, Bundle G (fiber X r i) (P i)) :
    Bundle G X (T.biUnion P) ∧ (T.biUnion P).card = ∑ i ∈ T, (P i).card := by
  have hs (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) (A) (ha : A ∈ P i) (B) (hb : B ∈ P j) :
      Disjoint A B := Disjoint.mono ((hP i hi).sub _ ha) ((hP j hj).sub _ hb)
        (QuotientOn.separated X r hne)
  refine ⟨⟨?_,?_,?_,?_⟩,Finset.card_biUnion ?_⟩
  · intro A ha
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    exact ((hP i hi).sub _ ha).trans (Finset.filter_subset _ _)
  · intro A ha
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    exact (hP i hi).big _ ha
  · intro A ha B hb hab
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : i = j
    · subst j;exact (hP i hi).sep A ha B hb hab
    · exact hs _ hi _ hj he _ ha _ hb
  · intro A ha B hb hab
    obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : i = j
    · subst j;exact (hP i hi).pair A ha B hb hab
    intro a ha' b hb' c hc d hd
    have hu := (hP i hi).sub A ha
    have hv := (hP j hj).sub B hb
    exact (h.across he (hu ha') (hv hb')).trans (h.across he (hu hc) (hv hd)).symm
  · intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro A ha hb
    obtain ⟨a,hA⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ((hP i hi).big A ha))
    exact Finset.disjoint_left.mp (hs i hi j hj hij A ha A hb) hA hA

end SixVertexEH.Split
end
end

-- Source Reserve.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Split
variable {V : Type} {G : SimpleGraph V} {X R Y C D : Finset V} {r : V → V} {i : V}

/-- One earlier representative per level. Those complete to the current
block form a clique, and those anticomplete to it form an independent set. -/
structure Reserve (G : SimpleGraph V) (R X C D : Finset V) : Prop where
  sub : X ⊆ R
  left : C ⊆ R
  right : D ⊆ R
  clique : G.IsClique C
  stable : G.IsIndepSet D
  sep : Disjoint C X
  sep' : Disjoint D X
  full : CompleteTo G C X
  empty : Anticomplete G D X

theorem child (h : QuotientOn G X Y r) (hy : 2 ≤ Y.card) (_hi : i ∈ Y)
    (hc : Reserve G R X C D) :
    ∃ C' D', Reserve G R (fiber X r i) C' D' ∧ C'.card+D'.card = C.card+D.card+1 := by
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne hy i
  have hjx := h.sub hj
  have hn : j ∉ fiber X r i := fun h' => Finset.disjoint_left.mp
    (QuotientOn.separated X r hne) (h.own hj) h'
  have hs : fiber X r i ⊆ X := Finset.filter_subset _ _
  have hs₁ := hc.sep.mono_right hs
  have hs₂ := hc.sep'.mono_right hs
  have hfull := Layouts.fullSub hc.full (Finset.Subset.refl _) hs
  have hempty : Anticomplete G D (fiber X r i) := fun u hu v hv => hc.empty _ hu _ (hs hv)
  by_cases he : G.Adj j i
  · have hjc : j ∉ C := fun hv => Finset.disjoint_left.mp hc.sep hv hjx
    refine ⟨insert j C,D,⟨hs.trans hc.sub,Finset.insert_subset (hc.sub hjx) hc.left,hc.right,
      ?_,hc.stable,Finset.disjoint_insert_left.mpr ⟨hn,hs₁⟩,hs₂,?_,hempty⟩,?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl|hu₁ <;> rcases Finset.mem_insert.mp hv with rfl|hv₁
      · exact (huv rfl).elim
      · exact (hc.full _ hv₁ _ hjx).symm
      · exact hc.full _ hu₁ _ hjx
      · exact hc.clique hu₁ hv₁ huv
    · intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact (h.across hne (h.own hj) hv).mpr he
      · exact hfull u hu v hv
    · rw [Finset.card_insert_of_notMem hjc];omega
  · have hjd : j ∉ D := fun hv => Finset.disjoint_left.mp hc.sep' hv hjx
    refine ⟨C,insert j D,⟨hs.trans hc.sub,hc.left,Finset.insert_subset (hc.sub hjx) hc.right,
      hc.clique,?_,hs₁,Finset.disjoint_insert_left.mpr ⟨hn,hs₂⟩,hfull,?_⟩,?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl|hu₁ <;> rcases Finset.mem_insert.mp hv with rfl|hv₁
      · exact (huv rfl).elim
      · exact fun h => hc.empty _ hv₁ _ hjx h.symm
      · exact hc.empty _ hu₁ _ hjx
      · exact hc.stable hu₁ hv₁ huv
    · intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact mt (h.across hne (h.own hj) hv).mp he
      · exact hempty u hu v hv
    · rw [Finset.card_insert_of_notMem hjd];omega

end SixVertexEH.Split
end
end

-- Source TreeBound.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Split
variable {V : Type} {G : SimpleGraph V} {L R X Y C D : Finset V} {u : ℕ}

/-- Keep track of the representatives passed over on the way down the tree.
Their number bounds the charge for each level even on unary branches. -/
theorem pay (hu : ∀ Y ⊆ L, PrimeOn G Y → Y.card ≤ u)
    (hL : X ⊆ L) (hx : 2 ≤ X.card) (hc : Reserve G R X C D) :
    ∃ Q : Finset (Finset V), Bundle G X Q ∧
      X.card + u*(C.card+D.card) ≤ u*(2*homOn G R+1)*Q.card := by
  induction X using Finset.strongInductionOn generalizing C D with
  | _ X ih =>
    obtain ⟨Y,hy,hp,r,h⟩ := quotient G X hx
    have hY := hu Y (h.sub.trans hL) hp
    let T := Y.filter (fun i => 2 ≤ (fiber X r i).card)
    have hs := h.count T rfl
    by_cases ht : T.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty,add_zero] at hs
      have h₁ := LocalTest.homBound hc.left (.inl hc.clique)
      have h₂ := LocalTest.homBound hc.right (.inr hc.stable)
      have hh : Bundle G X {X} := by
        refine ⟨?_,?_,?_,?_⟩
        · simp
        · simpa using hx
        · simp
        · simp
      refine ⟨_,hh,?_⟩
      rw [Finset.card_singleton,mul_one]
      have hl : C.card+D.card ≤ 2*homOn G R := by omega
      rw [mul_add u (2*homOn G R),mul_one,add_comm _ u]
      exact Nat.add_le_add (hs.trans hY) (Nat.mul_le_mul_left _ hl)
    have step (i : V) : ∃ A : Finset (Finset V), i ∈ T →
        Bundle G (fiber X r i) A ∧
        (fiber X r i).card + u*(C.card+D.card+1) ≤ u*(2*homOn G R+1)*A.card := by
      by_cases hi : i ∈ T
      swap
      · exact ⟨∅,fun h => (hi h).elim⟩
      obtain ⟨hi',hf⟩ := Finset.mem_filter.mp hi
      obtain ⟨C',D',hc',he⟩ := child h hy hi' hc
      obtain ⟨A,ha,hu⟩ := ih _ (h.smaller hy hi') ((Finset.filter_subset _ _).trans hL) hf hc'
      rw [he] at hu
      exact ⟨A,fun _ => ⟨ha,hu⟩⟩
    choose P hP using step
    obtain ⟨hQ,hcard⟩ := merge h T (P:=P) (fun i hi => (hP i hi).1)
    refine ⟨_,hQ,?_⟩
    have hh := Finset.sum_le_sum (s:=T) (fun i hi => (hP i hi).2)
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,← hcard] at hh
    refine le_trans ?_ hh
    have hv : u*(C.card+D.card+1) ≤ T.card*(u*(C.card+D.card+1)) :=
      Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ht)
    rw [mul_add u _ 1,mul_one] at hv ⊢
    omega

end SixVertexEH.Split
end
end

-- Source Ends.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Split
variable {V : Type} {G : SimpleGraph V} {X R P : Finset V} {Q : Finset (Finset V)} {p : V}

/-- A pin adjacent just to the two ends of an induced four-vertex path. -/
def NoEnds (G : SimpleGraph V) (R P : Finset V) : Prop :=
  ∀ p ∈ P, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
    G.Adj p a → ¬ G.Adj p b → ¬ G.Adj p c → G.Adj p d →
    G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d → False

def Seen (G : SimpleGraph V) (p : V) (A : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, G.Adj p u ∧ ¬ G.Adj p v

theorem few (h : NoEnds G R P) (hp : p ∈ P) (hb : Bundle G R Q)
    (hq : ∀ A ∈ Q, Seen G p A) (hh : 1 ≤ homOn G R) : Q.card ≤ homOn G R ^ 2 := by
  by_cases hc : 2 ≤ Q.card
  swap
  · exact (show Q.card ≤ 1 by omega).trans (one_le_pow₀ hh)
  choose u hu v hv he hn using fun i : Q => hq i.val i.property
  let Z := G.comap u
  have hu' (i : Q) := hb.sub _ i.property (hu i)
  have hv' (i : Q) := hb.sub _ i.property (hv i)
  have hm : homNum Z ≤ homOn G R := by
    let f : Z ↪g subgraphOn G R :=
      ⟨⟨fun i => ⟨u i,hu' i⟩,by
        intro i j hij
        have h' : u i = u j := congrArg (fun v : R => v.val) hij
        by_contra hn
        exact Finset.disjoint_left.mp (hb.sep _ i.property _ j.property
          (fun h => hn (Subtype.ext h))) (hu i) (h'.symm ▸ hu j)⟩,by intro a b;rfl⟩
    exact Reduction.homNum_le_embedding f
  have hz : Avoids Z (pathGraph 4) := by
    rintro ⟨f⟩
    have heq (i j : Fin 4) (hij : i ≠ j) (a) (ha : a ∈ (f i).val) (b) (hb' : b ∈ (f j).val) :
        G.Adj a b ↔ (pathGraph 4).Adj i j :=
      (hb.pair _ (f i).property _ (f j).property
        (fun h => hij (f.injective (Subtype.ext h))) _ ha _ hb' _ (hu (f i)) _ (hu (f j))).trans
        f.map_adj_iff
    exact h p hp _ (hu' (f 0)) _ (hv' (f 1)) _ (hv' (f 2)) _ (hu' (f 3))
      (he _) (hn _) (hn _) (he _)
      ((heq 0 1 (by decide) _ (hu _) _ (hv _)).mpr (by simp [pathGraph_adj]))
      ((heq 1 2 (by decide) _ (hv _) _ (hv _)).mpr (by simp [pathGraph_adj]))
      ((heq 2 3 (by decide) _ (hv _) _ (hu _)).mpr (by simp [pathGraph_adj]))
      (mt (heq 0 2 (by decide) _ (hu _) _ (hv _)).mp (by simp [pathGraph_adj]))
      (mt (heq 0 3 (by decide) _ (hu _) _ (hu _)).mp (by simp [pathGraph_adj]))
      (mt (heq 1 3 (by decide) _ (hv _) _ (hu _)).mp (by simp [pathGraph_adj]))
  obtain ⟨_,h₁,h₂⟩ := lem_2_2 Z ⟨by simpa using hc,hz⟩
  simpa using (h₁.trans h₂).trans (Nat.pow_le_pow_left hm 2)

theorem charge (h : NoEnds G R P) (hb : Bundle G X Q) (hx : X ⊆ R)
    (hi : Set.InjOn (fun x => trace G x P) (X:Set V)) (hh : 1 ≤ homOn G R) :
    Q.card ≤ P.card*homOn G R ^ 2 := by
  let F (p) := Q.filter (Seen G p)
  have he (p) (hp : p ∈ P) : (F p).card ≤ homOn G R ^ 2 := by
    have hs : F p ⊆ Q := Finset.filter_subset _ _
    refine few h hp ⟨fun A ha => (hb.sub A (hs ha)).trans hx,fun A ha => hb.big A (hs ha),
      fun A ha B hb' => hb.sep A (hs ha) B (hs hb'),
      fun A ha B hb' => hb.pair A (hs ha) B (hs hb')⟩
      (fun A ha => (Finset.mem_filter.mp ha).2) hh
  have hs : Q ⊆ P.biUnion F := by
    intro A ha
    obtain ⟨a,ha',b,hb',hab⟩ := Finset.one_lt_card.mp (hb.big A ha)
    obtain ⟨p,hp,hu⟩ := Rows.distinguish (G := G) (P := P) (u := a) (v := b)
      (fun e => hab (hi (hb.sub _ ha ha') (hb.sub _ ha hb') e))
    refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨ha,?_⟩⟩
    rcases hu with h|h
    · exact ⟨a,ha',b,hb',h⟩
    · exact ⟨b,hb',a,ha',h⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum he).trans_eq (by simp)))

end SixVertexEH.Split
end
end

-- Source PrimePick.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}
namespace Split
variable {G : SimpleGraph V} {R P X : Finset V} {e r : V}

theorem lossPos (hp : 1 ≤ P.card) (hh : 1 ≤ homOn G R) : 0 < primeLoss G R P := by
  unfold primeLoss
  positivity

/-- Select a maximum-sized prime subset. Only the exclusion of the path
with both ends marked by a pin is used. -/
theorem select (h : NoEnds G R P) (hp : 1 ≤ P.card) (hh : 1 ≤ homOn G R)
    (hx : X ⊆ R) (hx' : 1 ≤ X.card) (hi : Set.InjOn (fun x => trace G x P) (X:Set V)) :
    ∃ Y ⊆ X, X.card ≤ Y.card*primeLoss G R P ∧ PrimeOn G Y := by
  let S := X.powerset.filter (PrimeOn G)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hx'
  have ht : {u} ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),?_⟩
    intro M hm hc
    have h := Finset.card_le_card hm.1
    rw [Finset.card_singleton] at h
    omega
  obtain ⟨Y,hy,hm⟩ := Finset.exists_max_image S Finset.card ⟨_,ht⟩
  obtain ⟨hY,hpY⟩ := Finset.mem_filter.mp hy
  refine ⟨Y,Finset.mem_powerset.mp hY,?_,hpY⟩
  by_cases hc : 2 ≤ X.card
  swap
  · have hn : 1 ≤ Y.card := by simpa using hm _ ht
    exact (show X.card ≤ 1 by omega).trans (Nat.mul_pos hn (lossPos hp hh))
  have hu' (A) (ha : A ⊆ X) (hA : PrimeOn G A) : A.card ≤ Y.card :=
    hm A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,hA⟩)
  have hr : Reserve G R X ∅ ∅ := by
    exact ⟨hx,Finset.empty_subset _,Finset.empty_subset _,by simp,by simp,by simp,by simp,
      by simp [CompleteTo],by simp [Anticomplete]⟩
  obtain ⟨Q,hQ,hq⟩ := pay hu' (Finset.Subset.refl _) hc hr
  simp only [Finset.card_empty,mul_zero,add_zero] at hq
  have hs := charge h hQ hx hi hh
  refine hq.trans ?_
  calc
    _ ≤ Y.card*(4*homOn G R+2)*(P.card*homOn G R^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hs
    _ = _ := by unfold primeLoss; ring

theorem noEndsPent (h : Avoids G pentagonLeaf) (hm : Marker G R P e r) : NoEnds G R P := by
  intro p hp a ha b hb c hc d hd hpa hpb hpc hpd hab hbc hcd hac had hbd
  obtain ⟨_,_,_,_,_,_,he,hn,_⟩ := hm
  exact h (Copy.toPentagonLeaf hpa hpb hpc hpd (he _ hp).symm hab hac had
    (fun h => hn _ ha h.symm) hbc hbd (fun h => hn _ hb h.symm) hcd
    (fun h => hn _ hc h.symm) (fun h => hn _ hd h.symm))

end Split

/-- Lemma 7.2. Prime selection from rows of distinct trace, allowing tiny outputs. -/
theorem lem_7_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X : Finset V)
    (hyp : TraceSetting G pentagonLeaf R P e r ∧
      X ⊆ R ∧
      1 ≤ X.card ∧
      Set.InjOn (fun x => trace G x P) (X : Set V)) :
    ∃ Y ⊆ X, sz X / primeLoss G R P ≤ sz Y ∧ (3 < Y.card → PrimeOn G Y) := by
  obtain ⟨h,hx,hx',hi⟩ := hyp
  obtain ⟨Y,hy,hY,hp⟩ := Split.select (Split.noEndsPent h.free h.marker) h.pins h.rows hx hx' hi
  refine ⟨Y,hy,?_,fun _ => hp⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Split.lossPos h.pins h.rows)),sz,sz]
  exact_mod_cast hY

end SixVertexEH
end
end

-- Source PathRows.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.PathSix
variable {V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r a b c p : V}

theorem noTriple (h : Avoids G sixPath) (hm : Marker G R P e r) (hp : p ∈ P)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hpa : G.Adj p a) (hpb : ¬ G.Adj p b) (hpc : ¬ G.Adj p c)
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.Adj a c := by
  by_contra hac
  obtain ⟨_,_,_,_,_,her,he,hn,hr,hrp⟩ := hm
  exact h (Copy.toSixPath her.symm (hrp p hp) (hr _ ha) (hr _ hb) (hr _ hc)
    (he _ hp) (hn _ ha) (hn _ hb) (hn _ hc) hpa hpb hpc hab hac hbc)

theorem noEnds (h : Avoids G sixPath) (hm : Marker G R P e r) : Split.NoEnds G R P := by
  intro p hp a ha b hb c hc d hd hpa hpb hpc hpd hab hbc hcd hac had hbd
  exact hac (noTriple h hm hp ha hb hc hpa hpb hpc hab hbc)

def missed (G : SimpleGraph V) (Y : Finset V) (p : V) := Y.filter (fun u => ¬ G.Adj p u)

theorem misses (h : Avoids G sixPath) (hm : Marker G R P e r)
    (hy : Y ⊆ R) (hY : PrimeOn G Y) (hp : p ∈ P) (hn : ∃ u ∈ Y, G.Adj p u) :
    G.IsIndepSet (missed G Y p) := by
  have eqOn (a) (ha : a ∈ Y) (he : G.Adj p a) {u v}
      (hu : u ∈ missed G Y p) (hv : v ∈ missed G Y p) (huv : G.Adj u v) :
      G.Adj a u ↔ G.Adj a v := by
    obtain ⟨hu',hn⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv',hn'⟩ := Finset.mem_filter.mp hv
    exact ⟨fun ha' => noTriple h hm hp (hy ha) (hy hu') (hy hv') he hn hn' ha' huv,
      fun ha' => noTriple h hm hp (hy ha) (hy hv') (hy hu') he hn' hn ha' huv.symm⟩
  intro b hb c hc hbc he
  let M := (missed G Y p).filter (fun u =>
    ∀ a ∈ Y, G.Adj p a → (G.Adj a b ↔ G.Adj a u))
  have hb' : b ∈ M := Finset.mem_filter.mpr ⟨hb,fun _ _ _ => Iff.rfl⟩
  have hc' : c ∈ M := Finset.mem_filter.mpr ⟨hc,fun a ha he' => eqOn a ha he' hb hc he⟩
  have hs : M ⊆ missed G Y p := Finset.filter_subset _ _
  have hm' : ModuleOn G Y M := by
    refine ⟨hs.trans (Finset.filter_subset _ _),?_⟩
    intro v hv hv'
    by_cases he : G.Adj p v
    · by_cases ht : G.Adj v b
      · exact .inl (fun u hu => ((Finset.mem_filter.mp hu).2 v hv he).mp ht)
      · exact .inr (fun u hu => mt ((Finset.mem_filter.mp hu).2 v hv he).mpr ht)
    · right
      intro u hu hvu
      have hv'' : v ∈ missed G Y p := Finset.mem_filter.mpr ⟨hv,he⟩
      exact hv' (Finset.mem_filter.mpr ⟨hv'',fun a ha he' =>
        ((Finset.mem_filter.mp hu).2 a ha he').trans (eqOn a ha he' (hs hu) hv'' hvu.symm)⟩)
  have hM := hY M hm' (Finset.one_lt_card.mpr ⟨b,hb',c,hc',hbc⟩)
  obtain ⟨u,hu,ha⟩ := hn
  exact (Finset.mem_filter.mp (hs (hM.ge hu))).2 ha

theorem primeSmall (h : Avoids G sixPath) (hm : Marker G R P e r)
    (hy : Y ⊆ R) (hY : PrimeOn G Y) (hi : Set.InjOn (fun x => trace G x P) (Y:Set V)) :
    Y.card ≤ 1 + P.card * homOn G R := by
  let T := P.filter (fun p => ∃ v ∈ Y, G.Adj p v)
  let S := T.biUnion (missed G Y)
  have hs : S.card ≤ P.card * homOn G R := by
    refine Finset.card_biUnion_le.trans ?_
    have h₁ (p) (hp : p ∈ T) : (missed G Y p).card ≤ homOn G R := by
      obtain ⟨hp',hn⟩ := Finset.mem_filter.mp hp
      exact LocalTest.homBound ((show missed G Y p ⊆ Y from Finset.filter_subset _ _).trans hy)
        (.inr (misses h hm hy hY hp' hn))
    refine (Finset.sum_le_sum h₁).trans ?_
    simp only [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have ht (v) (hv : v ∈ Y \ S) : trace G v P = T := by
    obtain ⟨hv',hn⟩ := Finset.mem_sdiff.mp hv
    ext p
    constructor
    · intro hp
      obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp',v,hv',he.symm⟩
    · intro hp
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,?_⟩
      by_contra h
      exact hn (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hv',fun e => h e.symm⟩⟩)
  have hu : (Y \ S).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hi (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 ((ht a ha).trans (ht b hb).symm)
  have hy' : Y ⊆ (Y \ S) ∪ S := by
    intro v hv
    by_cases h : v ∈ S
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,h⟩)
  exact (Finset.card_le_card hy').trans ((Finset.card_union_le ..).trans (Nat.add_le_add hu hs))

end SixVertexEH.PathSix
end
end

-- Source PathEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V : Type} {G : SimpleGraph V} {H : SimpleGraph U} {R P : Finset V}
  {e r : V}

namespace Rows

def base (G : SimpleGraph V) (R P : Finset V) := 2 + P.card + homOn G R

theorem small (h : TraceSetting G H R P e r) :
    4 ≤ base G R P ∧ P.card ≤ base G R P ∧ homOn G R ≤ base G R P := by
  have h₁ := h.pins
  have h₂ := h.rows
  unfold base
  omega

theorem lossBound (h : TraceSetting G H R P e r) : primeLoss G R P ≤ (base G R P)^5 := by
  obtain ⟨h₁,h₂,h₃⟩ := small h
  let b := base G R P
  have hc : 4*homOn G R+2 ≤ b^2 := by
    have hu : homOn G R+2 ≤ b := by unfold b base;omega
    exact (show 4*homOn G R+2 ≤ 4*b by omega).trans (by rw [sq];exact Nat.mul_le_mul_right _ h₁)
  exact (Nat.mul_le_mul (Nat.mul_le_mul hc h₂) (Nat.pow_le_pow_left h₃ 2)).trans_eq (by
    unfold b; ring)

theorem ofBound {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ R P e r,
      TraceSetting G H R P e r → ∀ X ⊆ R, 1 ≤ X.card →
      Set.InjOn (fun x => trace G x P) (X:Set (Fin n)) → X.card ≤ (base G R P)^t) :
    TraceCondition H t := by
  refine ⟨by exact_mod_cast ht,?_⟩
  intro n G hf R P e r hm
  obtain ⟨X,hx,he,hi⟩ := LocalTest.representatives G R P
  suffices hh : X.card ≤ (base G R P)^t by
    rw [Real.rpow_natCast,sz,← he,sz]
    unfold base at hh
    exact_mod_cast hh
  have hl : 1 ≤ (base G R P)^t := one_le_pow₀ (by unfold base;omega)
  by_cases hp : 1 ≤ P.card
  swap
  · have hp' : P = ∅ := Finset.card_eq_zero.mp (by omega)
    exact le_trans (Finset.card_le_one.mpr (fun _ ha _ hb => hi ha hb (by simp [trace,hp']))) hl
  by_cases hc : 1 ≤ X.card
  · have hr := homPos G ((Finset.card_pos.mp hc).mono hx)
    exact h _ G R P e r ⟨hf,hm,hp,hr⟩ X hx hc hi
  · omega

end Rows

theorem PathSix.tracesBound : TraceCondition sixPath (7:ℕ) := by
  apply Rows.ofBound (by decide)
  intro n G R P e r h X hx hc hi
  obtain ⟨Y,hy,hY,hp⟩ := Split.select (noEnds h.free h.marker) h.pins h.rows hx hc hi
  have hh := primeSmall h.free h.marker (hy.trans hx) hp
    (fun _ ha _ hb he => hi (hy ha) (hy hb) he)
  have h' : 1+P.card*homOn G R ≤ (Rows.base G R P)^2 := by
    unfold Rows.base
    nlinarith
  exact hY.trans ((Nat.mul_le_mul (hh.trans h') (Rows.lossBound h)).trans_eq (by ring))

theorem sixPath_eh : EH sixPath := by
  apply Rows.applyLeaf 5 4 3 _ _ (by decide) ⟨_,PathSix.tracesBound⟩
    Select.sixPathIndex_eh Select.sixPath_mix <;> unfold sixPath <;> decide +kernel

/-- Theorem 9.1. The tree E, the bird, and the path on six vertices. -/
theorem thm_9_1 : EH graphE ∧ EH bird ∧ EH sixPath :=
  ⟨graphE_eh,bird_eh,sixPath_eh⟩

end SixVertexEH
end
end

-- Source Projected.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Rows
variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph U}
  {A B P X Y Z R : Finset V} {F : Finset (Finset V)} {a b x : V}
  {η : ℝ} {m n : ℕ}

theorem subRow (G : SimpleGraph V) (X : Finset V) (h : Y ⊆ Z) :
    traces G X Y = (traces G X Z).image (fun t => t ∩ Y) := by
  have he (v : V) : trace G v Z ∩ Y = trace G v Y := by
    ext p
    simp only [Finset.mem_inter,trace,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun hv => ⟨⟨h hv.1,hv.2⟩,hv.1⟩⟩
  unfold traces
  rw [Finset.image_image]
  simp only [Function.comp_def,he]

theorem projected (hf : F ⊆ traces G A Y) (hz : Z ⊆ Y) :
    F.image (fun t => t ∩ Z) ⊆ traces G A Z := by
  rw [subRow G A hz]
  exact Finset.image_mono _ hf

theorem traceMember (G : SimpleGraph V) {Y : Finset V} (hx : x ∈ Y) (a : V) :
    x ∈ trace G a Y ↔ G.Adj x a := by
  simp only [trace,Finset.mem_filter,hx,true_and]
  rw [G.adj_comm]

theorem agree (hx : x ∈ Y) (he : trace G a Y = trace G b Y) : G.Adj x a ↔ G.Adj x b := by
  rw [← traceMember G hx,← traceMember G hx,he]

theorem equalSize (he : (trace G a Y).card = (trace G b Y).card)
    (hn : trace G a Y ≠ trace G b Y) :
    ∃ x ∈ Y, G.Adj x a ∧ ¬ G.Adj x b := by
  obtain ⟨x,ha,hb⟩ := Finset.not_subset.mp (fun hs => hn (Finset.eq_of_subset_of_card_le hs he.ge))
  have hx := Count.traceSub G a Y ha
  exact ⟨x,hx,(traceMember G hx a).mp ha,mt (traceMember G hx b).mpr hb⟩

theorem coReps (hf : F ⊆ traces G A Y) :
    ∃ T ⊆ A, T.card = F.card ∧ Set.InjOn (fun v => trace G v Y) (T:Set V) ∧
      ∀ v ∈ T, trace G v Y ∈ F := by
  obtain ⟨T,ht,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f:=fun v => trace G v Y) (A:Set V) F (fun _ h => Finset.mem_image.mp (hf h))
  exact ⟨T,ht,(Finset.card_image_of_injOn hi).symm.trans (congrArg Finset.card he),hi,
    fun _ hv => he.le (Finset.mem_image_of_mem _ hv)⟩

theorem repBound (X : Finset V) (f : V → W)
    (h : ∀ T ⊆ X, Set.InjOn f (T:Set V) → T.card ≤ n) : (X.image f).card ≤ n := by
  obtain ⟨T,ht,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f:=f) (X:Set V) (X.image f) (fun _ h => Finset.mem_image.mp h)
  rw [← he,Finset.card_image_of_injOn hi]
  exact h T ht hi

theorem classes {T : Finset W} (X : Finset V) (f : V → W)
    (hf : ∀ v ∈ X, f v ∈ T) (ht : T.card ≤ m)
    (h : ∀ A ⊆ X, (∀ u ∈ A, ∀ v ∈ A, f u = f v) → A.card ≤ n) : X.card ≤ m*n := by
  by_contra! hn
  obtain ⟨u,_,hu⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    ((Nat.mul_le_mul_right n ht).trans_lt hn)
  exact hu.not_ge (h _ (Finset.filter_subset _ _) (fun _ ha _ hb =>
    (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))

theorem groups (X : Finset V) (f : V → W) (hm : (X.image f).card ≤ m)
    (h : ∀ A ⊆ X, (∀ u ∈ A, ∀ v ∈ A, f u = f v) → A.card ≤ n) : X.card ≤ m*n :=
  classes X f (fun _ hv => Finset.mem_image_of_mem _ hv) hm h

theorem bySize (X : Finset V) (G : SimpleGraph V) (hy : Y ⊆ P)
    (h : ∀ A ⊆ X, (∀ u ∈ A, ∀ v ∈ A, (trace G u Y).card = (trace G v Y).card) →
      A.card ≤ n) : X.card ≤ (P.card+1)*n :=
  classes (T:=Finset.range (P.card+1)) X (fun v => (trace G v Y).card)
    (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_card ((Count.traceSub G v Y).trans hy)))) (by simp) h

theorem worksBound (h : Works H η) (hs : X ⊆ R)
    (hn : ∀ f : H ↪g G, (∀ i, f i ∈ X) → False) :
    X.card ≤ ⌊(homOn G R:ℝ)^(1/η)⌋₊ := by
  rcases X.eq_empty_or_nonempty with he|hx
  · simp [he]
  let i : subgraphOn G X ↪g G := ⟨⟨Subtype.val,Subtype.val_injective⟩,by intro a b;rfl⟩
  have hf : Avoids (subgraphOn G X) H := fun ⟨f⟩ => hn (i.comp f) (fun u => (f u).property)
  have : Nonempty X := hx.to_subtype
  have hb := Reduction.boundHost _ _ _ h hf
  rw [Fintype.card_coe] at hb
  have hη := h.1
  apply Nat.le_floor
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
    (hb.trans (Nat.cast_le.mpr (homMono G hs))) (by positivity : 0 ≤ 1/η))
  rw [← Real.rpow_mul (by positivity),mul_one_div_cancel hη.ne',Real.rpow_one]

end SixVertexEH.Rows
end
end

-- Source Roof.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Roof
variable {V : Type} {G : SimpleGraph V} {R P : Finset V} {a b c d e r p x y : V}

theorem square (h : TraceSetting G houseLeaf R P e r)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hp : p ∈ P)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hpc : ¬ G.Adj p c)
    (hpd : ¬ G.Adj p d) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d)
    (hab : G.Adj a b) (had : G.Adj a d) (hcb : G.Adj c b)
    (hcd : G.Adj c d) : False := by
  obtain ⟨_,_,_,_,_,her,hEP,herow,hrrow,hrp⟩ := h.marker
  have hea := herow _ ha
  have heb := herow _ hb
  have hec := herow _ hc
  have hed := herow _ hd
  have hep := hEP _ hp
  exact h.free (Copy.toHouseLeaf hpa hpd hpc hpb (hep).symm had hac hab (fun h => hea h.symm)
    (hcd).symm (fun h => hbd h.symm) (fun h => hed h.symm) hcb (fun h => hec h.symm) (fun h => heb h.symm))

theorem opposite (h : TraceSetting G houseLeaf R P e r)
    (ha : a ∈ R) (hb : b ∈ R)
    (hx : x ∈ P) (hy : y ∈ P)
    (hab : G.Adj a b) (hxa : G.Adj x a) (hxb : ¬ G.Adj x b)
    (hya : ¬ G.Adj y a) (hyb : G.Adj y b) : ¬ G.Adj x y := by
  intro hxy
  obtain ⟨_,_,_,_,_,her,hEP,herow,hrrow,hrp⟩ := h.marker
  have hea := herow _ ha
  have heb := herow _ hb
  have hex := hEP _ hx
  have hey := hEP _ hy
  have hra := hrrow _ ha
  have hrb := hrrow _ hb
  have hrx := hrp _ hx
  have hry := hrp _ hy
  exact h.free (Copy.toHouseLeaf hex hea heb hey her hxa hxb hxy (fun h => hrx h.symm)
    hab (fun h => hya h.symm) (fun h => hra h.symm) (hyb).symm (fun h => hrb h.symm) (fun h => hry h.symm))

theorem triple (h : TraceSetting G houseLeaf R P e r)
    (_ha : a ∈ R) (_hb : b ∈ R) (_hc : c ∈ R)
    (_hp : p ∈ P) (_hx : x ∈ P) (_hy : y ∈ P)
    (hab : G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c)
    (hpx : ¬ G.Adj p x) (hpy : ¬ G.Adj p y) (hxy : ¬ G.Adj x y)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hpc : G.Adj p c)
    (hxa : G.Adj x a) (hxb : ¬ G.Adj x b) (hxc : G.Adj x c)
    (hya : ¬ G.Adj y a) (hyb : G.Adj y b) (hyc : ¬ G.Adj y c) : False := by
  exact h.free (Copy.toHouseLeaf (hab).symm (fun h => hxb h.symm) hbc (hpb).symm
    (hyb).symm (hxa).symm hac (hpa).symm (fun h => hya h.symm) hxc
    (fun h => hpx h.symm) hxy (hpc).symm (fun h => hyc h.symm) hpy)

theorem path (h : TraceSetting G houseLeaf R P e r)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hp : p ∈ P) (hx : x ∈ P)
    (hab : G.Adj a b) (hac : ¬ G.Adj a c) (hbc : G.Adj b c)
    (hpx : ¬ G.Adj p x) (hpa : G.Adj p a) (hpb : G.Adj p b)
    (hpc : ¬ G.Adj p c) (hxa : G.Adj x a) (hxb : ¬ G.Adj x b)
    (hxc : ¬ G.Adj x c) : False := by
  obtain ⟨_,_,_,_,_,her,hEP,herow,hrrow,hrp⟩ := h.marker
  have hea := herow _ ha
  have heb := herow _ hb
  have hec := herow _ hc
  have hep := hEP _ hp
  have hex := hEP _ hx
  exact h.free (Copy.toHouseLeaf (hab).symm (fun h => hxb h.symm) (fun h => heb h.symm)
    (hpb).symm hbc (hxa).symm (fun h => hea h.symm) (hpa).symm hac (hex).symm
    (fun h => hpx h.symm) hxc hep hec hpc)

end SixVertexEH.Roof
end
end

-- Source Roofs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Roof
variable {V : Type} {G : SimpleGraph V} {R A B P Y Z : Finset V} {p a b e r : V}
  {F : Finset (Finset V)}

/-- Every nonedge of a block has equal bits at this pin. -/
def ConstantOnMisses (G : SimpleGraph V) (A : Finset V) (p : V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b → G.Adj p a → G.Adj p b

theorem joining (h : TraceSetting G houseLeaf R P e r)
    (ha : A ⊆ R) (hb : B ⊆ R) (hp : p ∈ P) (hc : CompleteTo G A B) :
    ConstantOnMisses G A p ∨ ConstantOnMisses G B p := by
  by_contra! hbad
  unfold ConstantOnMisses at hbad
  push Not at hbad
  obtain ⟨⟨a,h₁,c,h₂,hac,hpa,hpc⟩,⟨b,h₃,d,h₄,hbd,hpb,hpd⟩⟩ := hbad
  exact square h (ha h₁) (hb h₃) (ha h₂) (hb h₄) hp hpa hpb hpc hpd hac hbd
    (hc _ h₁ _ h₃) (hc _ h₁ _ h₄) (hc _ h₂ _ h₃) (hc _ h₂ _ h₄)

theorem cliqueBound (ha : A ⊆ R) (hc : ∀ p ∈ Y, ConstantOnMisses G A p) :
    (traces G A Y).card ≤ homOn G R := by
  obtain ⟨T,ht,he,hi⟩ := LocalTest.representatives G A Y
  rw [← he]
  refine LocalTest.homBound (ht.trans ha) (.inl ?_)
  intro u hu v hv hn
  by_contra h
  apply hn
  apply hi hu hv
  ext p
  by_cases hp : p ∈ Y
  · rw [Rows.traceMember G hp,Rows.traceMember G hp]
    exact ⟨hc p hp _ (ht hu) _ (ht hv) h,
      hc p hp _ (ht hv) _ (ht hu) (fun e => h e.symm)⟩
  · simp [trace,hp]

theorem reconstruct (hf : F ⊆ traces G A Y) (hg : F ⊆ traces G B Y) (hz : Z ⊆ Y) :
    F.card ≤ (traces G A Z).card * (traces G B (Y \ Z)).card := by
  let f (W : Finset V) := (W ∩ Z,W ∩ (Y \ Z))
  have h (W) (hw : W ∈ F) : W = (f W).1 ∪ (f W).2 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (hf hw)
    ext p
    simp only [f,trace,Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro W hw
    exact Finset.mem_product.mpr ⟨Rows.projected hf hz (Finset.mem_image_of_mem _ hw),
      Rows.projected hg Finset.sdiff_subset (Finset.mem_image_of_mem _ hw)⟩
  · intro U hu W hw he
    exact (h U hu).trans ((congrArg (fun t : Finset V × Finset V => t.1 ∪ t.2) he).trans
      (h W hw).symm)

end Roof
variable {V : Type}

/-- Lemma 8.3. The corresponding estimate for complete pairs. -/
theorem lem_8_3 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (A B Y : Finset V)
    (F : Finset (Finset V))
    (hyp : TraceSetting G houseLeaf R P e r ∧
      A ⊆ R ∧
      B ⊆ R ∧
      Y ⊆ P ∧
      Disjoint A B ∧
      CompleteTo G A B ∧
      F ⊆ traces G A Y ∧
      F ⊆ traces G B Y) :
    F.card ≤ homOn G R ^ 2 := by
  obtain ⟨h,ha,hb,hy,_,hc,hf,hg⟩ := hyp
  let Z := Y.filter (Roof.ConstantOnMisses G A)
  have h₁ := Roof.cliqueBound (Y:=Z) (G:=G) ha (fun p hp => (Finset.mem_filter.mp hp).2)
  have h₂ : (traces G B (Y \ Z)).card ≤ homOn G R := by
    apply Roof.cliqueBound hb
    intro p hp
    obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
    exact (Roof.joining h ha hb (hy hp') hc).resolve_left
      (fun h => hn (Finset.mem_filter.mpr ⟨hp',h⟩))
  rw [sq]
  exact (Roof.reconstruct hf hg (show Z ⊆ Y from Finset.filter_subset _ _)).trans
    (Nat.mul_le_mul h₁ h₂)

end SixVertexEH
end
end

-- Source Projection.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Roof
variable {V : Type} {G : SimpleGraph V} {A B R T P Y : Finset V}
  {e r p q a b c d : V}

def far (G : SimpleGraph V) (Y : Finset V) (p : V) :=
  Y.filter (fun x => ¬ G.Adj p x)

def near (G : SimpleGraph V) (Y : Finset V) (p q : V) :=
  Y.filter (fun x => G.Adj p x ∧ G.Adj q x)

structure Matching (G : SimpleGraph V) (R P A B Y : Finset V) (e r : V) : Prop where
  setting : TraceSetting G houseLeaf R P e r
  left : A ⊆ R
  right : B ⊆ R
  sub : Y ⊆ P
  anti : Anticomplete G A B
  matched : ∀ a ∈ A, ∃ c ∈ B, trace G a Y = trace G c Y

/-- On the nonneighbors of p (including p itself), a fixed-size class
of distinct projected rows seeing p must be independent. -/
theorem projection (h : Matching G R P A B Y e r) (hp : p ∈ Y) (ht : T ⊆ A)
    (htp : ∀ a ∈ T, G.Adj p a) :
    (traces G T (far G Y p)).card ≤ (P.card+1)*homOn G R := by
  obtain ⟨S,hs,he,hi⟩ := LocalTest.representatives G T (far G Y p)
  have hS := hs.trans ht
  rw [← he]
  apply Rows.bySize S G ((show far G Y p ⊆ Y from Finset.filter_subset _ _).trans h.sub)
  intro X hx hc
  refine LocalTest.homBound ((hx.trans hS).trans h.left) (.inr ?_)
  intro a ha b hb hab hed
  have hne : trace G a (far G Y p) ≠ trace G b (far G Y p) :=
    fun he => hab (hi (hx ha) (hx hb) he)
  obtain ⟨x,hx',hxa,hxb⟩ := Rows.equalSize (hc _ ha _ hb) hne
  obtain ⟨y,hy',hyb,hya⟩ := Rows.equalSize (hc _ hb _ ha) hne.symm
  obtain ⟨hxY,hpx⟩ := Finset.mem_filter.mp hx'
  obtain ⟨hyY,hpy⟩ := Finset.mem_filter.mp hy'
  have ha' := hS (hx ha)
  have hb' := hS (hx hb)
  obtain ⟨c,hc',hcY⟩ := h.matched a ha'
  have hxy := opposite h.setting (h.left ha') (h.left hb') (h.sub hxY) (h.sub hyY)
    hed hxa hxb hya hyb
  have hpa := htp a (hs (hx ha))
  exact triple h.setting (h.left ha') (h.left hb') (h.right hc')
    (h.sub hp) (h.sub hxY) (h.sub hyY) hed (h.anti _ ha' _ hc') (h.anti _ hb' _ hc')
    hpx hpy hxy hpa (htp b (hs (hx hb))) ((Rows.agree hp hcY).mp hpa)
    hxa hxb ((Rows.agree hxY hcY).mp hxa) hya hyb (mt (Rows.agree hyY hcY).mpr hya)

structure Opposed (G : SimpleGraph V) (R P : Finset V) (e r p q a b : V) : Prop where
  setting : TraceSetting G houseLeaf R P e r
  left : a ∈ R
  right : b ∈ R
  pin : p ∈ P
  pin' : q ∈ P
  edge : G.Adj a b
  pa : G.Adj p a
  pb : ¬ G.Adj p b
  qa : ¬ G.Adj q a
  qb : G.Adj q b

theorem equality (h : Opposed G R P e r p q a b) (hy : Y ⊆ P) :
    trace G a (near G Y p q) = trace G b (near G Y p q) := by
  ext x
  by_cases he : x ∈ near G Y p q
  swap
  · simp [trace,he]
  obtain ⟨hx,hp,hq⟩ := Finset.mem_filter.mp he
  rw [Rows.traceMember G he,Rows.traceMember G he]
  constructor
  · intro ha
    by_contra hb
    exact opposite h.setting h.left h.right (hy hx) h.pin' h.edge ha hb h.qa h.qb hq.symm
  · intro hb
    by_contra ha
    exact opposite h.setting h.left h.right h.pin (hy hx) h.edge h.pa h.pb ha hb hp

theorem sameColor (h : Opposed G R P e r p q c d) (hy : Y ⊆ P)
    (h₁ : trace G a (far G Y p) = trace G c (far G Y p))
    (h₂ : trace G b (far G Y q) = trace G d (far G Y q))
    (h₃ : trace G a (near G Y p q) = trace G c (near G Y p q)) :
    trace G a Y ∩ trace G b Y ⊆ trace G c Y := by
  intro x hx
  obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
  have hxY := Count.traceSub _ _ _ hxa
  rw [Rows.traceMember G hxY] at hxa hxb ⊢
  by_cases hp : G.Adj p x
  swap
  · exact (Rows.agree (Finset.mem_filter.mpr ⟨hxY,hp⟩ : x ∈ far G Y p) h₁).mp hxa
  by_cases hq : G.Adj q x
  · exact (Rows.agree (Finset.mem_filter.mpr ⟨hxY,hp,hq⟩ : x ∈ near G Y p q) h₃).mp hxa
  have hxd := (Rows.agree (Finset.mem_filter.mpr ⟨hxY,hq⟩ : x ∈ far G Y q) h₂).mp hxb
  by_contra hxc
  exact opposite h.setting h.left h.right h.pin (hy hxY) h.edge h.pa h.pb hxc hxd hp

end SixVertexEH.Roof
end
end

-- Source Colors.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Roof
variable {V : Type} {G : SimpleGraph V} {A B R T P Y : Finset V}
  {e r p q a b c d : V} {η : ℝ} {f : V → V}

theorem privateHouse {v : V} (h : Avoids G houseLeaf) (g : house ↪g G)
    (h₀ : G.Adj (g 0) v) (hv : ∀ i, i ≠ 0 → ¬ G.Adj (g i) v) : False := by
  exact h (Copy.toHouseLeaf
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 0 1))
    (mt g.map_adj_iff.mp (by unfold house;decide : ¬ house.Adj 0 2))
    (mt g.map_adj_iff.mp (by unfold house;decide : ¬ house.Adj 0 3))
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 0 4)) h₀
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 1 2))
    (mt g.map_adj_iff.mp (by unfold house;decide : ¬ house.Adj 1 3))
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 1 4)) (hv 1 (by decide))
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 2 3))
    (mt g.map_adj_iff.mp (by unfold house;decide : ¬ house.Adj 2 4)) (hv 2 (by decide))
    (g.map_adj_iff.mpr (by unfold house;decide : house.Adj 3 4)) (hv 3 (by decide)) (hv 4 (by decide)))

theorem crossEqual (h : Opposed G R P e r p q a b) (h' : Opposed G R P e r p q c d)
    (hy : Y ⊆ P) (had : G.Adj a d) :
    trace G a (near G Y p q) = trace G c (near G Y p q) := by
  have hu : Opposed G R P e r p q a d :=
    ⟨h.setting,h.left,h'.right,h.pin,h.pin',had,h.pa,h'.pb,h.qa,h'.qb⟩
  exact (equality hu hy).trans (equality h' hy).symm

theorem nearBound (hw : Works house η) (hy : Y ⊆ P)
    (h : ∀ a ∈ T, Opposed G R P e r p q a (f a)) :
    (traces G T (near G Y p q)).card ≤ ⌊(homOn G R:ℝ)^(1/η)⌋₊ := by
  obtain ⟨X,hx,he,hi⟩ := LocalTest.representatives G T (near G Y p q)
  have hX (a) (ha : a ∈ X) := h a (hx ha)
  rw [← he]
  apply Rows.worksBound hw (fun a ha => (hX a ha).left)
  intro g hg
  have h₀ := hX _ (hg 0)
  apply privateHouse h₀.setting.free g h₀.edge
  intro i hn he
  exact hn (g.injective (hi (hg i) (hg 0) (crossEqual (hX _ (hg i)) h₀ hy he)))

def MaxColor (G : SimpleGraph V) (T Y : Finset V) (a b : V) : Prop :=
  ∀ c ∈ T, G.Adj a c → (trace G a Y ∩ trace G c Y).card ≤ (trace G a Y ∩ trace G b Y).card

theorem constantBound (hw : Works house η) (hy : Y ⊆ P)
    (h : ∀ a ∈ T, Opposed G R P e r p q a (f a))
    (hm : ∀ a ∈ T, MaxColor G T Y a (f a)) (hp : p ∈ Y)
    (h₁ : ∀ a ∈ T, ∀ b ∈ T, trace G a (far G Y p) = trace G b (far G Y p))
    (h₂ : ∀ a ∈ T, ∀ b ∈ T, trace G (f a) (far G Y q) = trace G (f b) (far G Y q)) :
    T.card ≤ ⌊(homOn G R:ℝ)^(1/η)⌋₊ * homOn G R := by
  apply Rows.classes (T:=traces G T (near G Y p q)) T (fun a => trace G a (near G Y p q))
    (fun a ha => Finset.mem_image_of_mem _ ha) (nearBound hw hy h)
  intro X hx h₃
  refine LocalTest.homBound (fun a ha => (h a (hx ha)).left) (.inr ?_)
  intro a ha c hc _ he
  have h' := h _ (hx ha)
  have hs := sameColor (h _ (hx hc)) hy (h₁ a (hx ha) c (hx hc)) (h₂ a (hx ha) c (hx hc))
    (h₃ a ha c hc)
  have hh : trace G a Y ∩ trace G (f a) Y ⊆ trace G a Y ∩ trace G c Y :=
    Finset.subset_inter Finset.inter_subset_left hs
  have hlt : trace G a Y ∩ trace G (f a) Y ⊂ trace G a Y ∩ trace G c Y := by
    refine ⟨hh,fun hu => ?_⟩
    have hmem := hu (Finset.mem_inter.mpr ⟨(Rows.traceMember G hp a).mpr h'.pa,
      (Rows.traceMember G hp c).mpr (h _ (hx hc)).pa⟩)
    exact h'.pb ((Rows.traceMember G hp _).mp (Finset.mem_inter.mp hmem).2)
  exact (Finset.card_lt_card hlt).not_ge (hm a (hx ha) c (hx hc) he)

end SixVertexEH.Roof
end
end

-- Source AntiGroups.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Roof
variable {V : Type} {G : SimpleGraph V} {A B R T P Y : Finset V}
  {e r p q : V} {η : ℝ} {f : V → V}

def L (G : SimpleGraph V) (R P : Finset V) := (P.card+1)*homOn G R
def N (G : SimpleGraph V) (R : Finset V) (η : ℝ) := ⌊(homOn G R:ℝ)^(1/η)⌋₊

theorem fixedPins (h : Matching G R P A B Y e r) (hw : Works house η)
    (ht : T ⊆ A) (hf : ∀ a ∈ T, f a ∈ A)
    (hh : ∀ a ∈ T, Opposed G R P e r p q a (f a))
    (hm : ∀ a ∈ T, MaxColor G T Y a (f a)) (hp : p ∈ Y) (hq : q ∈ Y) :
    T.card ≤ L G R P * (L G R P * (N G R η * homOn G R)) := by
  have h₁ := projection h hp ht (fun a ha => (hh _ ha).pa)
  apply Rows.classes (T:=traces G T (far G Y p)) T (fun a => trace G a (far G Y p))
    (fun a ha => Finset.mem_image_of_mem _ ha) h₁
  intro U hu he
  have hs : U.image f ⊆ A := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact hf a (hu ha)
  have h₂ := projection h hq hs (by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (hh _ (hu ha)).qb)
  apply Rows.classes (T:=traces G (U.image f) (far G Y q)) U (fun a => trace G (f a) (far G Y q))
    (fun a ha => Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f ha)) h₂
  intro W hw' he'
  have sub := hw'.trans hu
  exact constantBound hw h.sub (fun a ha => hh _ (sub ha))
    (fun a ha b hb => hm _ (sub ha) _ (sub hb)) hp
    (fun a ha b hb => he a (hw' ha) b (hw' hb)) he'

/-- Pick an incident edge of maximum intersection size, together with
two ordered pins distinguishing its endpoints. -/
theorem active (h : Matching G R P A B Y e r) (hw : Works house η)
    (ht : T ⊆ A)
    (hi : Set.InjOn (fun a => trace G a Y) (T:Set V))
    (he : ∀ a ∈ T, ∀ b ∈ T, (trace G a Y).card = (trace G b Y).card)
    (hh : ∀ a ∈ T, ∃ b ∈ T, G.Adj a b) :
    T.card ≤ P.card^2 * (L G R P * (L G R P * (N G R η * homOn G R))) := by
  have step (a : V) : ∃ b p q, a ∈ T → b ∈ T ∧ p ∈ Y ∧ q ∈ Y ∧
      Opposed G R P e r p q a b ∧ MaxColor G T Y a b := by
    by_cases ha : a ∈ T
    swap
    · exact ⟨a,a,a,fun h => (ha h).elim⟩
    obtain ⟨b,hb,hab⟩ := hh _ ha
    obtain ⟨c,hc,hm⟩ := Finset.exists_max_image (T.filter (G.Adj a))
      (fun c => (trace G a Y ∩ trace G c Y).card) ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩⟩
    obtain ⟨hc',hac⟩ := Finset.mem_filter.mp hc
    have hn : trace G a Y ≠ trace G c Y := fun eq => hac.ne (hi ha hc' eq)
    obtain ⟨p,hp,hpa,hpc⟩ := Rows.equalSize (he a ha c hc') hn
    obtain ⟨q,hq,hqc,hqa⟩ := Rows.equalSize (he c hc' a ha) hn.symm
    exact ⟨c,p,q,fun _ => ⟨hc',hp,hq,⟨h.setting,h.left (ht ha),h.left (ht hc'),h.sub hp,
      h.sub hq,hac,hpa,hpc,hqa,hqc⟩,fun _ hb had => hm _ (Finset.mem_filter.mpr ⟨hb,had⟩)⟩⟩
  choose f p q hs using step
  have hY := Finset.card_le_card h.sub
  refine Rows.classes (T:=Y ×ˢ Y) T (fun a => (p a,q a))
    (fun _ ha => Finset.mem_product.mpr ⟨(hs _ ha).2.1,(hs _ ha).2.2.1⟩)
    (by rw [Finset.card_product,sq];exact Nat.mul_le_mul hY hY) ?_
  intro X hx hc
  rcases X.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  refine fixedPins h hw (hx.trans ht) (f:=f) (fun u hu => ht (hs u (hx hu)).1)
    ?_ ?_ (hs a (hx ha)).2.1 (hs a (hx ha)).2.2.1
  · intro u hu
    obtain ⟨hp,hq⟩ := Prod.mk.inj (hc u hu a ha)
    rw [← hp,← hq]
    exact (hs _ (hx hu)).2.2.2.1
  · exact fun u hu b hb => (hs _ (hx hu)).2.2.2.2 b (hx hb)

theorem countMatching (h : Matching G R P A B Y e r) (hw : Works house η)
    (hi : Set.InjOn (fun a => trace G a Y) (A:Set V)) :
    A.card ≤ (P.card+1) * (homOn G R +
      P.card^2 * (L G R P * (L G R P * (N G R η * homOn G R)))) := by
  apply Rows.bySize A G h.sub
  intro T ht he
  let S := T.filter (fun a => ∃ b ∈ T, G.Adj a b)
  have hs : S ⊆ T := Finset.filter_subset _ _
  have hh (a) (ha : a ∈ S) : ∃ b ∈ S, G.Adj a b := by
    obtain ⟨ha',b,hb,hab⟩ := Finset.mem_filter.mp ha
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,a,ha',hab.symm⟩,hab⟩
  have hS := active h hw (hs.trans ht)
    (fun _ hu _ hv => hi (ht (hs hu)) (ht (hs hv)))
    (fun u hu v hv => he u (hs hu) v (hs hv)) hh
  have h₁ : (T \ S).card ≤ homOn G R := by
    refine LocalTest.homBound (Finset.sdiff_subset.trans (ht.trans h.left)) (.inr ?_)
    intro a ha b hb _ hab
    obtain ⟨ha',hn⟩ := Finset.mem_sdiff.mp ha
    exact hn (Finset.mem_filter.mpr ⟨ha',b,(Finset.mem_sdiff.mp hb).1,hab⟩)
  rw [← Finset.card_sdiff_add_card_eq_card hs]
  exact Nat.add_le_add h₁ hS

end SixVertexEH.Roof
end
end

-- Source AntiEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}
namespace Roof
variable {G : SimpleGraph V} {A B R P Y : Finset V} {η : ℝ} {e r : V}

theorem simplifyCount (h : TraceSetting G houseLeaf R P e r) (hw : Works house η) :
    (P.card+1) * (homOn G R +
      P.card^2 * (L G R P * (L G R P * (N G R η * homOn G R)))) ≤
      (Rows.base G R P)^10*N G R η := by
  let u := Rows.base G R P
  have hu : 4 ≤ u := (Rows.small h).1
  have hp : P.card + 1 ≤ u := by unfold u Rows.base;omega
  have hh : homOn G R ≤ u := (Rows.small h).2.2
  have hη := hw.1
  have hN : 1 ≤ N G R η := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast h.rows) (by positivity))
  have hl : L G R P ≤ u^2 := by rw [sq];exact Nat.mul_le_mul hp hh
  have ht : P.card^2*(L G R P*(L G R P*(N G R η*homOn G R))) ≤ u^7*N G R η :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (show P.card ≤ u by omega) 2)
      (Nat.mul_le_mul hl (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ hh)))).trans_eq (by ring)
  have ht' : homOn G R ≤ u^7*N G R η :=
    hh.trans ((Nat.le_self_pow (by decide : 7 ≠ 0) u).trans (Nat.le_mul_of_pos_right _ hN))
  have h₂ : 2 ≤ u^2 := (show 2 ≤ u by omega).trans (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul hp (Nat.add_le_add ht' ht)).trans
    (by rw [← two_mul]; exact (Nat.mul_le_mul_left u (Nat.mul_le_mul_right _ h₂)).trans_eq (by unfold u;ring))

end Roof

/-- Lemma 8.2. A family of traces realized on both sides of an anticomplete pair. -/
theorem lem_8_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ)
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
    sz F ≤ (sz P + homOn G R + 2) ^ (10 + 1 / η) := by
  obtain ⟨h,hw,ha,hb,hy,_,he,hf,hg⟩ := hyp
  obtain ⟨T,ht,hh,hi,hT⟩ := Rows.coReps hf
  have hm : Roof.Matching G R P T B Y e r :=
    ⟨h,ht.trans ha,hb,hy,fun _ hu => he _ (ht hu),by
      intro a ha'
      obtain ⟨b,hb',he⟩ := Finset.mem_image.mp (hg (hT _ ha'))
      exact ⟨b,hb',he.symm⟩⟩
  have hc := (Roof.countMatching hm hw hi).trans (Roof.simplifyCount h hw)
  rw [hh] at hc
  let u := sz P + homOn G R + 2
  have hu : 0 < u := by unfold u sz; positivity
  have heq : (Rows.base G R P:ℝ) = u := by unfold Rows.base u sz;push_cast;ring
  have hη := hw.1
  have hl : (Roof.N G R η:ℝ) ≤ u^(1/η) :=
    (Nat.floor_le (by positivity : 0 ≤ (homOn G R:ℝ)^(1/η))).trans
      (Real.rpow_le_rpow (by positivity) (by unfold u;linarith [Count.nn P]) (by positivity))
  refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,heq,Real.rpow_add hu]
  norm_num
  rw [one_div] at hl
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end SixVertexEH
end
end

-- Source FreePins.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type} {G : SimpleGraph V} {R D P Y : Finset V} {F : Finset (Finset V)}
  {p : V}

/-- Every assignment on D occurs above each of the specified traces on Y. -/
def FreePins (G : SimpleGraph V) (R Y D : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ t ∈ F, ∀ S ⊆ D, ∃ v ∈ R, trace G v Y = t ∧ trace G v D = S

namespace FreePins

theorem realized (h : FreePins G R Y D F) : F ⊆ traces G R Y := by
  intro t ht
  obtain ⟨v,hv,he,_⟩ := h t ht ∅ (Finset.empty_subset _)
  exact Finset.mem_image.mpr ⟨v,hv,he⟩

theorem project (h : FreePins G R Y D F) {Z : Finset V} (hz : Z ⊆ Y) :
    FreePins G R Z D (F.image (fun t => t ∩ Z)) := by
  intro t ht S hs
  obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨v,hv,rfl,he⟩ := h _ ht' S hs
  refine ⟨v,hv,?_,he⟩
  ext p
  simp only [Finset.mem_inter,trace,Finset.mem_filter]
  exact ⟨fun h => ⟨⟨hz h.1,h.2⟩,h.1⟩,fun hv => ⟨hv.2,hv.1.2⟩⟩

def off (F : Finset (Finset V)) (p : V) := F.filter (p ∉ ·)
def on (F : Finset (Finset V)) (p : V) :=
  (F.filter (p ∈ ·)).image (fun t => t.erase p)

theorem count (F : Finset (Finset V)) (p : V) :
    F.card = (off F p ∪ on F p).card + (off F p ∩ on F p).card := by
  rw [Finset.card_union_add_card_inter]
  unfold on off
  rw [Finset.card_image_of_injOn,add_comm,Finset.card_filter_add_card_filter_not]
  intro s hs t ht he
  exact (Finset.insert_erase (Finset.mem_filter.mp hs).2).symm.trans
    ((congrArg (Insert.insert p) he).trans (Finset.insert_erase (Finset.mem_filter.mp ht).2))

theorem below (h : FreePins G R (insert p Y) D F) (hp : p ∉ Y) :
    FreePins G R Y D (off F p ∪ on F p) := by
  intro t ht S hs
  have he : ∃ W ∈ F, W.erase p = t := by
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨ht,hn⟩ := Finset.mem_filter.mp h
      exact ⟨t,ht,Finset.erase_eq_of_notMem hn⟩
    · obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp h
      exact ⟨W,(Finset.mem_filter.mp hw).1,rfl⟩
  obtain ⟨W,hw,rfl⟩ := he
  obtain ⟨v,hv,rfl,hv'⟩ := h W hw S hs
  refine ⟨v,hv,?_,hv'⟩
  ext x
  by_cases hx : x = p
  · simp [trace,hx,hp]
  · simp [trace,hx]

theorem both (h : FreePins G R (insert p Y) D F) (hp : p ∉ Y) (_hd : p ∉ D) :
    FreePins G R Y (insert p D) (off F p ∩ on F p) := by
  intro t ht S hs
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_inter.mp ht
  obtain ⟨ht,hn⟩ := Finset.mem_filter.mp ht₁
  obtain ⟨W,hw,he⟩ := Finset.mem_image.mp ht₂
  obtain ⟨hw',hw''⟩ := Finset.mem_filter.mp hw
  have hi : insert p t ∈ F := by rw [← he,Finset.insert_erase hw''];exact hw'
  have hs' : S.erase p ⊆ D := fun x hx =>
    (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
  let U := if p ∈ S then insert p t else t
  have hu : U ∈ F := by unfold U;split <;> assumption
  obtain ⟨v,hv,hv',hD⟩ := h _ hu _ hs'
  have hx : G.Adj v p ↔ p ∈ S := by
    have hh : p ∈ trace G v (insert p Y) ↔ p ∈ S := by
      rw [hv'];by_cases hh : p ∈ S <;> simp [U,hh,hn]
    simpa [trace] using hh
  refine ⟨v,hv,?_,?_⟩
  · ext x
    by_cases he : x = p
    · simp [he,hp,hn,trace]
    have hh : x ∈ trace G v (insert p Y) ↔ x ∈ U := by rw [hv']
    by_cases hp' : p ∈ S <;> simpa [trace,U,he,hp'] using hh
  · ext x
    by_cases he : x = p
    · simp [trace,he,hx]
    have hh : x ∈ trace G v D ↔ x ∈ S.erase p := by rw [hD]
    simpa [trace,he] using hh

end FreePins
end SixVertexEH
end
end

-- Source Unpin.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FreePins
variable {V : Type} {G : SimpleGraph V} {R D P Y : Finset V} {F : Finset (Finset V)}
  {k m : ℕ}

def Bound (G : SimpleGraph V) (R P : Finset V) (k m : ℕ) : Prop :=
  ∀ Y D : Finset V, Y ⊆ P → D ⊆ P → Disjoint Y D → D.card = k →
    ∀ F, FreePins G R Y D F → F.card ≤ m

theorem step (h : Bound G R P (k+1) m) (hm : 1 ≤ m) (hy : Y ⊆ P)
    (hd : D ⊆ P) (hs : Disjoint Y D) (hc : D.card = k) (hf : FreePins G R Y D F) :
    F.card ≤ (Y.card+1)*m := by
  induction Y using Finset.induction_on generalizing F with
  | empty =>
    have he : F ⊆ {∅} := by
      intro W hw
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (hf.realized hw)
      simp [trace]
    simpa using (Finset.card_le_card he).trans (by simpa using hm : ({∅} : Finset (Finset V)).card ≤ m)
  | @insert p Y hp ih =>
    obtain ⟨hp',hy'⟩ := Finset.insert_subset_iff.mp hy
    obtain ⟨hn,hs'⟩ := Finset.disjoint_insert_left.mp hs
    have h₁ := ih hy' hs' (hf.below hp)
    have h₂ := h Y (insert p D) hy' (Finset.insert_subset hp' hd)
      (Finset.disjoint_insert_right.mpr ⟨hp,hs'⟩) (by rw [Finset.card_insert_of_notMem hn,hc])
      _ (hf.both hp hn)
    rw [count F p,Finset.card_insert_of_notMem hp,Nat.succ_mul]
    exact Nat.add_le_add h₁ h₂

theorem remove (h : Bound G R P k m) (hm : 1 ≤ m) :
    (traces G R P).card ≤ (P.card+1)^k*m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero,one_mul]
    apply h P ∅ (by rfl) (Finset.empty_subset _) (by simp) rfl
    intro t ht S hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.subset_empty.mp hs]
    exact ⟨v,hv,rfl,by simp [trace]⟩
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    apply ih _ (Nat.mul_pos (by omega) hm)
    intro Y D hy hd hs hc F hf
    exact (step h hm hy hd hs hc hf).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Finset.card_le_card hy) _))

end SixVertexEH.FreePins
end
end
