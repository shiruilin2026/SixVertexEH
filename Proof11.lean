import Proof10

-- Source Intersections.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def color (G : SimpleGraph V) (Y : Finset V) (i : V × V) :=
  miss G Y i.1 ∩ miss G Y i.2

theorem colored : x ∈ color G Y i ↔ x ∈ Y ∧ ¬ G.Adj x i.1 ∧ ¬ G.Adj x i.2 := by
  simp only [color,Finset.mem_inter,omitted]
  tauto

theorem restrictColor (hz : Z ⊆ Y) (G : SimpleGraph V) (i : V × V) :
    color G Z i = color G Y i ∩ Z := by
  ext x
  simp only [colored,Finset.mem_inter]
  exact ⟨fun h => ⟨⟨hz h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem sameOn (h : color G Y i = color G Y j) (hx : x ∈ Y) :
    (¬ G.Adj x i.1 ∧ ¬ G.Adj x i.2) ↔ (¬ G.Adj x j.1 ∧ ¬ G.Adj x j.2) := by
  have he := Finset.ext_iff.mp h x
  simpa [colored,hx] using he

def nonedges (G : SimpleGraph V) (X : Finset V) :=
  (X ×ˢ X).filter fun i => i.1 ≠ i.2 ∧ ¬ G.Adj i.1 i.2

theorem nonedge : i ∈ nonedges G X ↔ i.1 ∈ X ∧ i.2 ∈ X ∧ i.1 ≠ i.2 ∧ ¬ G.Adj i.1 i.2 := by
  simp [nonedges,and_assoc]

def Ticket (G : SimpleGraph V) (X Y : Finset V) (a : V) (t : Option (Finset V × V)) :=
  ∀ b ∈ X, a ≠ b → ¬ G.Adj a b → ∃ C p, t = some (C,p) ∧
    insert p C ⊆ miss G Y a ∧ (color G Y (a,b)).card < (insert p C).card

theorem ticket (hr : Ranks G X Y) (ha : a ∈ X) :
    ∃ t ∈ insert none ((((nonedges G X).image (color G Y)) ×ˢ Y).image some), Ticket G X Y a t := by
  let T := X.filter fun b => a ≠ b ∧ ¬ G.Adj a b
  rcases T.eq_empty_or_nonempty with h₀|ht
  · refine ⟨_,Finset.mem_insert_self ..,fun b hb hn he => ?_⟩
    have hh : b ∈ T := Finset.mem_filter.mpr ⟨hb,hn,he⟩
    simp [h₀] at hh
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image T (fun b => (color G Y (a,b)).card) ht
  obtain ⟨hb,hn,he⟩ := Finset.mem_filter.mp hb
  obtain ⟨p,hp,hpb,hpa⟩ := hr b hb a ha hn.symm
  have ht : color G Y (a,b) ∈ (nonedges G X).image (color G Y) :=
    Finset.mem_image_of_mem _ (nonedge.mpr ⟨ha,hb,hn,he⟩)
  refine ⟨some (color G Y (a,b),p),Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem some (Finset.mem_product.mpr ⟨ht,hp⟩)),?_⟩
  intro c hc hne hnc
  refine ⟨_,_,rfl,Finset.insert_subset (omitted.mpr ⟨hp,hpa⟩) Finset.inter_subset_left,?_⟩
  rw [Finset.card_insert_of_notMem (fun h => (colored.mp h).2.2 hpb)]
  exact Nat.lt_succ_of_le (hm _ (Finset.mem_filter.mpr ⟨hc,hne,hnc⟩))

theorem byColors (hx : X ⊆ R) (hr : Ranks G X Y)
    (hb : ((nonedges G X).image (color G Y)).card ≤ k) :
    X.card ≤ (k*Y.card+1)*homOn G R := by
  refine (charge (k:=homOn G R) X _ (fun t a => Ticket G X Y a t) (fun a ha => ticket hr ha) ?_).trans ?_
  · intro t _ T ht hh
    apply LocalTest.homBound (ht.trans hx)
    left
    intro a ha b hb hn
    by_contra he
    obtain ⟨C,p,ht',hs,hc⟩ := hh a ha b (ht hb) hn he
    obtain ⟨B,q,ht'',hu,_⟩ := hh b hb a (ht ha) hn.symm (fun h => he h.symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ht'.symm.trans ht''))
    exact hc.not_ge (Finset.card_le_card (Finset.subset_inter hs hu))
  · apply Nat.mul_le_mul_right
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_image_le.trans ((Finset.card_product ..).le.trans (Nat.mul_le_mul_right _ hb))

end SixVertexEH.Net
end
end

-- Source Couples.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def PairBits (G : SimpleGraph V) (p q : V) (i : V × V) :=
  ¬ G.Adj p i.1 ∧ G.Adj q i.1 ∧ G.Adj p i.2 ∧ ¬ G.Adj q i.2

structure Group (G : SimpleGraph V) (X Y : Finset V) (p q : V) (S : Finset (V × V)) : Prop where
  pin : p ∈ Y
  other : q ∈ Y
  valid : S ⊆ nonedges G X
  bits : ∀ i ∈ S, PairBits G p q i

namespace Group

theorem left (h : Group G X Y p q S) (hi : i ∈ S) : i.1 ∈ X := (nonedge.mp (h.valid hi)).1
theorem right (h : Group G X Y p q S) (hi : i ∈ S) : i.2 ∈ X := (nonedge.mp (h.valid hi)).2.1
theorem apart (h : Group G X Y p q S) (hi : i ∈ S) : ¬ G.Adj i.1 i.2 :=
  (nonedge.mp (h.valid hi)).2.2.2

theorem sub (h : Group G X Y p q S) (ht : T ⊆ S) : Group G X Y p q T :=
  ⟨h.pin,h.other,ht.trans h.valid,fun _ hi => h.bits _ (ht hi)⟩

theorem forbid (h : TraceSetting G net R P e r) (hp : p ∈ P)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (ha' : ¬ G.Adj p a) (hb' : ¬ G.Adj p b) (hc' : G.Adj p c) (hd' : G.Adj p d)
    (hac : G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : G.Adj b d)
    (hcd : G.Adj c d) : G.Adj a b := by
  by_contra hab
  exact middle h _ hp _ ha _ hc _ hd _ hb ha' hc' hd' hb' hac hcd hbd.symm had hab
    (fun h => hbc h.symm)

theorem matched {k₁ k₂ : V × V} (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S) (hk : k₁ ∈ S) (hl : k₂ ∈ S)
    (h₁ : G.Adj i.1 k₁.2) (h₂ : ¬ G.Adj i.1 k₂.2)
    (h₃ : ¬ G.Adj j.1 k₁.2) (h₄ : G.Adj j.1 k₂.2) : G.Adj i.1 j.1 ↔ G.Adj k₁.2 k₂.2 :=
  ⟨forbid h (hy l.other) (hx (l.right hk)) (hx (l.right hl)) (hx (l.left hi)) (hx (l.left hj))
    (l.bits _ hk).2.2.2 (l.bits _ hl).2.2.2 (l.bits _ hi).2.1 (l.bits _ hj).2.1
    h₁.symm (fun h => h₃ h.symm) (fun h => h₂ h.symm) h₄.symm,
   forbid h (hy l.pin) (hx (l.left hi)) (hx (l.left hj)) (hx (l.right hk)) (hx (l.right hl))
    (l.bits _ hi).1 (l.bits _ hj).1 (l.bits _ hk).2.2.1 (l.bits _ hl).2.2.1 h₁ h₂ h₃ h₄⟩

theorem same (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S)
    (he : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i.1 j.2) :
    G.Adj i.1 j.1 ↔ G.Adj i.2 j.2 := by
  by_cases hn : i = j
  · subst j;simp
  rw [G.adj_comm i.2]
  exact l.matched h hx hy hi hj hj hi (he _ hi _ hj hn) (l.apart hi)
    (l.apart hj) (he _ hj _ hi (Ne.symm hn))

end Group

theorem represent {J : Type} [DecidableEq J] (X : Finset I) (f : I → J)
    (h : ∀ T ⊆ X, Set.InjOn f (T:Set I) → T.card ≤ n) : (X.image f).card ≤ n := by
  obtain ⟨T,ht,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f:=f) (X:Set I) (X.image f) (fun _ h => Finset.mem_image.mp h)
  rw [← he,Finset.card_image_of_injOn hi]
  exact h T ht hi

theorem splitPairs (hr : Ranks G X Y)
    (h : ∀ p q S, Group G X Y p q S → (S.image (color G Y)).card ≤ k) :
    ((nonedges G X).image (color G Y)).card ≤ Y.card*Y.card*k := by
  apply represent
  intro S hs hi
  apply keys (A:=Y) (B:=Y) (PairBits G)
  · intro i h₁
    obtain ⟨ha,hb,hn,_⟩ := nonedge.mp (hs h₁)
    obtain ⟨p,hp,hp',hp''⟩ := hr _ hb _ ha hn.symm
    obtain ⟨q,hq,hq',hq''⟩ := hr _ ha _ hb hn
    exact ⟨p,hp,q,hq,hp'',hq',hp',hq''⟩
  intro p hp q hq T ht he
  rw [← Finset.card_image_of_injOn (f:=color G Y)
    (show Set.InjOn _ (T:Set _) from fun _ hu _ hv => hi (ht hu) (ht hv))]
  exact h p q T ⟨hp,hq,ht.trans hs,he⟩

end SixVertexEH.Net
end
end

-- Source NearColor.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

namespace Group

theorem transfer (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : ¬ G.Adj i.1 j.2) (hz : z ∈ Y) (hp : G.Adj p z) (he : G.Adj z i.1) : G.Adj z j.2 := by
  by_contra h'
  exact hn (opposite h (hx (l.left hi)) (hx (l.right hj)) (hy hz) (hy l.pin)
    he h' (l.bits _ hi).1 (l.bits _ hj).2.2.1 hp.symm)

theorem reverseTransfer (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : ¬ G.Adj i.1 j.2) (hz : z ∈ Y) (hq : G.Adj q z) (he : G.Adj z j.2) : G.Adj z i.1 := by
  by_contra h'
  exact hn (opposite h (hx (l.left hi)) (hx (l.right hj)) (hy l.other) (hy hz)
    (l.bits _ hi).2.1 (l.bits _ hj).2.2.2 h' he hq)

/-- Each nonedge determines the projection on the common neighbors. -/
theorem near (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : ¬ G.Adj i.1 j.2) (hz : z ∈ Y) (hp : G.Adj p z) (hq : G.Adj q z) :
    G.Adj z i.1 ↔ G.Adj z j.2 :=
  ⟨l.transfer h hx hy hi hj hn hz hp,l.reverseTransfer h hx hy hi hj hn hz hq⟩

theorem forbidden {k₁ : V × V} (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hi : i ∈ S) (hj : j ∈ S) (hk : k₁ ∈ S)
    (hz : z ∈ Y) (hn₁ : ¬ G.Adj z i.1) (hn₂ : ¬ G.Adj z i.2)
    (he₁ : G.Adj z j.2) (he₂ : G.Adj z k₁.1)
    (ha : G.Adj i.1 j.2) (hb : G.Adj k₁.1 j.2) (hc : G.Adj k₁.1 i.2)
    (hd : ¬ G.Adj i.1 k₁.1) (he : ¬ G.Adj i.2 j.2) : False :=
  middle h _ (hy hz) _ (hx (l.left hi)) _ (hx (l.right hj)) _ (hx (l.left hk))
    _ (hx (l.right hi)) hn₁ he₁ he₂ hn₂ ha hb.symm hc hd (l.apart hi) (fun h => he h.symm)
end Group

def joint (G : SimpleGraph V) (Y : Finset V) (p q : V) :=
  Y.filter fun z => G.Adj p z ∧ G.Adj q z

theorem nearMem : z ∈ joint G Y p q ↔ z ∈ Y ∧ G.Adj p z ∧ G.Adj q z :=
  Finset.mem_filter

theorem Group.nearFull (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S)
    (ht : Set.InjOn (color G (joint G Y p q)) (S:Set (V × V)))
    (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) : G.Adj i.1 j.2 := by
  by_contra he
  apply hn
  apply ht hi hj
  ext z
  by_cases hz : z ∈ joint G Y p q
  swap
  · simp [colored,hz]
  obtain ⟨h₁,h₂,h₃⟩ := nearMem.mp hz
  have ha := l.near h hx hy hi hi (l.apart hi) h₁ h₂ h₃
  have hb := l.near h hx hy hj hj (l.apart hj) h₁ h₂ h₃
  have hc := l.near h hx hy hi hj he h₁ h₂ h₃
  rw [colored,colored,← ha,hb,hc]

def Missing (G : SimpleGraph V) (i j : V × V) := i ≠ j ∧ ¬ G.Adj i.1 j.1

theorem Group.denseBound (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S)
    (he : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i.1 j.2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      ∃ z ∈ Y, ¬ G.Adj z i.1 ∧ ¬ G.Adj z i.2 ∧ G.Adj z j.2 ∧ G.Adj z k.1) :
    S.card ≤ 3*homOn G R := by
  let N := Missing G
  have hh (i) (hi : i ∈ S) : (S.filter (N i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hij,hn⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,hik,hn'⟩ := Finset.mem_filter.mp hk
    by_contra hjk
    obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := hsep _ hi _ hj _ hk hij hik hjk
    exact l.forbidden h hx hy hi hj hk hz h₁ h₂ h₃ h₄ (he _ hi _ hj hij)
      (he _ hk _ hj (Ne.symm hjk)) (he _ hk _ hi hik.symm) hn'
      (mt (l.same h hx hy hi hj he).mpr hn)
  obtain ⟨T,ht,hc,hd⟩ := thinRelation N S hh
  exact hc.trans (Nat.mul_le_mul_left _ (cliqueIndices Prod.fst
    (fun _ hi => hx (l.left (ht hi))) (fun _ hi _ hj hn =>
      Classical.byContradiction fun hh => hd _ hi _ hj hn ⟨hn,hh⟩)))

end SixVertexEH.Net
end
end

-- Source CommonPins.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def Excludes (G : SimpleGraph V) (Z : Finset V) (i j : V × V) :=
  ¬ G.Adj i.1 j.1 ∧ ∃ z ∈ color G Z i, z ∉ color G Z j

theorem Group.nearColors (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) :
    (S.image (color G (joint G Y p q))).card ≤ (2*Y.card+1)*homOn G R := by
  let Z := joint G Y p q
  apply represent
  intro T ht hT
  have u := l.sub ht
  have he := fun i hi j hj hn => u.nearFull h hx hy hT (i:=i) (j:=j) hi hj hn
  have hc (i) (hi : i ∈ T) : (T.filter (Excludes G Z i)).card ≤ Y.card := by
    let B := T.filter (Excludes G Z i)
    have seen (z) (hz : z ∈ color G Z i) (j) (hj : j ∈ B) (hn : z ∉ color G Z j) :
        G.Adj z j.1 ∧ G.Adj z j.2 := by
      have hz' := (colored.mp hz).1
      obtain ⟨h₁,h₂,h₃⟩ := nearMem.mp hz'
      have hj' := (Finset.mem_filter.mp hj).1
      have hs := u.near h hx hy hj' hj' (u.apart hj') h₁ h₂ h₃
      have ha : G.Adj z j.1 := by
        by_contra hh
        exact hn (colored.mpr ⟨hz',hh,mt hs.mpr hh⟩)
      exact ⟨ha,hs.mp ha⟩
    rw [← Nat.mul_one Y.card]
    apply charge B Y (fun z j => z ∈ color G Z i ∧ z ∉ color G Z j)
    · intro j hj
      obtain ⟨_,_,z,hz,hn⟩ := Finset.mem_filter.mp hj
      exact ⟨z,(nearMem.mp (colored.mp hz).1).1,hz,hn⟩
    intro z hz A ha hh
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra hjk
    obtain ⟨hm,hj'⟩ := hh _ hj
    have hs := (seen _ hm j (ha hj) hj').2
    have ht := (seen _ hm k (ha hk) (hh _ hk).2).1
    obtain ⟨hj,hn,_⟩ := Finset.mem_filter.mp (ha hj)
    obtain ⟨hk,hn',_⟩ := Finset.mem_filter.mp (ha hk)
    obtain ⟨_,hf,hg⟩ := colored.mp hm
    have hij : i ≠ j := fun e => hg (e.symm ▸ hs)
    have hik : i ≠ k := fun e => hf (e.symm ▸ ht)
    exact u.forbidden h hx hy hi hj hk hz hf hg hs ht (he _ hi _ hj hij)
      (he _ hk _ hj (Ne.symm hjk)) (he _ hk _ hi hik.symm) hn' (mt (u.same h hx hy hi hj he).mpr hn)
  obtain ⟨A,ha,hc,hn⟩ := thinRelation (Excludes G Z) T hc
  refine hc.trans (Nat.mul_le_mul_left _ (cliqueIndices Prod.fst
    (fun _ hi => hx (u.left (ha hi))) ?_))
  intro i hi j hj hne
  by_contra he
  apply hne
  apply hT (ha hi) (ha hj)
  exact Finset.Subset.antisymm
    (fun _ h => Classical.byContradiction fun h' => hn _ hi _ hj hne ⟨he,_,h,h'⟩)
    (fun _ h => Classical.byContradiction fun h' => hn _ hj _ hi hne.symm
      ⟨fun h => he h.symm,_,h,h'⟩)

end SixVertexEH.Net
end
end

-- Source OverlapNet.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def Overlap (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x c → ¬ G.Adj y c →
    G.Adj x a → ¬ G.Adj x b → ¬ G.Adj y a → G.Adj y b → G.Adj x y

def larger (G : SimpleGraph V) (X Y : Finset V) (p : V) :=
  Y.filter fun x => ∀ a ∈ X, ¬ G.Adj p a → ¬ G.Adj x a

theorem largerMem : x ∈ larger G X Y p ↔ x ∈ Y ∧ ∀ a ∈ X, ¬ G.Adj p a → ¬ G.Adj x a :=
  Finset.mem_filter

theorem Overlap.sub (h : Overlap G X Y) (ha : A ⊆ X) : Overlap G A Y :=
  fun _ hu _ hv _ hw => h _ (ha hu) _ (ha hv) _ (ha hw)

theorem Overlap.largerBound (ho : Overlap G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) (ha : a ∈ X) (hn : ¬ G.Adj p a) :
    (traces G X (larger G X Y p)).card ≤ boundL G R P := by
  refine Mates.small ?_ h hx ((Finset.filter_subset ..).trans hy)
  intro b hb c hc i hi j hj
  exact ho _ hb _ hc _ ha _ (largerMem.mp hi).1 _ (largerMem.mp hj).1
    ((largerMem.mp hi).2 _ ha hn) ((largerMem.mp hj).2 _ ha hn)

theorem Overlap.cover (ho : Overlap G X Y) (hp : p ∈ Y)
    (ha : a ∈ X) (hb : b ∈ X) (h₁ : ¬ G.Adj p a) (h₂ : G.Adj p b)
    (hx : x ∈ Y) (hxa : ¬ G.Adj x a) (hxb : ¬ G.Adj x b) (hn : ¬ G.Adj p x) :
    x ∈ larger G X Y p :=
  largerMem.mpr ⟨hx,fun _ hc hh he => hn (ho _ hb _ hc _ ha _ hp _ hx h₁ hxa h₂ hh hxb he)⟩

theorem colorSplit (G : SimpleGraph V) (Z : Finset V) (S : Finset (V × V))
    (hb : (S.image (color G Z)).card ≤ m)
    (ht : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, color G Z i = color G Z j) → T.card ≤ k) :
    S.card ≤ m*k :=
  classes S (color G Z) (fun _ hi => Finset.mem_image_of_mem _ hi) hb ht

theorem Overlap.colors (ho : Overlap G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) (l : Group G X Y p q S) :
    (S.image (color G Y)).card ≤ (2*Y.card+1)*homOn G R*(boundL G R P*boundL G R P) := by
  rcases S.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨i,hi⟩ := hn
  have hp := ho.largerBound h hx hy (l.left hi) (l.bits _ hi).1
  have hq := ho.largerBound h hx hy (l.right hi) (l.bits _ hi).2.2.2
  apply represent
  intro T ht hi'
  apply colorSplit _ _ _ ((l.sub ht).nearColors h hx hy)
  intro U hu he
  have g := l.sub (hu.trans ht)
  apply tracesSplit G X _ Prod.snd U (fun _ hi => g.right hi) hp
  intro A ha h₁
  have g' := g.sub ha
  rw [← mul_one (boundL ..)]
  apply tracesSplit G X _ Prod.fst A (fun _ hi => g'.left hi) hq
  intro B hb h₂
  apply Finset.card_le_one.mpr
  have hB := hb.trans ha
  have h₃ (j) (hj : j ∈ B) (k) (hk : k ∈ B) : color G Y j ⊆ color G Y k := by
    have hj' := hb hj
    have hk' := hb hk
    obtain ⟨hp₁,hq₁,hp₂,hq₂⟩ := g'.bits j hj'
    obtain ⟨hp₃,hq₃,hp₄,hq₄⟩ := g'.bits k hk'
    intro x hx'
    obtain ⟨hx',hf,hs⟩ := colored.mp hx'
    by_cases hpx : G.Adj p x
    · by_cases hqx : G.Adj q x
      · have hm := sameOn (he _ (hB hj) _ (hB hk)) (nearMem.mpr ⟨hx',hpx,hqx⟩)
        exact colored.mpr ⟨hx',hm.mp ⟨hf,hs⟩⟩
      have hh := ho.cover g'.other (g'.right hj') (g'.left hj') hq₂ hq₁ hx' hs hf hqx
      exact colored.mpr ⟨hx',mt (h₂ _ hj _ hk _ hh).mpr hf,
        (largerMem.mp hh).2 _ (g'.right hk') hq₄⟩
    have hh := ho.cover g'.pin (g'.left hj') (g'.right hj') hp₁ hp₂ hx' hf hs hpx
    exact colored.mpr ⟨hx',(largerMem.mp hh).2 _ (g'.left hk') hp₃,mt (h₁ _ (hb hj) _ (hb hk) _ hh).mpr hs⟩
  exact fun j hj k hk => hi' (hu (hB hj)) (hu (hB hk))
    (Finset.Subset.antisymm (h₃ _ hj _ hk) (h₃ _ hk _ hj))

end SixVertexEH.Net

namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

theorem jointCost (h : TraceSetting G net R P e r) (hy : Y ⊆ P) :
    (2*Y.card+1)*homOn G R ≤ base G R P ^ 3 := by
  let b := base G R P
  obtain ⟨hu,hp,hh⟩ := small h
  have hy' := Finset.card_le_card hy
  have hn : 2*Y.card+1 ≤ b^2 :=
    (by omega : 2*Y.card+1 ≤ 4*b).trans (by rw [sq];exact Nat.mul_le_mul_right _ hu)
  exact (Nat.mul_le_mul hn hh).trans_eq (by unfold b;ring)

theorem byGroups (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (m : ℕ) (ht : ∀ A ⊆ X, Ranks G A Y → ∀ p q S, Group G A Y p q S →
      (S.image (color G Y)).card ≤ base G R P ^ m) :
    (traces G X Y).card ≤ base G R P ^ (m+6) := by
  let b := base G R P
  have h₁ : 2 ≤ b := by unfold b base;omega
  have h₂ : Y.card ≤ b := (Finset.card_le_card hy).trans (small h).2.1
  have h₃ : (traces G X Y).card ≤ (P.card+1) * (b^(m+4)*b) := by
    apply byRank G X hy
    intro A ha hr
    have hc := splitPairs hr (ht A ha hr)
    have h₄ : ((nonedges G A).image (color G Y)).card * Y.card ≤ b^(m+3) := by
      exact (Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₂ h₂))) h₂).trans_eq
        (by unfold b;rw [pow_add];ring)
    exact (byColors (ha.trans hx) hr (le_refl _)).trans
      (Nat.mul_le_mul (bump h₁ h₄) (small h).2.2)
  exact h₃.trans ((Nat.mul_le_mul_right _ (pinBound ..)).trans_eq (by unfold b;rw [pow_add,pow_add];ring))

theorem Overlap.bound (ho : Overlap G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) :
    (traces G X Y).card ≤ base G R P ^ 13 := by
  apply byGroups h hx hy 7
  intro A ha _ p q S l
  exact ((ho.sub ha).colors h (ha.trans hx) hy l).trans
    ((Nat.mul_le_mul (jointCost h hy) (Nat.mul_le_mul (lBound h) (lBound h))).trans_eq (by ring))

end SixVertexEH.Net
end
end

-- Source SidesNet.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def side (G : SimpleGraph V) (Y : Finset V) (p q : V) :=
  Y.filter fun x => G.Adj p x ∧ ¬ G.Adj q x

theorem sideMem : x ∈ side G Y p q ↔ x ∈ Y ∧ G.Adj p x ∧ ¬ G.Adj q x := Finset.mem_filter

theorem swapColors (G : SimpleGraph V) (Z : Finset V) (S : Finset (V × V)) :
    (S.image Prod.swap).image (color G Z) = S.image (color G Z) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact Finset.inter_comm .. 

namespace Group
theorem swap (l : Group G X Y p q S) : Group G X Y q p (S.image Prod.swap) := by
  refine ⟨l.other,l.pin,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ha,hb,hn,he⟩ := nonedge.mp (l.valid hj)
    exact nonedge.mpr ⟨hb,ha,hn.symm,fun h => he h.symm⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ha,hb,hc,hd⟩ := l.bits j hj
  exact ⟨hd,hc,hb,ha⟩

theorem rights (l : Group G X Y p q S) : S.image Prod.snd ⊆ X := by
  intro b hb;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb;exact l.right hi

theorem lefts (l : Group G X Y p q S) : S.image Prod.fst ⊆ X := by
  intro b hb;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb;exact l.left hi

theorem missedByQ (l : Group G X Y p q S) : EmptyTo G q (S.image Prod.snd) := by
  intro b hb;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb;exact (l.bits _ hi).2.2.2

theorem sideOverlap (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hn : NoThree G X Y) (l : Group G X Y p q S) :
    Overlap G (S.image Prod.snd) (side G Y p q) := by
  intro a ha b hb c hc u hu v hv huc hvc hua hub hva hvb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hu',hpu,hqu⟩ := sideMem.mp hu
  obtain ⟨hv',hpv,hqv⟩ := sideMem.mp hv
  have h₁ := mt (l.transfer h hx hy hi hi (l.apart hi) hu' hpu) huc
  have h₂ := mt (l.transfer h hx hy hi hi (l.apart hi) hv' hpv) hvc
  by_contra huv
  exact hn _ (l.rights ha) _ (l.rights hb) _ (l.left hi) _ hu' _ hv' _ l.other
    ⟨hua,hub,h₁,hva,hvb,h₂,l.missedByQ _ ha,l.missedByQ _ hb,(l.bits _ hi).2.1,huv,
      fun h => hqu h.symm,fun h => hqv h.symm⟩

theorem sideColors (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hn : NoThree G X Y) (l : Group G X Y p q S) :
    (S.image (color G (side G Y p q))).card ≤ base G R P ^ 13 := by
  have hh := (l.sideOverlap h hx hy hn).bound h (l.rights.trans hx)
    ((show side G Y p q ⊆ Y from Finset.filter_subset ..).trans hy)
  apply represent
  intro T ht hi
  rw [← mul_one (base G R P ^ 13)]
  apply tracesSplit _ _ _ Prod.snd T (fun _ hj => Finset.mem_image_of_mem _ (ht hj)) hh
  intro U hu he
  apply Finset.card_le_one.mpr
  intro i h₁ j h₂
  apply hi (hu h₁) (hu h₂)
  ext z
  by_cases hz : z ∈ side G Y p q
  swap
  · simp [colored,hz]
  obtain ⟨hz',hpz,_⟩ := sideMem.mp hz
  have step (i) (hi : i ∈ U) : z ∈ color G (side G Y p q) i ↔ ¬ G.Adj z i.2 := by
    have hs := ht (hu hi)
    exact ⟨fun h => (colored.mp h).2.2,fun h' => colored.mpr
      ⟨hz,mt (l.transfer h hx hy hs hs (l.apart hs) hz' hpz) h',h'⟩⟩
  rw [step i h₁,step j h₂,he i h₁ j h₂ z hz]

end Group

theorem splitTwo (G : SimpleGraph V) (S : Finset (V × V)) (h : ∀ x ∈ Y, x ∈ A ∨ x ∈ B)
    (ha : (S.image (color G A)).card ≤ m)
    (hb : (S.image (color G B)).card ≤ k) : (S.image (color G Y)).card ≤ m*k := by
  apply represent
  intro T ht hi
  apply colorSplit G A T ((Finset.card_le_card (Finset.image_mono _ ht)).trans ha)
  intro U hu he
  have hs := hu.trans ht
  have hf : Set.InjOn (color G B) (U:Set _) := by
    intro i h₁ j h₂ hh
    apply hi (hu h₁) (hu h₂)
    ext x
    by_cases hx : x ∈ Y
    · rw [colored,colored,and_iff_right hx,and_iff_right hx]
      exact (h x hx).elim (sameOn (he i h₁ j h₂)) (sameOn hh)
    simp [colored,hx]
  rw [← Finset.card_image_of_injOn hf]
  exact (Finset.card_le_card (Finset.image_mono _ hs)).trans hb

end SixVertexEH.Net
end
end

-- Source RemotePairs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

structure Remote (G : SimpleGraph V) (R P A B Z : Finset V) : Prop where
  left : A ⊆ R
  right : B ⊆ R
  pins : Z ⊆ P
  forLeft : ∀ b ∈ B, Mates G A (miss G Z b)
  forRight : ∀ a ∈ A, Mates G B (miss G Z a)

theorem Group.makeRemote (hx : X ⊆ R) (hy : Y ⊆ P) (hn : NoThree G X Y)
    (l : Group G X Y p q S) :
    Remote G R P (S.image Prod.fst) (S.image Prod.snd) (remote G Y p q) := by
  have hz : remote G Y p q ⊆ Y := Finset.filter_subset ..
  refine ⟨l.lefts.trans hx,l.rights.trans hx,hz.trans hy,?_,?_⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    apply hn.fromOne (l.right hi) l.lefts l.pin (l.bits _ hi).2.2.1
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact (l.bits _ hj).1
    · exact (Finset.filter_subset ..).trans hz
    · exact fun _ hv => (remoteMem.mp (omitted.mp hv).1).2.1
    exact fun _ hv => (omitted.mp hv).2
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact hn.fromOne (l.left hi) l.rights l.other (l.bits _ hi).2.1 l.missedByQ
    ((Finset.filter_subset ..).trans hz) (fun _ hv => (remoteMem.mp (omitted.mp hv).1).2.2)
    (fun _ hv => (omitted.mp hv).2)

namespace Remote

theorem flip (l : Remote G R P A B Z) : Remote G R P B A Z :=
  ⟨l.right,l.left,l.pins,l.forRight,l.forLeft⟩

theorem sub (l : Remote G R P A B Z) (hx : X ⊆ A) (hy : Y ⊆ B) : Remote G R P X Y Z :=
  ⟨hx.trans l.left,hy.trans l.right,l.pins,
    fun _ hv _ hi _ hj => l.forLeft _ (hy hv) _ (hx hi) _ (hx hj),
    fun _ hv _ hi _ hj => l.forRight _ (hx hv) _ (hy hi) _ (hy hj)⟩

theorem projections (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (ha : a ∈ A) : (traces G B (miss G Z a)).card ≤ boundL G R P :=
  (l.forRight _ ha).small h l.right ((Finset.filter_subset ..).trans l.pins)

theorem restricted (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B) (ha : a ∈ A) :
    (S.image (color G (miss G Z a))).card ≤ boundL G R P * boundL G R P := by
  apply represent
  intro T ht hi
  apply tracesSplit _ _ _ Prod.snd T (fun _ hv => (hs _ (ht hv)).2) (l.projections h ha)
  intro U hu he
  rcases U.eq_empty_or_nonempty with h₀|hn
  · simp [h₀]
  obtain ⟨i,hi'⟩ := hn
  have hb := (hs _ (ht (hu hi'))).2
  rw [← mul_one (boundL ..)]
  apply tracesSplit _ _ _ Prod.fst U (fun _ hv => (hs _ (ht (hu hv))).1) (l.flip.projections h hb)
  intro W hw he'
  apply Finset.card_le_one.mpr
  have step (j) (hj : j ∈ W) (k) (hk : k ∈ W) :
      color G (miss G Z a) j ⊆ color G (miss G Z a) k := by
    intro x hx
    obtain ⟨hx,h₁,h₂⟩ := colored.mp hx
    have h₃ := mt (he _ (hw hj) _ hi' x hx).mpr h₂
    have hx' := omitted.mpr ⟨(omitted.mp hx).1,h₃⟩
    exact colored.mpr ⟨hx,mt (he' _ hj _ hk _ hx').mpr h₁,mt (he _ (hw hj) _ (hw hk) _ hx).mpr h₂⟩
  exact fun _ hj _ hk => hi (hu (hw hj)) (hu (hw hk))
    (Finset.Subset.antisymm (step _ hj _ hk) (step _ hk _ hj))

theorem restricted' (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B) (hb : b ∈ B) :
    (S.image (color G (miss G Z b))).card ≤ boundL G R P * boundL G R P := by
  rw [← swapColors]
  apply l.flip.restricted h _ hb
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact (hs j hj).symm

end Remote
end SixVertexEH.Net
end
end

-- Source AntiPairs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def MinPin (G : SimpleGraph V) (Z A : Finset V) (i : V × V) (p : V) : Prop :=
  p ∈ color G Z i ∧ ∀ x ∈ color G Z i, (omitRows G A p).card ≤ (omitRows G A x).card

theorem MinPin.reverse (h : MinPin G Z A i p) : MinPin G Z A i.swap p := by
  have he : color G Z i.swap = color G Z i := Finset.inter_comm ..
  unfold MinPin
  rw [he]
  exact h

theorem Remote.control (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (he : Anticomplete G A B) (hb : i.2 ∈ B) (hm : MinPin G Z A i p)
    (ha : a ∈ A) (ha' : ¬ G.Adj p a) (hc : b ∈ B) (hc' : ¬ G.Adj p b)
    (hx : x ∈ color G Z i) (he' : G.Adj x a) : x ∈ miss G Z b := by
  obtain ⟨hx',_,hxb⟩ := colored.mp hx
  obtain ⟨hp,_,hpb⟩ := colored.mp hm.1
  have hn : ¬ omitRows G A x ⊆ omitRows G A p := by
    intro hs
    have he := Finset.eq_of_subset_of_card_le hs (hm.2 x hx)
    exact (missRow.mp (he.ge (missRow.mpr ⟨ha,ha'⟩))).2 he'
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp hn
  obtain ⟨hu,hxu⟩ := missRow.mp hu
  have hpu : G.Adj p u := by by_contra hh;exact hu' (missRow.mpr ⟨hu,hh⟩)
  have hpx := l.forLeft _ hb _ hu _ ha _ (omitted.mpr ⟨hp,hpb⟩) _ (omitted.mpr ⟨hx',hxb⟩)
    hpu ha' hxu he'
  exact omitted.mpr ⟨hx',fun had => he _ hu _ hc
    (opposite h (l.left hu) (l.right hc) (l.pins hp) (l.pins hx') hpu hc' hxu had hpx)⟩

theorem Remote.both (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (he : Anticomplete G A B) (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B)
    (hi : Set.InjOn (color G Z) (S:Set _))
    (hm : ∀ i ∈ S, MinPin G Z A i p ∧ MinPin G Z B i q) :
    S.card ≤ boundL G R P * boundL G R P := by
  rcases S.eq_empty_or_nonempty with he'|hn
  · simp [he']
  obtain ⟨k,hk⟩ := hn
  have h₁ := (colored.mp (hm _ hk).1.1).2.2
  have h₂ := (colored.mp (hm _ hk).2.1).2.1
  apply tracesSplit _ _ _ Prod.fst S (fun _ hj => (hs _ hj).1) (l.flip.projections h (hs _ hk).2)
  intro T ht hT
  rw [← mul_one (boundL ..)]
  apply tracesSplit _ _ _ Prod.snd T (fun _ hj => (hs _ (ht hj)).2) (l.projections h (hs _ hk).1)
  intro U hu hU
  have hsub := hu.trans ht
  have hflip : Anticomplete G B A := fun _ hb _ ha he' => he _ ha _ hb he'.symm
  have step (i) (hi : i ∈ U) (j) (hj : j ∈ U) : color G Z i ⊆ color G Z j := by
    have h₃ := hsub hi
    have h₄ := hsub hj
    intro x hx
    obtain ⟨hx',ha,hb⟩ := colored.mp hx
    refine colored.mpr ⟨hx',?_,?_⟩
    · intro he'
      have hxk := l.control h he (hs _ h₃).2 (hm _ h₃).1 (hs _ h₄).1
        (colored.mp (hm _ h₄).1.1).2.1 (hs _ hk).2 h₁ hx he'
      exact ha ((hT _ (hu hi) _ (hu hj) _ hxk).mpr he')
    intro he'
    have hxk := l.flip.control (i:=i.swap) h hflip (hs _ h₃).1 (hm _ h₃).2.reverse
      (hs _ h₄).2 (colored.mp (hm _ h₄).2.1).2.2 (hs _ hk).1 h₂
      (colored.mpr ⟨hx',hb,ha⟩) he'
    exact hb ((hU _ hi _ hj _ hxk).mpr he')
  exact Finset.card_le_one.mpr fun _ hj _ hk => hi (hsub hj) (hsub hk)
    (Finset.Subset.antisymm (step _ hj _ hk) (step _ hk _ hj))
end SixVertexEH.Net
end
end

-- Source AntiCost.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

theorem Remote.antiBound (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (he : Anticomplete G A B) (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B)
    (hi : Set.InjOn (color G Z) (S:Set _)) : S.card ≤ base G R P^7 := by
  let T := S.filter fun i => (color G Z i).Nonempty
  have hm : T.card ≤ Z.card*Z.card*(boundL G R P*boundL G R P) := by
    apply keys (A:=Z) (B:=Z) (fun p q i => MinPin G Z A i p ∧ MinPin G Z B i q)
    · intro i h₁
      have hn := (Finset.mem_filter.mp h₁).2
      obtain ⟨p,hp,hp'⟩ := Finset.exists_min_image _ (fun x => (omitRows G A x).card) hn
      obtain ⟨q,hq,hq'⟩ := Finset.exists_min_image _ (fun x => (omitRows G B x).card) hn
      exact ⟨_,(colored.mp hp).1,_,(colored.mp hq).1,⟨hp,hp'⟩,hq,hq'⟩
    intro p _ q _ U hu hm
    have hU : U ⊆ S := hu.trans (Finset.filter_subset ..)
    exact l.both h he (fun _ hj => hs _ (hU hj)) (fun _ hj _ hk => hi (hU hj) (hU hk)) hm
  have ht : (S \ T).card ≤ 1 := by
    have hempty (i) (hi : i ∈ S \ T) : color G Z i = ∅ := by
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
      exact Finset.not_nonempty_iff_eq_empty.mp fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)
    exact Finset.card_le_one.mpr fun i h₁ j h₂ => hi (Finset.mem_sdiff.mp h₁).1
      (Finset.mem_sdiff.mp h₂).1 ((hempty _ h₁).trans (hempty _ h₂).symm)
  have hz := (Finset.card_le_card l.pins).trans (small h).2.1
  have h₆ : T.card ≤ base G R P^6 := hm.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul hz hz) (Nat.mul_le_mul (lBound h) (lBound h))).trans_eq (by ring))
  have hc := Finset.card_sdiff_add_card_eq_card (show T ⊆ S from Finset.filter_subset ..)
  exact le_trans (by omega : S.card ≤ T.card+1) (bump (by unfold base;omega) h₆)

end SixVertexEH.Net
end
end

-- Source Triples.lean
section
noncomputable section
open scoped Classical BigOperators
namespace SixVertexEH.Net
variable {I : Type} {S : Finset I} {m n : ℕ}

/-- Sample with replacement. Repetition is itself one of the forbidden events. -/
theorem sample (E : I → I → I → Prop)
    (hc : ∀ j ∈ S, ∀ k ∈ S, (S.filter (E j k)).card ≤ n)
    (hr : ∀ j ∈ S, E j j j) (hs : m^3*n < S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → i ≠ k → ¬ E j k i := by
  have hp : 0 < S.card := by omega
  have hS := Finset.card_pos.mp hp
  have : Nonempty S := hS.to_subtype
  let bad (f : Fin m → S) (i j k : Fin m) : ℝ :=
    if i ≠ j ∧ i ≠ k then (if E (f j) (f k) (f i) then 1 else 0) else 0
  have avg (i j k : Fin m) : (𝔼 f, bad f i j k) ≤ n / sz S := by
    by_cases hh : i ≠ j ∧ i ≠ k
    swap
    · simp only [bad,ite_eq_right hh,Fintype.expect_const];unfold sz;positivity
    rw [Uniform.resample (A:=fun _ : Fin m => S) i]
    apply Finset.expect_le Finset.univ_nonempty
    intro f _
    simp only [bad,ite_eq_left hh,Function.update_of_ne hh.1.symm,
      Function.update_of_ne hh.2.symm,Function.update_self]
    rw [Uniform.fraction S (E (f j) (f k))]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc _ (f j).property _ (f k).property)) (Count.nn S)
  have hav : (𝔼 f, ∑ i, ∑ j, ∑ k, bad f i j k) < 1 := by
    simp only [Finset.expect_sum_comm]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => avg i j k) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (Count.pos hS),one_mul,sz]
    rw [← mul_assoc,← mul_assoc,← sq,← pow_succ]
    exact_mod_cast hs
  obtain ⟨f,_,hf⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty hav
  have nn (i j k) : 0 ≤ bad f i j k := by unfold bad;split_ifs <;> norm_num
  have good (i j k) (h₁ : i ≠ j) (h₂ : i ≠ k) : ¬ E (f j) (f k) (f i) := by
    intro he
    have h' := Finset.single_le_sum (f:=fun t => bad f i j t)
      (fun t _ => nn _ _ t) (Finset.mem_univ k)
    have h'' := h'.trans (Finset.single_le_sum (f:=fun t => ∑ k, bad f i t k)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => nn ..)) (Finset.mem_univ j))
    have h''' := h''.trans_lt ((Finset.single_le_sum (f:=fun t => ∑ j, ∑ k, bad f t j k)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => nn ..)))
      (Finset.mem_univ i)).trans_lt hf)
    simp [bad,h₁,h₂,he] at h'''
  let g (i) := (f i).val
  have hi : Function.Injective g := by
    intro i j he
    by_contra hn
    exact good i j j hn hn (show E (g j) (g j) (g i) by rw [he];exact hr _ (f j).property)
  refine ⟨Finset.univ.image g,?_,by rw [Finset.card_image_of_injective _ hi];simp,?_⟩
  · intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx;exact (f i).property
  intro x hx y hy z hz hxy hxz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
  exact good i j k (fun e => hxy (congrArg g e)) (fun e => hxz (congrArg g e))

end SixVertexEH.Net
end
end

-- Source SparsePairs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def blocked (G : SimpleGraph V) (Z : Finset V) (i : V × V) :=
  miss G Z i.1 ∪ miss G Z i.2

def contained (G : SimpleGraph V) (Z : Finset V) (j l i : V × V) :=
  color G Z i ⊆ blocked G Z j ∪ blocked G Z l

theorem blockedSub (G : SimpleGraph V) (Z : Finset V) (i : V × V) :
    blocked G Z i ⊆ Z := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)

theorem Remote.blockBound (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B) (hj : j ∈ S) :
    (S.image (color G (blocked G Z j))).card ≤ base G R P ^ 8 := by
  have h₀ := lBound h
  have h₁ := splitTwo G S (Y:=blocked G Z j) (fun _ hv => Finset.mem_union.mp hv)
    (l.restricted h hs (hs j hj).1) (l.restricted' h hs (hs j hj).2)
  have he := Nat.mul_le_mul h₀ h₀
  exact h₁.trans ((Nat.mul_le_mul he he).trans_eq (by ring))

theorem Remote.tripleCost (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B) (hi : Set.InjOn (color G Z) (S:Set _))
    (j) (hj : j ∈ S) (k) (hk : k ∈ S) :
    (S.filter (contained G Z j k)).card ≤ base G R P ^ 16 := by
  let Y := blocked G Z j ∪ blocked G Z k
  have hy : Y ⊆ Z := Finset.union_subset (blockedSub ..) (blockedSub ..)
  let T := S.filter (contained G Z j k)
  have he (i) (hi : i ∈ T) : color G Y i = color G Z i := by
    rw [restrictColor hy,Finset.inter_eq_left.mpr (Finset.mem_filter.mp hi).2]
  have ht : T ⊆ S := Finset.filter_subset ..
  have hinj : Set.InjOn (color G Y) (T:Set _) :=
    fun i h₁ j h₂ hh => hi (ht h₁) (ht h₂) ((he _ h₁).symm.trans (hh.trans (he _ h₂)))
  rw [← Finset.card_image_of_injOn hinj]
  have hc := splitTwo G S (Y:=Y) (fun _ hv => Finset.mem_union.mp hv)
    (l.blockBound h hs hj) (l.blockBound h hs hk)
  exact (Finset.card_le_card (Finset.image_mono _ ht)).trans (hc.trans_eq (by ring))

def Selective (G : SimpleGraph V) (Y : Finset V) (T : Finset (V × V)) :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → i ≠ k →
    ∃ z ∈ Y, ¬ G.Adj z i.1 ∧ ¬ G.Adj z i.2 ∧ G.Adj z j.2 ∧ G.Adj z k.1

theorem Selective.sub (h : Selective G Y S) (hs : T ⊆ S) : Selective G Y T :=
  fun _ hi _ hj _ hk => h _ (hs hi) _ (hs hj) _ (hs hk)

theorem Selective.left (h : Selective G Y S) : Set.InjOn Prod.fst (S:Set (V × V)) := by
  intro i hi j hj he
  by_contra hn
  obtain ⟨_,_,hn,_,_,hh⟩ := h i hi j hj j hj hn hn
  change i.1 = j.1 at he
  rw [he] at hn
  exact hn hh

theorem Remote.select (l : Remote G R P A B Z) (h : TraceSetting G net R P e r)
    (hs : ∀ i ∈ S, i.1 ∈ A ∧ i.2 ∈ B) (hi : Set.InjOn (color G Z) (S:Set _))
    (hy : Z ⊆ Y) (hc : m^3*base G R P^16 < S.card) :
    ∃ T ⊆ S, T.card = m ∧ Selective G Y T := by
  have hr (j : V × V) (_ : j ∈ S) : contained G Z j j j :=
    fun _ hm => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hm).1)
  obtain ⟨T,ht,he,hgood⟩ := sample _ (l.tripleCost h hs hi) hr hc
  refine ⟨T,ht,he,?_⟩
  intro i hi j hj k hk hij hik
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp (hgood _ hi _ hj _ hk hij hik)
  obtain ⟨hz,h₁,h₂⟩ := colored.mp hz
  refine ⟨z,hy hz,h₁,h₂,?_,?_⟩
  · by_contra hn
    exact hz' (Finset.mem_union_left _ (Finset.mem_union_right _ (omitted.mpr ⟨hz,hn⟩)))
  by_contra hn
  exact hz' (Finset.mem_union_right _ (Finset.mem_union_left _ (omitted.mpr ⟨hz,hn⟩)))

end SixVertexEH.Net
end
end

-- Source Orders.lean
section
noncomputable section
open scoped Classical
namespace SixVertexEH.Tiers
variable {I V : Type} {S : Finset I} {n m : ℕ}

/-- Bound a set by the product of its chain and antichain bounds,
using the closed lower sets of a strict relation. -/
theorem orderBound (S : Finset I) (r : I → I → Prop)
    (hir : ∀ i ∈ S, ¬ r i i)
    (htr : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i j → r j k → r i k)
    (hc : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i j ∨ r j i) → A.card ≤ n)
    (ha : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, ¬ r i j) → A.card ≤ m) : S.card ≤ n*m := by
  let f (i) := S.filter fun j => j = i ∨ r j i
  have mem (i) (hi : i ∈ S) : i ∈ f i := Finset.mem_filter.mpr ⟨hi,.inl rfl⟩
  have forward (i) (hi : i ∈ S) (j) (hn : i ≠ j) (hs : f i ⊆ f j) : r i j :=
    (Finset.mem_filter.mp (hs (mem i hi))).2.resolve_left hn
  have back (i) (hi : i ∈ S) (j) (hj : j ∈ S) (h : r i j) : f i ⊆ f j := by
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk,.inr ?_⟩
    rcases hk' with rfl|hk'
    · exact h
    exact htr _ hk _ hi _ hj hk' h
  have hi : Set.InjOn f (S:Set I) := by
    intro i hi j hj he
    by_contra hn
    exact hir i hi (htr _ hi _ hj _ hi (forward _ hi _ hn he.le)
      (forward _ hj _ (Ne.symm hn) he.ge))
  apply product f S hi
  · intro A hs h
    apply hc A hs
    intro i hi j hj hn
    exact (h _ hi _ hj hn).imp (fun h => forward _ (hs hi) _ hn h.1)
      (fun h => forward _ (hs hj) _ hn.symm h.1)
  intro A hs h
  apply ha A hs
  intro i hi j hj hr
  exact h _ hi _ hj (fun e => hir _ (hs hi) (e.symm ▸ hr)) (back _ (hs hi) _ (hs hj) hr)

theorem ordered [Fintype I] (S : Finset I) (f : I → Finset V)
    (hc : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, f i ⊆ f j ∨ f j ⊆ f i) → A.card ≤ n)
    (ha : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ f i ⊆ f j) → A.card ≤ m) :
    S.card ≤ n*m := by
  let e := Fintype.equivFin I
  let r (i j) := f i ⊆ f j ∧ (f i = f j → e i < e j)
  apply orderBound S r
  · exact fun i _ h => (lt_irrefl _) (h.2 rfl)
  · intro i _ j _ k _ h₁ h₂
    refine ⟨h₁.1.trans h₂.1,?_⟩
    intro h
    have hh := Finset.Subset.antisymm h₁.1 (h₂.1.trans h.ge)
    exact lt_trans (h₁.2 hh) (h₂.2 (hh.symm.trans h))
  · intro A hs h
    apply hc A hs
    intro i hi j hj
    by_cases hn : i = j
    · exact .inl (congrArg f hn).le
    exact (h _ hi _ hj hn).imp And.left And.left
  intro A hs h
  apply ha A hs
  intro i hi j hj hn he
  have hn' := e.injective.ne hn
  rcases lt_or_gt_of_ne hn' with hh|hh
  · exact h _ hi _ hj ⟨he,fun _ => hh⟩
  have h' : f i = f j := by by_contra hm;exact h _ hi _ hj ⟨he,fun h => (hm h).elim⟩
  exact h _ hj _ hi ⟨h'.ge,fun _ => hh⟩

end SixVertexEH.Tiers
end
end

-- Source NetChain.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

def neigh (G : SimpleGraph V) (S : Finset (V × V)) (i : V × V) :=
  trace G i.1 (S.image Prod.snd)

def leads (G : SimpleGraph V) (i j : V × V) := G.Adj j.1 i.2

theorem edgeMem (G : SimpleGraph V) (hi : i ∈ S) (j) : i.2 ∈ neigh G S j ↔ leads G i j :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun he => Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ hi,he⟩⟩

namespace Group

theorem cliquePair (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q T) (ht : Selective G Y T)
    (hr : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, leads G i j → leads G j k → leads G i k)
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → leads G i j ∨ leads G j i) :
    T.card ≤ 2*homOn G R := by
  let A := T.filter fun j => ∃ i ∈ T, leads G i j ∧ ¬ G.Adj j.2 i.2
  have ha : A ⊆ T := Finset.filter_subset ..
  have step (j) (hj : j ∈ A) (k) (hk : k ∈ A) (he : leads G j k) : G.Adj j.1 k.1 := by
    obtain ⟨hj,i,hi,he',hn⟩ := Finset.mem_filter.mp hj
    have hji : j ≠ i := by intro e;subst i;exact l.apart hj he'
    have hjk : j ≠ k := by intro e;subst k;exact l.apart hj he
    obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := ht _ hj _ hi _ (ha hk) hji hjk
    by_contra hh
    exact l.forbidden h hx hy hj hi (ha hk) hz h₁ h₂ h₃ h₄
      he' (hr _ hi _ hj _ (ha hk) he' he) he hh hn
  have h₁ : A.card ≤ homOn G R := by
    apply cliqueIndices Prod.fst (fun _ hi => hx (l.left (ha hi)))
    intro i hi j hj hn
    exact (hc _ (ha hi) _ (ha hj) hn).elim (step _ hi _ hj) (fun he => (step _ hj _ hi he).symm)
  have step' (j) (hj : j ∈ T \ A) (k) (hk : k ∈ T \ A) (he : leads G j k) : G.Adj j.2 k.2 := by
    by_contra hn
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hk).1,j,(Finset.mem_sdiff.mp hj).1,he,fun h => hn h.symm⟩)
  have h₂ : (T \ A).card ≤ homOn G R := by
    apply cliqueIndices Prod.snd (fun _ hi => hx (l.right (Finset.mem_sdiff.mp hi).1))
    intro i hi j hj hn
    exact (hc _ (Finset.mem_sdiff.mp hi).1 _ (Finset.mem_sdiff.mp hj).1 hn).elim
      (step' _ hi _ hj) (fun he => (step' _ hj _ hi he).symm)
  have := Finset.card_sdiff_add_card_eq_card ha
  omega

theorem anti (h : TraceSetting G net R P e r)
    (l' : Remote G R P (T.image Prod.fst) (T.image Prod.snd) Z)
    (hi : Set.InjOn (color G Z) (T:Set _))
    (he : ∀ i ∈ T, ∀ j ∈ T, ¬ leads G i j) : T.card ≤ base G R P^7 := by
  apply l'.antiBound h _ (fun i hi => ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hi⟩) hi
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact he _ hj _ hi

theorem chain (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q T) (l' : Remote G R P (T.image Prod.fst) (T.image Prod.snd) Z)
    (hi : Set.InjOn (color G Z) (T:Set _)) (ht : Selective G Y T) (hs : T ⊆ S)
    (hc : ∀ i ∈ T, ∀ j ∈ T, neigh G S i ⊆ neigh G S j ∨ neigh G S j ⊆ neigh G S i) :
    T.card ≤ base G R P^9 := by
  have hr (i) (hi : i ∈ T) (j) (hj : j ∈ T) (k) (hk : k ∈ T)
      (h₁ : leads G i j) (h₂ : leads G j k) : leads G i k := by
    rcases hc _ hj _ hk with he|he
    · exact (edgeMem G (hs hi) k).mp (he ((edgeMem G (hs hi) j).mpr h₁))
    exact (l.apart hj ((edgeMem G (hs hj) j).mp (he ((edgeMem G (hs hj) k).mpr h₂)))).elim
  have hpair : 2*homOn G R ≤ base G R P^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by unfold base;omega) (small h).2.2
  refine le_trans ?_ ((Nat.mul_le_mul hpair (le_refl (base G R P^7))).trans_eq (by ring))
  apply Tiers.orderBound T (leads G) (fun _ hv => l.apart hv) hr
  · intro A ha hA
    exact (l.sub ha).cliquePair h hx hy (ht.sub ha) (fun _ hv _ hw _ hu => hr _
      (ha hv) _ (ha hw) _ (ha hu)) hA
  intro A ha hA
  exact anti h (l'.sub (Finset.image_mono _ ha) (Finset.image_mono _ ha))
    (fun _ hv _ hw => hi (ha hv) (ha hw)) hA

end Group
end SixVertexEH.Net
end
end

-- Source ThinSets.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

namespace Group

theorem primeIndex (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hr : Ranks G X Y) (l : Group G X Y p q T) (ht : Selective G Y T) (hn : T.Nonempty) :
    ∃ U ⊆ T, T.card ≤ U.card * primeLoss G R P ∧
      PrimeOn (G.comap (fun i : U => i.val.1)) Finset.univ := by
  obtain ⟨A,ha,hc,hp⟩ := prime h (l.lefts.trans hx) hy (hr.sub l.lefts).inj (hn.image Prod.fst)
  let U := T.filter fun i => i.1 ∈ A
  have hu : U ⊆ T := Finset.filter_subset ..
  have he : U.image Prod.fst = A := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ha h)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [Finset.card_image_of_injOn ht.left,← he,Finset.card_image_of_injOn (ht.sub hu).left] at hc
  have he' : Finset.univ.image (fun i : U => i.val.1) = A := by
    rw [← he]
    ext a;simp
  refine ⟨U,hu,hc,(GrowPrime.primeIndices _ (fun i j he =>
    Subtype.ext (ht.left (hu i.property) (hu j.property) he))).mp ?_⟩
  rw [← he'] at hp
  exact hp

theorem incomparable (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (l : Group G X Y p q S) (hu : U ⊆ S) (hc : 4 ≤ U.card)
    (hp : PrimeOn (G.comap (fun i : U => i.val.1)) Finset.univ)
    (ht : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ neigh G S i ⊆ neigh G S j) :
    Petals (fun i : U => neigh G S i.val) (S.image Prod.snd) ∨
    Petals (fun i : U => S.image Prod.snd \ neigh G S i.val) (S.image Prod.snd) := by
  refine fromPairs (G:=G) hp (by simpa using hc) (fun _ => Count.traceSub ..)
    (fun i j hn => ht _ i.property _ j.property (fun he => hn (Subtype.ext he))) ?_
  intro x h₁ y h₂ i j hi hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h₂
  have eq (k : U) (f : V × V) (hf : f ∈ S) : f.2 ∈ neigh G S k.val ↔ G.Adj k.val.1 f.2 :=
    edgeMem G hf _
  exact l.matched h hx hy (hu i.property) (hu j.property) ha hb
    ((eq _ _ ha).mp hi.1) (mt (eq _ _ hb).mpr hi.2)
    (mt (eq _ _ ha).mpr hj.2) ((eq _ _ hb).mp hj.1)

theorem sparse (l : Group G X Y p q S) (hu : U ⊆ S)
    (hp : Petals (fun i : U => neigh G S i.val) (S.image Prod.snd)) :
    ∃ A ⊆ U, U.card ≤ 3*A.card ∧ ∀ i ∈ A, ∀ j ∈ A, ¬ leads G i j := by
  obtain ⟨D,E,_,he,hd⟩ := hp
  have eq (i) (hi : i ∈ U) : neigh G S i = D ∪ E ⟨i,hi⟩ := (he ⟨i,hi⟩).2.2.2
  have deg (i) (hi : i ∈ U) : (U.filter (leads G i)).card ≤ 1 := by
    have hn : i.2 ∉ D := fun hh => l.apart (hu hi) ((edgeMem G (hu hi) i).mp
      (by rw [eq i hi];exact Finset.mem_union_left _ hh))
    have step (j) (hj : j ∈ U) (he' : leads G i j) : i.2 ∈ E ⟨j,hj⟩ := by
      have hm : i.2 ∈ neigh G S j := (edgeMem G (hu hi) j).mpr he'
      rw [eq j hj] at hm
      exact (Finset.mem_union.mp hm).resolve_left hn
    apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,h₁⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,h₂⟩ := Finset.mem_filter.mp hk
    by_contra hn
    exact Finset.disjoint_left.mp (hd (i:=⟨j,hj⟩) (j:=⟨k,hk⟩)
      (fun he => hn (congrArg Subtype.val he))) (step j hj h₁) (step k hk h₂)
  obtain ⟨A,ha,hc,hn⟩ := thinRelation (leads G) U deg
  refine ⟨A,ha,hc,?_⟩
  intro i hi j hj
  by_cases he : i = j
  · subst j;exact l.apart (hu (ha hi))
  exact hn _ hi _ hj he

theorem dense (l : Group G X Y p q S) (hu : U ⊆ S)
    (hp : Petals (fun i : U => S.image Prod.snd \ neigh G S i.val) (S.image Prod.snd)) :
    ∃ A ⊆ U, (∀ i ∈ A, ∀ j ∈ A, ¬ leads G i j) ∧
      ∀ i ∈ U \ A, ∀ j ∈ U \ A, i ≠ j → G.Adj i.1 j.2 := by
  obtain ⟨D,E,_,he,hd⟩ := hp
  let A := U.filter fun i => i.2 ∈ D
  have eq (j) (hj : j ∈ U) (i) (hi : i ∈ U) : ¬ leads G j i ↔ j.2 ∈ D ∪ E ⟨i,hi⟩ := by
    have h : S.image Prod.snd \ neigh G S i = D ∪ E ⟨i,hi⟩ := (he ⟨i,hi⟩).2.2.2
    rw [← h,Finset.mem_sdiff,and_iff_right (Finset.mem_image_of_mem Prod.snd (hu hj)),
      edgeMem G (hu hj)]
  refine ⟨A,Finset.filter_subset ..,?_,?_⟩
  · intro i hi j hj
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    exact (eq _ hi _ (Finset.mem_filter.mp hj).1).mpr (Finset.mem_union_left _ ht)
  intro i hi j hj hn
  by_contra hh
  have hi' := (Finset.mem_sdiff.mp hi).1
  obtain ⟨hj',hj''⟩ := Finset.mem_sdiff.mp hj
  have ht : j.2 ∉ D := fun h => hj'' (Finset.mem_filter.mpr ⟨hj',h⟩)
  have ha := (Finset.mem_union.mp ((eq j hj' i hi').mp hh)).resolve_left ht
  have hb := (Finset.mem_union.mp ((eq j hj' j hj').mp (l.apart (hu hj')))).resolve_left ht
  have hne : (⟨i,hi'⟩ : U) ≠ ⟨j,hj'⟩ := fun he => hn (congrArg Subtype.val he)
  exact Finset.disjoint_left.mp (hd hne) ha hb

end Group
end SixVertexEH.Net
end
end

-- Source RemoteEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

namespace Group

theorem antichain (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hr : Ranks G X Y) (l : Group G X Y p q S) (hs : T ⊆ S)
    (l' : Remote G R P (T.image Prod.fst) (T.image Prod.snd) Z)
    (hi : Set.InjOn (color G Z) (T:Set _)) (ht : Selective G Y T)
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ neigh G S i ⊆ neigh G S j) :
    T.card ≤ base G R P^14 := by
  rcases T.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨U,hu,hU,hp⟩ := (l.sub hs).primeIndex h hx hy hr ht hn
  let b := base G R P
  have h₀ : 4 ≤ b := (small h).1
  have h₁ : 1 ≤ b := by omega
  have h₇ : b ≤ b^7 := by simpa using Nat.pow_le_pow_right h₁ (show 1 ≤ 7 by decide)
  have hb : 4*b^7 ≤ b^9 :=
    (Nat.mul_le_mul_right _ (h₀.trans (by simpa using Nat.pow_le_pow_right h₁ (show 1 ≤ 2 by decide)))).trans_eq (by ring)
  suffices hh : U.card ≤ 4*b^7 from hU.trans
    ((Nat.mul_le_mul (hh.trans hb) (lossBound h)).trans_eq (by unfold b;ring))
  have hanti (A) (ha : A ⊆ T) (hA : ∀ i ∈ A, ∀ j ∈ A, ¬ leads G i j) : A.card ≤ b^7 :=
    anti h (l'.sub (Finset.image_mono _ ha) (Finset.image_mono _ ha))
      (fun _ hv _ hw => hi (ha hv) (ha hw)) hA
  by_cases hn : 4 ≤ U.card
  swap
  · omega
  rcases l.incomparable h hx hy (hu.trans hs) hn hp
    (fun _ hv _ hw => hc _ (hu hv) _ (hu hw)) with hP|hP
  · obtain ⟨A,ha,hc,he⟩ := l.sparse (hu.trans hs) hP
    exact hc.trans (Nat.mul_le_mul (by decide) (hanti A (ha.trans hu) he))
  obtain ⟨A,ha,he,hh⟩ := l.dense (hu.trans hs) hP
  have hA := hanti A (ha.trans hu) he
  have ht' : U \ A ⊆ T := Finset.sdiff_subset.trans hu
  have hd := (l.sub (ht'.trans hs)).denseBound h hx hy hh
    (fun _ h₁ _ h₂ _ h₃ hij hik _ => ht _ (ht' h₁) _ (ht' h₂) _ (ht' h₃) hij hik)
  have hh' : homOn G R ≤ b := (small h).2.2
  have hcard := Finset.card_sdiff_add_card_eq_card ha
  omega

theorem remoteBound [Fintype V] (h : TraceSetting G net R P e r) (hx : X ⊆ R)
    (hy : Y ⊆ P) (hn : NoThree G X Y) (hr : Ranks G X Y) (l : Group G X Y p q S) :
    (S.image (color G (remote G Y p q))).card ≤ base G R P ^ 88 := by
  apply represent
  intro T ht hi
  let b := base G R P
  have hb : 4 ≤ b := (small h).1
  let Z := remote G Y p q
  have hl := (l.sub ht).makeRemote hx hy hn
  by_contra! hc
  have hc' : (b^24)^3*b^16 < T.card := by
    rw [show (b^24)^3*b^16 = b^88 by ring];exact hc
  obtain ⟨U,hu,hU,hs⟩ := hl.select h (S:=T)
    (fun i hi => ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hi⟩) hi
    (Y:=Y) (Finset.filter_subset ..) hc'
  have g := l.sub (hu.trans ht)
  have help (A) (ha : A ⊆ U) := (g.sub ha).makeRemote hx hy hn
  have inj (A) (ha : A ⊆ U) : Set.InjOn (color G Z) (A:Set _) :=
    fun _ hv _ hw => hi (hu (ha hv)) (hu (ha hw))
  have he : U.card ≤ b^9*b^14 := by
    apply Tiers.ordered U (neigh G U)
    · intro A ha
      exact (g.sub ha).chain h hx hy (help A ha) (inj A ha) (hs.sub ha) ha
    intro A ha
    exact g.antichain h hx hy hr ha (help A ha) (inj A ha) (hs.sub ha)
  rw [hU,← pow_add] at he
  exact (Nat.pow_lt_pow_right (by omega : 1 < b) (by decide : 9+14 < 24)).not_ge he

end Group
end SixVertexEH.Net
end
end
