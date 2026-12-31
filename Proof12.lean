import Proof11
import Proof05

-- Source NetClique.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}
variable {S T U : Finset (V × V)} {i j l : V × V}

theorem NoThree.colors [Fintype V] (hn : NoThree G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) (hr : Ranks G X Y) (l : Group G X Y p q S) :
    (S.image (color G Y)).card ≤ base G R P ^ 117 := by
  let A := joint G Y p q ∪ side G Y p q
  let B := side G Y q p ∪ remote G Y p q
  have h₁ := (l.nearColors h hx hy).trans (jointCost h hy)
  have h₂ := l.sideColors h hx hy hn
  have h₃ := l.swap.sideColors h hx hy hn
  rw [swapColors] at h₃
  have h₄ := l.remoteBound h hx hy hn hr
  have ha := splitTwo G S (Y:=A) (fun _ hx => Finset.mem_union.mp hx) h₁ h₂
  have hb := splitTwo G S (Y:=B) (fun _ hx => Finset.mem_union.mp hx) h₃ h₄
  have he (x) (hx : x ∈ Y) : x ∈ A ∨ x ∈ B := by
    simp only [A,B,Finset.mem_union,nearMem,sideMem,remoteMem,hx,true_and]
    tauto
  exact (splitTwo G S he ha hb).trans_eq (by ring)

theorem NoThree.bound [Fintype V] (hn : NoThree G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) :
    (traces G X Y).card ≤ base G R P ^ 123 := by
  apply byGroups h hx hy 117
  intro A ha hr p q S l
  exact (hn.sub ha (Finset.Subset.refl _)).colors h (ha.trans hx) hy hr l

theorem cliquePins [Fintype V] (h : TraceSetting G net R P e r) (hd : D ⊆ P) (hy : Y ⊆ P)
    (hp : p ∈ D) (hq : q ∈ D) (ht : t ∈ D)
    (hpq : G.Adj p q) (hpt : G.Adj p t) (hqt : G.Adj q t) (hm : Mutual G D Y)
    (hf : FreePins G R Y D F) : F.card ≤ base G R P ^ 123 := by
  let X := sectionRows G R Y D F p
  refine (Finset.card_le_card (allRows hf hp)).trans ?_
  rcases hm with he|he
  · exact (triple h hd hp hq ht hpq hpt hqt hf).bound h sectionSub hy
  have h₁ : Full G p X := fun _ ha => (sectionBit ha hp).mpr rfl
  have h₂ : EmptyTo G q X := fun _ ha => mt (sectionBit ha hq).mp hpq.ne.symm
  have hs := adjacentTest h sectionSub hy hpq h₁ h₂ (he _ hp) (he _ hq)
  exact (matchBound h sectionSub hy hs).trans
    ((kBound h).trans (Nat.pow_le_pow_right (by unfold base;omega) (by decide)))

end SixVertexEH.Net
end
end

-- Source TenPins.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}


theorem triangleFree (G : SimpleGraph V) (D : Finset V)
    (hn : ∀ p ∈ D, ∀ q ∈ D, ∀ t ∈ D, G.Adj p q → G.Adj p t → ¬ G.Adj q t)
    (k : ℕ) (h : k*(k+1) ≤ 2*D.card) :
    ∃ A ⊆ D, k ≤ A.card ∧ Anticomplete G A A := by
  induction k generalizing D with
  | zero => exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp [Anticomplete]⟩
  | succ k ih =>
    rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring] at h
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    let T := trace G p D
    have ht : T ⊆ D := Finset.filter_subset _ _
    by_cases hn' : k+1 ≤ T.card
    · exact ⟨T,ht,hn',fun _ hx _ hy => hn p hp _ (ht hx) _ (ht hy)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2⟩
    let B := D \ insert p T
    have hb : B ⊆ D := Finset.sdiff_subset
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hp ht)
    have he : p ∉ T := fun ht => G.loopless.irrefl _ (Finset.mem_filter.mp ht).2
    rw [Finset.card_insert_of_notMem he] at hc
    obtain ⟨A,ha,hA,h₀⟩ := ih B
      (fun _ hx _ hy _ hz => hn _ (hb hx) _ (hb hy) _ (hb hz)) (by unfold B; omega)
    have hp' : p ∉ A := fun ha' => (Finset.mem_sdiff.mp (ha ha')).2 (Finset.mem_insert_self ..)
    have h₁ : EmptyTo G p A := by
      intro q hq hadj
      exact (Finset.mem_sdiff.mp (ha hq)).2 (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hb (ha hq),hadj⟩))
    refine ⟨insert p A, Finset.insert_subset hp (ha.trans hb), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp'];omega
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl|hx' <;> rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact G.loopless.irrefl _
    · exact h₁ _ hy'
    · exact fun h => h₁ _ hx' h.symm
    exact h₀ _ hx' _ hy'

theorem pencilOf (h : 4 ≤ A.card) (ha : Anticomplete G A A) : ∃ s p q t, Pencil G A s p q t := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hc := Finset.card_erase_of_mem hs
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase s).card)
  have hc' := Finset.card_erase_of_mem hp
  obtain ⟨q,hq,t,ht,hqt⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A.erase s).erase p).card)
  simp only [Finset.mem_erase] at hp hq ht
  exact ⟨s,p,q,t,ha,hs,hp.2,hq.2.2,ht.2.2,hp.1.symm,hq.2.1.symm,ht.2.1.symm,
    hq.1.symm,ht.1.symm,hqt⟩

theorem restrict (hf : FreePins G R Y D F) (ha : A ⊆ D) : FreePins G R Y A F := by
  intro t ht S hs
  obtain ⟨v,hv,hv',he⟩ := hf _ ht _ (hs.trans ha)
  refine ⟨v,hv,hv',?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    rw [← he]
    exact Finset.mem_filter.mpr ⟨ha hp,hp'⟩
  intro hp
  have h' := hs hp
  rw [← he] at hp
  exact Finset.mem_filter.mpr ⟨h',(Finset.mem_filter.mp hp).2⟩

theorem tenPins [Fintype V] (h : TraceSetting G net R P e r) (hd : D ⊆ P) (hy : Y ⊆ P)
    (hD : 10 ≤ D.card) (hm : Mutual G D Y) (hf : FreePins G R Y D F) :
    F.card ≤ base G R P ^ 123 := by
  by_cases ht : ∃ p ∈ D, ∃ q ∈ D, ∃ t ∈ D, G.Adj p q ∧ G.Adj p t ∧ G.Adj q t
  · obtain ⟨_,hp,_,hq,_,ht',hpq,hpt,hqt⟩ := ht
    exact cliquePins h hd hy hp hq ht' hpq hpt hqt hm hf
  push Not at ht
  obtain ⟨A,ha,hA,he⟩ := triangleFree G D ht 4 (by omega)
  obtain ⟨s,p,q,t,l⟩ := pencilOf hA he
  have hm' : Mutual G A Y := hm.imp (fun h _ hx => h _ (ha hx)) (fun h _ hx => h _ (ha hx))
  exact (independent h (ha.trans hd) hy l hm' (restrict hf ha)).trans
    (Nat.pow_le_pow_right (by unfold base;omega) (by decide))

end SixVertexEH.Net
end
end

-- Source NetEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}


theorem byRestrictions {W : Type} [DecidableEq W] [DecidableEq I] (f : I → V → W) (S : Finset I)
    (H : ∀ i ∈ S, (X.image (f i)).card ≤ m)
    (hi : ∀ x ∈ X, ∀ y ∈ X, (∀ i ∈ S, f i x = f i y) → x = y) :
    X.card ≤ m ^ S.card := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    exact Finset.card_le_one.mpr (fun _ hx _ hy => hi _ hx _ hy (by simp))
  | @insert i S h ih =>
    rw [Finset.card_insert_of_notMem h,pow_succ']
    refine classes X (f i) (fun _ hx => Finset.mem_image_of_mem _ hx)
      (H i (Finset.mem_insert_self ..)) ?_
    intro A ha he
    refine ih (fun j hj => (Finset.card_le_card (Finset.image_mono _ ha)).trans
      (H j (Finset.mem_insert_of_mem hj))) ?_
    intro x hx y hy hxy
    apply hi _ (ha hx) _ (ha hy)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact he _ hx _ hy
    exact hxy _ hj

theorem twentyPins [Fintype V] (h : TraceSetting G net R P e r) :
    FreePins.Bound G R P 20 (base G R P ^ (123 * 2^20)) := by
  intro Y D hy hd _ hc F hf
  let Z (S : Finset V) := Y.filter fun y => trace G y D = S
  let f (S t : Finset V) := t ∩ Z S
  have he : base G R P ^ (123 * 2^20) = (base G R P ^ 123)^D.powerset.card := by
    rw [Finset.card_powerset,hc,pow_mul]
  rw [he]
  apply byRestrictions f
  · intro S hs
    have hS := Finset.mem_powerset.mp hs
    have hz : Z S ⊆ Y := Finset.filter_subset _ _
    by_cases h' : 10 ≤ S.card
    · apply tenPins h (hS.trans hd) (hz.trans hy) h' _ (restrict (hf.project hz) hS)
      left
      intro p hp y h'y
      apply (traceMember G (hS hp) y).mp
      rwa [(Finset.mem_filter.mp h'y).2]
    have ht : D \ S ⊆ D := Finset.sdiff_subset
    have h' : 10 ≤ (D \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card hS
      omega
    apply tenPins h (ht.trans hd) (hz.trans hy) h' _ (restrict (hf.project hz) ht)
    right
    intro p hp y h'y hpy
    have he' := (traceMember G (ht hp) y).mpr hpy
    rw [(Finset.mem_filter.mp h'y).2] at he'
    exact (Finset.mem_sdiff.mp hp).2 he'
  have sub (t) (ht : t ∈ F) : t ⊆ Y := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (hf.realized ht)
    exact Finset.filter_subset ..
  intro u hu v hv huv
  ext y
  by_cases hy' : y ∈ Y
  · let S := trace G y D
    have hy'' : y ∈ Z S := Finset.mem_filter.mpr ⟨hy',rfl⟩
    have he' : u ∩ Z S = v ∩ Z S := huv S (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    simpa only [Finset.mem_inter,hy'',and_true] using
      (show y ∈ u ∩ Z S ↔ y ∈ v ∩ Z S by rw [he'])
  exact iff_of_false (mt (@sub u hu y) hy') (mt (@sub v hv y) hy')

theorem tracesBound : ∃ D : ℝ, TraceCondition net D := by
  refine ⟨↑(20+123*2^20 : ℕ), Rows.ofBound (by decide) ?_⟩
  intro n G R P e r h X hx _ hi
  have h₁ : 1 ≤ base G R P := by unfold base;omega
  have h₂ : P.card+1 ≤ base G R P := by unfold base;omega
  have he := Roof.repLower hx hi
  rw [pow_add]
  exact he.trans ((FreePins.remove (twentyPins h) (one_le_pow₀ h₁)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)))

end SixVertexEH.Net

namespace SixVertexEH

/-- Theorem 11.1. The ordinary net. -/
theorem thm_11_1 : EH net := by
  apply Rows.applyLeaf 3 0 1 _ _ (by decide) Net.tracesBound
    Select.netIndex_eh Select.net_mix <;> unfold net <;> decide +kernel

end SixVertexEH
end
end

-- Source NineCases.lean
section
open SimpleGraph
namespace SixVertexEH.Reduction

/-- Remaining inputs to the positive direction after the net and the earlier leaf cases. -/
theorem sufficientOfFAndDomino {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : Fintype.card V = 6) (hF : EH graphF) (hd : EH domino)
    (ok : (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA))) : EH H :=
  sufficient H hn bull_eh pentagon_eh pathFive_eh graphN_eh graphJ_eh
    thm_9_1.1 thm_9_1.2.1 hF thm_9_1.2.2 thm_11_1 thm_6_1 thm_7_1 thm_8_1 hd ok



end SixVertexEH.Reduction
end

-- Source FPattern.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- Section 10, displayed forbidden configuration (TeX 2556–2560).
Positions are in the manuscript order in the complement. -/
theorem forbidden (h : Avoids J graphFᶜ)
    (hab : ¬J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d) (hae : J.Adj a x)
    (haf : ¬J.Adj a y) (hbc : ¬J.Adj b c) (hbd : J.Adj b d) (hbe : J.Adj b x)
    (hbf : ¬J.Adj b y) (hcd : ¬J.Adj c d) (hce : J.Adj c x) (hcf : J.Adj c y)
    (hde : ¬J.Adj d x) (hdf : ¬J.Adj d y) (hef : J.Adj x y) : False := by
  apply h
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=x) (f:=y)
  · unfold graphF;decide +kernel
  · exact iff_of_false hab (by unfold graphF;decide)
  · exact iff_of_true hac (by unfold graphF;decide)
  · exact iff_of_true had (by unfold graphF;decide)
  · exact iff_of_true hae (by unfold graphF;decide)
  · exact iff_of_false haf (by unfold graphF;decide)
  · exact iff_of_false hbc (by unfold graphF;decide)
  · exact iff_of_true hbd (by unfold graphF;decide)
  · exact iff_of_true hbe (by unfold graphF;decide)
  · exact iff_of_false hbf (by unfold graphF;decide)
  · exact iff_of_false hcd (by unfold graphF;decide)
  · exact iff_of_true hce (by unfold graphF;decide)
  · exact iff_of_true hcf (by unfold graphF;decide)
  · exact iff_of_false hde (by unfold graphF;decide)
  · exact iff_of_false hdf (by unfold graphF;decide)
  · exact iff_of_true hef (by unfold graphF;decide)

theorem compAvoid (h : Avoids G graphF) : Avoids Gᶜ graphFᶜ := by
  rintro ⟨e⟩
  have he := Embedding.complEquiv e
  rw [compl_compl,compl_compl] at he
  exact h ⟨he⟩

end SixVertexEH.FHouse
end
end

-- Source FComb.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- The incidences used in Section 10, retained upon passage to a subfamily. -/
structure Kit (J : SimpleGraph V) (B : I → Finset V) (e : I → V) (r : V) : Prop where
  free : Avoids J graphFᶜ
  sees : ∀ i j, ∀ x ∈ B j, J.Adj (e i) x ↔ i = j
  misses : ∀ i, ¬J.Adj r (e i)
  full : ∀ i, Full J r (B i)

namespace Kit

theorem ofComb [Fintype V] (h : Avoids G graphF)
    (hc : RootedComb Gᶜ Finset.univ B e r w) : Kit Gᶜ B e r :=
  ⟨compAvoid h, fun i j => (hc.2.1.2 i j).2,fun i => (hc.2.2.2 i).2.2.1,
    fun i => (hc.2.2.2 i).2.2.2.2⟩

variable (h : Kit J B e r)
include h

theorem narrow {L : Type} (ι : L ↪ I) (X : L → Finset V) (hx : ∀ i, X i ⊆ B (ι i)) :
    Kit J X (e ∘ ι) r :=
  ⟨h.free,fun i j _ hz => (h.sees (ι i) _ _ (hx j hz)).trans ι.injective.eq_iff,
    fun _ => h.misses _,fun i _ hz => h.full _ _ (hx i hz)⟩

theorem hit (hx : x ∈ B i) : J.Adj (e i) x := (h.sees _ _ _ hx).mpr rfl
theorem off (hij : i ≠ j) (hx : x ∈ B j) : ¬J.Adj (e i) x :=
  mt (h.sees _ _ _ hx).mp hij

/-- Observation (i), TeX 2569–2572. Use (h₂,z₀,h₁,z₂,h₀,h₃). -/
theorem diamond (hil : J.Adj (e i) (e l)) (hij : J.Adj (e i) (e j))
    (hik : J.Adj (e i) (e k)) (hlj : J.Adj (e l) (e j)) (hlk : J.Adj (e l) (e k))
    (hjk : j ≠ k) (hn : ¬J.Adj (e j) (e k)) : Anticomplete J (B i) (B j) := by
  have ij : i ≠ j := fun he => hij.ne (congrArg e he)
  have il : i ≠ l := fun he => hil.ne (congrArg e he)
  have ik : i ≠ k := fun he => hik.ne (congrArg e he)
  have lj : l ≠ j := fun he => hlj.ne (congrArg e he)
  intro x hx y hy he
  exact forbidden h.free (h.off ij.symm hx) hlj.symm (h.hit hy) hij.symm hn
    (fun u => h.off il.symm hx u.symm) he (h.hit hx).symm
    (fun u => h.off ik.symm hx u.symm) (h.off lj hy) hil.symm hlk
    (fun u => h.off ij hy u.symm) (fun u => h.off hjk.symm hy u.symm) hik

/-- Observation (ii), TeX 2573–2577. Use (y,hᵢ,r,hⱼ,x,z). -/
theorem third (he : J.Adj (e i) (e j)) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ B i) (hy : y ∈ B j) (hz : z ∈ B k)
    (hxy : J.Adj x y) (hxz : J.Adj x z) : J.Adj y z := by
  have hij : i ≠ j := fun h => he.ne (congrArg e h)
  by_contra hn
  exact forbidden h.free (fun u => h.off hij hy u.symm) (h.full _ _ hy).symm
    (h.hit hy).symm hxy.symm hn (fun u => h.misses _ u.symm) he (h.hit hx)
    (h.off hik hz) (h.misses _) (h.full _ _ hx) (h.full _ _ hz)
    (h.off hij.symm hx) (h.off hjk hz) hxz

/-- Rectangle with a single crossing edge, TeX 2642–2653. The outside
vertices may belong to the same tooth. -/
theorem zero (hij : i ≠ j) (hik : i ≠ k)
    (ha : a ∈ B i) (hb : b ∈ B i) (hy : y ∈ B j) (hz : z ∈ B k)
    (hab : ¬J.Adj a b) (hay : J.Adj a y) (hby : ¬J.Adj b y)
    (haz : ¬J.Adj a z) (hbz : ¬J.Adj b z) : ¬J.Adj y z := by
  intro he
  exact forbidden h.free hab hay (h.hit ha).symm (h.full _ _ ha).symm haz
    hby (h.hit hb).symm (h.full _ _ hb).symm hbz (fun u => h.off hij hy u.symm)
    (h.full _ _ hy).symm he (fun u => h.misses _ u.symm) (h.off hik hz) (h.full _ _ hz)

/-- Rectangle with three crossing edges, TeX 2653–2656. -/
theorem three (hij : i ≠ j) (hn : ¬J.Adj (e i) (e j))
    (ha : a ∈ B i) (hb : b ∈ B i) (hy : y ∈ B j) (hz : z ∈ B j)
    (hab : ¬J.Adj a b) (hay : J.Adj a y) (hby : J.Adj b y)
    (haz : J.Adj a z) (hbz : ¬J.Adj b z) : ¬J.Adj y z := by
  intro he
  exact forbidden h.free hab haz (h.hit ha).symm hay (fun u => h.off hij.symm ha u.symm)
    hbz (h.hit hb).symm hby (fun u => h.off hij.symm hb u.symm)
    (fun u => h.off hij hz u.symm) he.symm (h.hit hz).symm (h.off hij hy) hn (h.hit hy).symm

end Kit
end SixVertexEH.FHouse
end
end

-- Source FCuts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}

/-- One side of the affine representation varies with the choice of its vertex. -/
def Varies (X : I → Finset V) (f : I → I → V → Bool) (i j : I) : Prop :=
  ∃ x ∈ X i, ∃ y ∈ X i, f i j x ≠ f i j y

/-- The graph K of pairs varying in both directions. -/
def mutualGraph (X : I → Finset V) (f : I → I → V → Bool) : SimpleGraph I where
  Adj i j := i ≠ j ∧ Varies X f i j ∧ Varies X f j i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end SixVertexEH
end

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- Constancy along edges propagates across a connected induced graph. -/
theorem across {W : Type} (g : V → W) (hc : (subgraphOn J A).Connected)
    (step : ∀ x ∈ A, ∀ y ∈ A, J.Adj x y → g x = g y)
    (hx : x ∈ A) (hy : y ∈ A) : g x = g y := by
  suffices hh : ∀ u v : A, (subgraphOn J A).Reachable u v → g u.val = g v.val from
    hh ⟨x,hx⟩ ⟨y,hy⟩ (hc.preconnected _ _)
  intro u v h
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail u v _ he ih => exact ih.trans (step _ u.property _ v.property he)

theorem value (h : Varies X f i j) (b : Bool) : ∃ x ∈ X i, f i j x = b := by
  obtain ⟨a,ha,c,hc,hn⟩ := h
  by_cases he : f i j a = b
  · exact ⟨a,ha,he⟩
  exact ⟨c,hc,(by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ hn he⟩

theorem flat (h : ¬ Varies X f i j) (ha : a ∈ X i) (hb : b ∈ X i) :
    f i j a = f i j b := by
  by_contra h'
  exact h ⟨a,ha,b,hb,h'⟩

structure CutData (J : SimpleGraph V) (X : I → Finset V) (e : I → V) (r : V)
    (f : I → I → V → Bool) : Prop where
  comb : Kit J X e r
  conn : ∀ i, (subgraphOn Jᶜ (X i)).Connected
  aff : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, J.Adj x y ↔ f i j x ≠ f j i y

namespace CutData
variable (h : CutData J X e r f)
include h

theorem inhabited (i : I) : (X i).Nonempty := by
  obtain ⟨v⟩ := (h.conn i).nonempty
  exact ⟨_,v.property⟩

/-- Each varying cut is crossed by a nonedge (TeX 2692–2696). -/
theorem crossing (hv : Varies X f i j) :
    ∃ a ∈ X i, ∃ b ∈ X i, ¬J.Adj a b ∧ f i j a ≠ f i j b := by
  obtain ⟨x,hx,y,hy,hn⟩ := hv
  by_contra! hc
  exact hn (across (f i j) (h.conn i)
    (fun _ ha _ hb he => hc _ ha _ hb ((J.compl_adj ..).mp he).2) hx hy)

theorem hit (hij : i ≠ j) (hv : Varies X f i j) (hy : y ∈ X j) :
    ∃ x ∈ X i, J.Adj x y := by
  obtain ⟨x,hx,he⟩ := value hv (!(f j i y))
  exact ⟨x,hx,(h.aff i j hij _ hx _ hy).mpr (by rw [he];simp)⟩

theorem miss (hij : i ≠ j) (hv : Varies X f i j) (hy : y ∈ X j) :
    ∃ x ∈ X i, ¬J.Adj x y := by
  obtain ⟨x,hx,he⟩ := value hv (f j i y)
  exact ⟨x,hx,fun he' => (h.aff i j hij _ hx _ hy).mp he' he⟩

theorem different (hij : i ≠ j) (ha : a ∈ X i) (hb : b ∈ X i) (hy : y ∈ X j)
    (hab : f i j a ≠ f i j b) : J.Adj a y ↔ ¬J.Adj b y := by
  rw [h.aff i j hij _ ha _ hy,h.aff i j hij _ hb _ hy]
  exact (by decide : ∀ a b c : Bool, a ≠ b → (a ≠ c ↔ ¬ b ≠ c)) _ _ _ hab

theorem same (hij : i ≠ j) (ha : a ∈ X i) (hb : b ∈ X i) (hy : y ∈ X j)
    (hab : f i j a = f i j b) : J.Adj a y ↔ J.Adj b y := by
  rw [h.aff i j hij _ ha _ hy,h.aff i j hij _ hb _ hy,hab]

/-- A crossed cut and an edge to a third tooth force a second incidence. -/
theorem force (hij : i ≠ j) (hik : i ≠ k) (ha : a ∈ X i) (hb : b ∈ X i)
    (hy : y ∈ X j) (hz : z ∈ X k) (hab : ¬J.Adj a b)
    (hd : f i j a ≠ f i j b) (he : J.Adj y z) : J.Adj a z ∨ J.Adj b z := by
  have hh := h.different hij ha hb hy hd
  by_contra! hn
  by_cases hby : J.Adj b y
  · exact h.comb.zero hij hik hb ha hy hz (fun e => hab e.symm) hby
      (fun e => hh.mp e hby) hn.2 hn.1 he
  exact h.comb.zero hij hik ha hb hy hz hab (hh.mpr hby) hby hn.1 hn.2 he

end CutData
end SixVertexEH.FHouse
end
end

-- Source FNeighbors.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

namespace CutData
variable (h : CutData J X e r f)
include h

/-- Lines 2707–2713. A common neighbor in K forces an incidence to each
vertex of the far tooth, by applying the single-edge exclusion. -/
theorem shared (hij : (mutualGraph X f).Adj i j) (hik : (mutualGraph X f).Adj i k)
    (hjk : j ≠ k) (hz : z ∈ X k) : ∃ y ∈ X j, J.Adj y z := by
  obtain ⟨a,ha,b,hb,hab,hd⟩ := h.crossing hij.2.2
  obtain ⟨x,hx,hxz⟩ := h.hit hik.1 hik.2.1 hz
  rcases h.force hij.1.symm hjk ha hb hx hz hab hd hxz with he|he
  · exact ⟨a,ha,he⟩
  exact ⟨b,hb,he⟩

theorem complete (hij : (mutualGraph X f).Adj i j) (hik : (mutualGraph X f).Adj i k)
    (hjk : j ≠ k) (hn : ¬(mutualGraph X f).Adj j k) : CompleteTo J (X j) (X k) := by
  intro y hy z hz
  by_cases hv : Varies X f j k
  · have hs : ¬ Varies X f k j := fun hv' => hn ⟨hjk,hv,hv'⟩
    obtain ⟨z',hz',he⟩ := h.shared hik hij hjk.symm hy
    exact ((h.same hjk.symm hz' hz hy (flat hs hz' hz)).mp he).symm
  obtain ⟨y',hy',he⟩ := h.shared hij hik hjk hz
  exact (h.same hjk hy' hy hz (flat hv hy' hy)).mp he

/-- Lines 2715–2721. Differences on each nonedge of the tooth agree. -/
theorem edgeAgree (hij : (mutualGraph X f).Adj i j) (hik : (mutualGraph X f).Adj i k)
    (ha : a ∈ X i) (hb : b ∈ X i) (hab : ¬J.Adj a b) (he : f i k a = f i k b) :
    f i j a = f i j b := by
  by_cases hjk : j = k
  · exact hjk.symm ▸ he
  by_contra hd
  obtain ⟨z,hz,hn⟩ := h.miss hik.1.symm hik.2.2 ha
  obtain ⟨y,hy,hyz⟩ := h.shared hij hik hjk hz
  have h₀ : ¬J.Adj a z := fun u => hn u.symm
  exact h₀ ((h.force hij.1 hik.1 ha hb hy hz hab hd hyz).elim id
    (h.same hik.1 ha hb hz he).mpr)

theorem agree (hij : (mutualGraph X f).Adj i j) (hik : (mutualGraph X f).Adj i k)
    (ha : a ∈ X i) (hb : b ∈ X i) :
    f i j a = f i j b ↔ f i k a = f i k b := by
  let g (u : V) := f i j u ^^ f i k u
  have hv : ∀ p q s t : Bool, ((p ^^ q) = (s ^^ t)) ↔ (p = s ↔ q = t) := by decide
  apply (hv _ _ _ _).mp
  refine across g (h.conn i) ?_ ha hb
  intro x hx y hy he
  have hn := ((J.compl_adj ..).mp he).2
  exact (hv _ _ _ _).mpr ⟨h.edgeAgree hik hij hx hy hn,h.edgeAgree hij hik hx hy hn⟩

end CutData
end SixVertexEH.FHouse
end
end

-- Source FPath.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

namespace CutData
variable (h : CutData J X e r f)
include h

/-- Lines 2723–2737. For a nonedge of K, one endpoint of any
tooth edge is complete to the other tooth. -/
theorem fullSide (hil : i ≠ l) (hn : ¬(mutualGraph X f).Adj i l)
    (hx : x ∈ X i) (hd : d ∈ X l) (he : J.Adj x d) :
    Full J d (X i) ∨ Full J x (X l) := by
  by_cases hv : Varies X f i l
  · have hw : ¬Varies X f l i := fun hw => hn ⟨hil,hv,hw⟩
    exact .inr (fun _ hu => ((h.same hil.symm hd hu hx (flat hw hd hu)).mp he.symm).symm)
  exact .inl (fun _ hu => ((h.same hil hx hu hd (flat hv hx hu)).mp he).symm)

theorem matchBit (hij : (mutualGraph X f).Adj i j) (hb : b ∈ X j) (p : Prop) :
    ∃ x ∈ X i, (J.Adj b x ↔ p) := by
  by_cases hp : p
  · obtain ⟨x,hx,he⟩ := h.hit hij.1 hij.2.1 hb
    exact ⟨x,hx,iff_of_true he.symm hp⟩
  obtain ⟨x,hx,he⟩ := h.miss hij.1 hij.2.1 hb
  exact ⟨x,hx,iff_of_false (fun u => he u.symm) hp⟩

theorem selectEnds (hij : (mutualGraph X f).Adj i j) (hjk : (mutualGraph X f).Adj j k)
    (hkl : (mutualGraph X f).Adj k l) (hil : i ≠ l)
    (hn : ¬(mutualGraph X f).Adj i l) (hc : CompleteTo J (X j) (X l))
    (hb : b ∈ X j) :
    ∃ x ∈ X i, ∃ z ∈ X k, ∃ d ∈ X l, J.Adj d x ∧ ¬J.Adj d z ∧ (J.Adj b x ↔ J.Adj b z) := by
  obtain ⟨d,hd⟩ := h.inhabited l
  obtain ⟨a,ha,a',ha',haa,hdiff⟩ := h.crossing hij.2.1
  have h₀ : ∃ x ∈ X i, J.Adj x d := by
    rcases h.force hij.1 hil ha ha' hb hd haa hdiff (hc _ hb _ hd) with he|he
    · exact ⟨a,ha,he⟩
    exact ⟨a',ha',he⟩
  obtain ⟨x,hx,he⟩ := h₀
  rcases h.fullSide hil hn hx hd he with h₁|h₁
  · obtain ⟨z,hz,hzd⟩ := h.miss hkl.1 hkl.2.1 hd
    obtain ⟨x',hx',hh⟩ := h.matchBit hij hb (J.Adj b z)
    exact ⟨x',hx',z,hz,d,hd,h₁ _ hx',fun u => hzd u.symm,hh⟩
  obtain ⟨z,hz,hh⟩ := h.matchBit hjk.symm hb (J.Adj b x)
  obtain ⟨d',hd',hdz⟩ := h.miss hkl.1.symm hkl.2.2 hz
  exact ⟨x,hx,z,hz,d',hd',(h₁ _ hd').symm,hdz,hh.symm⟩

/-- Use the tuple (d,h_B,x,b,b',z) in TeX 2739–2742. -/
theorem pathImpossible (hij : (mutualGraph X f).Adj i j)
    (hjk : (mutualGraph X f).Adj j k) (hkl : (mutualGraph X f).Adj k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjl : j ≠ l)
    (hac : ¬(mutualGraph X f).Adj i k) (had : ¬(mutualGraph X f).Adj i l)
    (hbd : ¬(mutualGraph X f).Adj j l) : False := by
  have h₁ := h.complete hij.symm hjk hik hac
  have h₂ := h.complete hjk.symm hkl hjl hbd
  obtain ⟨b,hb,t,ht,hbt,hi⟩ := h.crossing hij.2.2
  have hk := mt (h.agree hij.symm hjk hb ht).mpr hi
  obtain ⟨x,hx,z,hz,d,hd,hdx,hdz,hxz⟩ := h.selectEnds hij hjk hkl hil had h₂ hb
  have hx' := h.different hij.1.symm hb ht hx hi
  have hz' := h.different hjk.1 hb ht hz hk
  have contra (a c) (ha : a ∈ X j) (hc : c ∈ X j) (hn : ¬J.Adj a c)
      (hax : ¬J.Adj a x) (haz : ¬J.Adj a z) (hcx : J.Adj c x) (hcz : J.Adj c z) : False :=
    forbidden h.comb.free (fun he => h.comb.off hjl hd he.symm) hdx
      (h₂ _ ha _ hd).symm (h₂ _ hc _ hd).symm hdz (h.comb.off hij.1.symm hx)
      (h.comb.hit ha) (h.comb.hit hc) (h.comb.off hjk.1 hz) (fun he => hax he.symm)
      hcx.symm (h₁ _ hx _ hz) hn haz hcz
  by_cases hbx : J.Adj b x
  · exact contra t b ht hb (fun he => hbt he.symm)
      (hx'.mp hbx) (hz'.mp (hxz.mp hbx)) hbx (hxz.mp hbx)
  have hbz := mt hxz.mpr hbx
  exact contra b t hb ht hbt hbx hbz (not_not.mp (mt hx'.mpr hbx))
    (not_not.mp (mt hz'.mpr hbz))

theorem cograph : Avoids (mutualGraph X f) (pathGraph 4) := by
  rintro ⟨p⟩
  apply h.pathImpossible (i:=p 0) (j:=p 1) (k:=p 2) (l:=p 3)
  · exact p.map_adj_iff.mpr (by decide)
  · exact p.map_adj_iff.mpr (by decide)
  · exact p.map_adj_iff.mpr (by decide)
  · exact p.injective.ne (by decide)
  · exact p.injective.ne (by decide)
  · exact p.injective.ne (by decide)
  · exact mt p.map_adj_iff.mp (by decide)
  · exact mt p.map_adj_iff.mp (by decide)
  · exact mt p.map_adj_iff.mp (by decide)

end CutData
end SixVertexEH.FHouse

namespace SixVertexEH
variable {V I : Type}
/-- Lemma 10.3. On the retained indices with their connected and
complement-connected pieces, the graph of mutual variation is a cograph.
Equality of cuts up to swapping sides is equality of the two equivalence relations. -/
theorem lem_10_3 [Fintype V] [Fintype I] (G : SimpleGraph V) (T : ℕ) (w : ℝ)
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
      ∀ x ∈ X i, ∀ y ∈ X i, f i j x = f i j y ↔ f i k x = f i k y := by

  obtain ⟨hg,_,hb,_,_,hx,hf⟩ := hyp
  have h : FHouse.CutData Gᶜ X (e ∘ ι) r f :=
    ⟨(FHouse.Kit.ofComb hg hb).narrow ι X (fun i => (hx i).1.trans (hx i).2.1),
     fun i => by rw [compl_compl];exact (hx i).2.2.2.2,hf⟩
  exact ⟨h.cograph,fun _ _ _ hij hik _ ha _ hb => h.agree hij hik ha hb⟩

end SixVertexEH
end
end

-- Source FMatrix.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- The incidence bit in TeX 2671–2690. -/
def bit (J : SimpleGraph V) (a b : V) : Bool := decide (J.Adj a b)

@[simp] theorem bit_true : bit J a b = true ↔ J.Adj a b := by simp [bit]

theorem bit_symm : bit J a b = bit J b a := by simp [bit,J.adj_comm a b]

namespace Kit
variable (h : Kit J B e r)
include h

theorem rectStep (hij : i ≠ j) (hc : J.Adj (e i) (e j) → Anticomplete J (B i) (B j))
    (ha : a ∈ B i) (hb : b ∈ B i) (hy : y ∈ B j) (hz : z ∈ B j)
    (hab : ¬ J.Adj a b) (hyz : J.Adj y z)
    (hay : J.Adj a y) (hby : ¬ J.Adj b y) : bit J a z ≠ bit J b z := by
  intro he
  have hh : J.Adj a z ↔ J.Adj b z := by rw [← bit_true,he,bit_true]
  by_cases haz : J.Adj a z
  · exact h.three hij (fun u => hc u _ ha _ hy hay) ha hb hz hy hab haz (hh.mp haz) hay hby hyz.symm
  exact h.zero hij hij ha hb hy hz hab hay hby haz (mt hh.mpr haz) hyz

theorem rect (hij : i ≠ j) (hc : J.Adj (e i) (e j) → Anticomplete J (B i) (B j))
    (ha : a ∈ B i) (hb : b ∈ B i) (hy : y ∈ B j) (hz : z ∈ B j)
    (hab : ¬ J.Adj a b) (hyz : J.Adj y z) :
    (bit J a y ^^ bit J b y) = (bit J a z ^^ bit J b z) := by
  have step (u v) (hu : u ∈ B j) (hv : v ∈ B j) (he : J.Adj u v)
      (hn : bit J a u ≠ bit J b u) : bit J a v ≠ bit J b v := by
    by_cases h₀ : J.Adj a u
    · exact h.rectStep hij hc ha hb hu hv hab he h₀ (fun h₁ =>
        hn ((bit_true.mpr h₀).trans (bit_true.mpr h₁).symm))
    have h₁ : J.Adj b u := by
      by_contra hm
      exact hn (by simp [bit,h₀,hm])
    exact (h.rectStep hij hc hb ha hu hv (fun e => hab e.symm) he h₁ h₀).symm
  exact (by decide : ∀ p q u v : Bool, (p ≠ q ↔ u ≠ v) → (p ^^ q) = (u ^^ v))
    _ _ _ _ ⟨step _ _ hy hz hyz,step _ _ hz hy hyz.symm⟩

/-- Propagate first through J[Cⱼ], then through the complement on Xᵢ. -/
theorem matrix (hij : i ≠ j) (hc : J.Adj (e i) (e j) → Anticomplete J (B i) (B j))
    (hi : A ⊆ B i) (hj : D ⊆ B j) (ca : (subgraphOn Jᶜ A).Connected)
    (cd : (subgraphOn J D).Connected)
    (ha : a ∈ A) (hb : b ∈ A) (hy : y ∈ D) (hz : z ∈ D) :
    (bit J a y ^^ bit J b y) = (bit J a z ^^ bit J b z) := by
  have swap : ∀ p q u v : Bool, ((p ^^ q) = (u ^^ v)) ↔ ((p ^^ u) = (q ^^ v)) := by decide
  apply (swap _ _ _ _).mpr
  refine across (fun t => bit J t y ^^ bit J t z) ca ?_ ha hb
  intro u hu v hv he
  apply (swap _ _ _ _).mp
  refine across (fun t => bit J u t ^^ bit J v t) cd ?_ hy hz
  exact fun _ hs _ ht => h.rect hij hc (hi hu) (hi hv) (hj hs) (hj ht) ((J.compl_adj ..).mp he).2

end Kit
end SixVertexEH.FHouse
end
end

-- Source FAffine.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- Choose base rows coherently for the two directions of each unordered pair.
The order of the indices is used only to choose the base side. -/
theorem affine [Fintype I] (h : Kit J B e r)
    (hc : ∀ i j, J.Adj (e i) (e j) → Anticomplete J (B i) (B j))
    (hp : ∀ i, X i ⊆ C i ∧ C i ⊆ B i ∧ (subgraphOn J (C i)).Connected ∧
      (subgraphOn Jᶜ (X i)).Connected) :
    ∃ f : I → I → V → Bool, CutData J X e r f := by
  have ne (i : I) : ∃ x, x ∈ X i := by
    obtain ⟨u⟩ := (hp i).2.2.2.nonempty
    exact ⟨_,u.property⟩
  choose v hv using ne
  let rank := Fintype.equivFin I
  let f (i j : I) (x : V) :=
    if rank i < rank j then bit J x (v j) ^^ bit J (v i) (v j) else bit J (v j) x
  have hb (i) := (hp i).1.trans (hp i).2.1
  refine ⟨f,h.narrow (Function.Embedding.refl I) X hb, fun i => (hp i).2.2.2,?_⟩
  have step (i j) (hl : rank i < rank j) (x) (hx : x ∈ X i) (y) (hy : y ∈ X j) :
      J.Adj x y ↔ f i j x ≠ f j i y := by
    have hm := h.matrix (fun he : i = j => hl.ne (congrArg rank he)) (hc i j)
      (hb i) (hp j).2.1 (hp i).2.2.2 (hp j).2.2.1 hx (hv i)
      ((hp j).1 hy) ((hp j).1 (hv j))
    simp only [f,hl,hl.not_gt,↓reduceIte]
    rw [← hm,← bit_true]
    exact (by decide : ∀ p q : Bool, p = true ↔ (p ^^ q) ≠ q) _ _
  intro i j hij x hx y hy
  rcases lt_or_gt_of_ne (rank.injective.ne hij) with hl|hl
  · exact step _ _ hl _ hx _ hy
  rw [J.adj_comm,ne_comm]
  exact step _ _ hl _ hy _ hx

end SixVertexEH.FHouse
end
end

-- Source FArrow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- The one-sided variation relation in lines 2696–2698. -/
def Arrow (X : I → Finset V) (f : I → I → V → Bool) (i j : I) :=
  i ≠ j ∧ Varies X f i j ∧ ¬Varies X f j i

namespace CutData
variable (h : CutData J X e r f)
include h

theorem uniform (hij : i ≠ j) (hn : ¬ Varies X f j i) (hx : x ∈ X i)
    (hy : y ∈ X j) (he : J.Adj x y) : Full J x (X j) :=
  fun _ hz => ((h.same hij.symm hy hz hx (flat hn hy hz)).mp he.symm).symm

theorem nested (hij : Arrow X f i j) (hjk : Arrow X f j k) (hx : x ∈ X i)
    (hz : z ∈ X k) (he : J.Adj x z) : Full J x (X j) := by
  obtain ⟨a,ha,b,hb,hab,hv⟩ := h.crossing hjk.2.1
  rcases h.force hjk.1 hij.1.symm ha hb hz hx hab hv he.symm with u|u
  · exact h.uniform hij.1 hij.2.2 hx ha u.symm
  exact h.uniform hij.1 hij.2.2 hx hb u.symm

/-- Transitivity and nesting, TeX 2758–2767. -/
theorem trans (hij : Arrow X f i j) (hjk : Arrow X f j k) : Arrow X f i k := by
  have hik : i ≠ k := by
    rintro rfl
    exact hij.2.2 hjk.2.1
  obtain ⟨y,hy⟩ := h.inhabited j
  obtain ⟨x,hx,hn⟩ := h.miss hij.1 hij.2.1 hy
  have empty : EmptyTo J x (X k) := fun _ hz he => hn (h.nested hij hjk hx hz he _ hy)
  have hki : ¬Varies X f k i := by
    intro hv
    obtain ⟨z,hz,he⟩ := h.hit hik.symm hv hx
    exact empty _ hz he.symm
  refine ⟨hik,?_,hki⟩
  obtain ⟨z,hz⟩ := h.inhabited k
  obtain ⟨t,ht,he⟩ := h.hit hjk.1 hjk.2.1 hz
  obtain ⟨a,ha,b,hb,hab,hv⟩ := h.crossing hij.2.1
  by_contra hflat
  rcases h.force hij.1 hik ha hb ht hz hab hv he with u|u
  · exact empty z hz ((h.same hik ha hx hz (flat hflat ha hx)).mp u)
  exact empty z hz ((h.same hik hb hx hz (flat hflat hb hx)).mp u)

end CutData
end SixVertexEH.FHouse
end
end

-- Source FClasses.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {S : Finset I} {T : ℕ}

theorem largest {W : Type} [DecidableEq W] (g : V → W) (D : Finset W)
    (ha : A.Nonempty) (hg : ∀ x ∈ A, g x ∈ D) (hd : D.card ≤ T) :
    ∃ U ⊆ A, A.card ≤ T*U.card ∧ ∀ x ∈ U, ∀ y ∈ U, g x = g y := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image D
    (fun j => (A.filter fun x => g x = j).card) ⟨_,hg a ha⟩
  refine ⟨_,Finset.filter_subset (fun x => g x = u) A,?_,fun _ hx _ hy =>
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩
  by_contra! h
  obtain ⟨j,hj,hj'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hg
    ((Nat.mul_le_mul_right _ hd).trans_lt h)
  exact hj'.not_ge (hm j hj)

/-- Successors whose entire tooth is seen. In a chain this is an initial
segment of the successors (TeX 2769–2776). -/
def profile (J : SimpleGraph V) (X : I → Finset V) (f : I → I → V → Bool)
    (S : Finset I) (i : I) (x : V) :=
  S.filter (fun j => Arrow X f i j ∧ Full J x (X j))

namespace CutData
variable (h : CutData J X e r f)
include h

theorem comparable (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Arrow X f i j ∨ Arrow X f j i)
    (hx : x ∈ X i) (hy : y ∈ X i) :
    profile J X f S i x ⊆ profile J X f S i y ∨ profile J X f S i y ⊆ profile J X f S i x := by
  by_contra! hn
  obtain ⟨j,hj,h₁⟩ := Finset.not_subset.mp hn.1
  obtain ⟨k,hk,h₂⟩ := Finset.not_subset.mp hn.2
  have hjk : j ≠ k := fun he => h₁ (he.symm ▸ hk)
  obtain ⟨hj,hij,hxj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk,hik,hyk⟩ := Finset.mem_filter.mp hk
  rcases hs j hj k hk hjk with hh|hh
  · obtain ⟨z,hz⟩ := h.inhabited k
    exact h₁ (Finset.mem_filter.mpr ⟨hj,hij,h.nested hij hh hy hz (hyk _ hz)⟩)
  obtain ⟨z,hz⟩ := h.inhabited j
  exact h₂ (Finset.mem_filter.mpr ⟨hk,hik,h.nested hik hh hx hz (hxj _ hz)⟩)

theorem chainClass (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Arrow X f i j ∨ Arrow X f j i)
    (ht : S.card ≤ T) (hi : i ∈ S) :
    ∃ U ⊆ X i, (X i).card ≤ T*U.card ∧
      ∀ j ∈ S, i ≠ j → ∀ x ∈ U, ∀ y ∈ U, f i j x = f i j y := by
  let g (x : V) := profile J X f S i x
  have hl (x : V) (_ : x ∈ X i) : (g x).card ∈ Finset.range T := by
    apply Finset.mem_range.mpr
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) ht
    exact ⟨Finset.filter_subset ..,fun h => (Finset.mem_filter.mp (h hi)).2.1.1 rfl⟩
  obtain ⟨U,hu,hc,he⟩ := largest (fun x => (g x).card) _ (h.inhabited i) hl
    (Finset.card_range T).le
  refine ⟨U,hu,hc,?_⟩
  intro j hj hn x hx y hy
  have hx' := hu hx
  have hy' := hu hy
  rcases hs i hi j hj hn with hij|hji
  swap
  · exact flat hji.2.2 hx' hy'
  have eq : g x = g y := by
    rcases h.comparable hs hx' hy' with hh|hh
    · exact Finset.eq_of_subset_of_card_le hh (he x hx y hy).ge
    exact (Finset.eq_of_subset_of_card_le hh (he x hx y hy).le).symm
  obtain ⟨z,hz⟩ := h.inhabited j
  have mem (x) (hx : x ∈ X i) : j ∈ g x ↔ J.Adj x z :=
    ⟨fun hj' => (Finset.mem_filter.mp hj').2.2 _ hz,fun h' =>
      Finset.mem_filter.mpr ⟨hj,hij,h.uniform hn hij.2.2 hx hz h'⟩⟩
  by_contra hd
  have diff := h.different hn hx' hy' hz hd
  rw [← mem x hx',← mem y hy',eq] at diff
  exact iff_not_self diff

end CutData
end SixVertexEH.FHouse
end
end

-- Source FLong.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {S : Finset I} {T : ℕ} {b₀ : ℝ}

/-- A set of indices on which the cuts at each index can all be fixed. -/
def FixedCuts (X : I → Finset V) (f : I → I → V → Bool) (S : Finset I) (T : ℕ) : Prop :=
  ∀ i ∈ S, ∃ U ⊆ X i, (X i).card ≤ T*U.card ∧
    ∀ j ∈ S, i ≠ j → ∀ x ∈ U, ∀ y ∈ U, f i j x = f i j y

namespace CutData
variable (h : CutData J X e r f)
include h

theorem cliqueClass (hs : (mutualGraph X f).IsClique S) (ht : 2 ≤ T) :
    FixedCuts X f S T := by
  intro i hi
  by_cases hn : ∃ j ∈ S, i ≠ j
  · obtain ⟨j,hj,hij⟩ := hn
    obtain ⟨U,hu,hc,hv⟩ := largest (f i j) Finset.univ (h.inhabited i)
      (fun _ _ => Finset.mem_univ _) (by simpa using ht)
    refine ⟨U,hu,hc,?_⟩
    intro k hk hik x hx y hy
    exact (h.agree (hs hi hj hij) (hs hi hk hik) (hu hx) (hu hy)).mp (hv _ hx _ hy)
  exact ⟨_,Finset.Subset.refl _,Nat.le_mul_of_pos_left _ (by omega),fun j hj hij =>
    (hn ⟨j,hj,hij⟩).elim⟩

theorem stableClass (hs : (mutualGraph X f).IsIndepSet S) (ht : S.card ≤ T)
    (hb : 1 ≤ b₀) (hw : b₀^2 ≤ sz S) :
    ∃ A ⊆ S, b₀ ≤ sz A ∧ FixedCuts X f A T := by
  by_contra he
  let n := ⌈b₀⌉₊ - 1
  have bound (A : Finset I) (ha : A ⊆ S) (hf : FixedCuts X f A T) : A.card ≤ n := by
    have hl : sz A < b₀ := lt_of_not_ge (fun hu => he ⟨A,ha,hu,hf⟩)
    have hn : (A.card:ℝ) < (⌈b₀⌉₊:ℝ) := hl.trans_le (Nat.le_ceil _)
    have : A.card < ⌈b₀⌉₊ := by exact_mod_cast hn
    unfold n;omega
  have hc : S.card ≤ n*n := by
    apply Tiers.orderBound S (Arrow X f) (fun _ _ ha => ha.1 rfl)
      (fun _ _ _ _ _ _ => h.trans)
    · intro A ha hchain
      exact bound A ha (fun _ hi => h.chainClass hchain ((Finset.card_le_card ha).trans ht) hi)
    intro A ha hanti
    apply bound A ha
    intro i hi
    have hT : 1 ≤ T := (Finset.card_pos.mpr ⟨_,ha hi⟩).trans_le ht
    refine ⟨_,Finset.Subset.refl _,Nat.le_mul_of_pos_left _ hT,?_⟩
    intro j hj hij x hx y hy
    apply flat _ hx hy
    intro hv
    exact hanti _ hi _ hj ⟨hij,hv,fun hv' => hs (ha hi) (ha hj) hij ⟨hij,hv,hv'⟩⟩
  have hp : 0 < ⌈b₀⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hn : (n:ℝ) < b₀ := by
    unfold n
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ b₀)]
  have hh : sz S ≤ (n:ℝ)*n := by unfold sz;exact_mod_cast hc
  rw [sq] at hw
  exact (mul_self_lt_mul_self (Nat.cast_nonneg _) hn).not_ge (hw.trans hh)

theorem chooseCuts [Fintype I] (ht : 2 ≤ T) (hi : Fintype.card I ≤ T) (hb : 1 ≤ b₀)
    (hw : b₀^4 ≤ (Fintype.card I:ℝ)) :
    ∃ A : Finset I, b₀ ≤ sz A ∧ FixedCuts X f A T := by
  have hne : (Finset.univ : Finset I).Nonempty := by
    have hu : 0 < (Fintype.card I:ℝ) := (pow_pos (by linarith : 0 < b₀) 4).trans_le hw
    exact Finset.card_pos.mp (by rw [Finset.card_univ];exact_mod_cast hu)
  obtain ⟨U,D,_,_,hu,hd,hc⟩ := Cog.productBound _ h.cograph _ hne
  by_cases hU : b₀ ≤ sz U
  · exact ⟨U,hU,h.cliqueClass hu ht⟩
  have hD : b₀^2 ≤ sz D := by
    by_contra! he
    rw [Finset.card_univ] at hc
    have hl : (Fintype.card I:ℝ) ≤ sz U * sz D := by unfold sz;exact_mod_cast hc
    have hlt := (mul_le_mul_of_nonneg_right (le_of_not_ge hU) (Count.nn D)).trans_lt
      (mul_lt_mul_of_pos_left he (by linarith : 0 < b₀))
    have hb' : b₀*b₀^2 ≤ b₀^4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hb (by decide)
    exact hlt.not_ge (hb'.trans (hw.trans hl))
  obtain ⟨A,_,hh⟩ := h.stableClass hd ((Finset.card_le_univ D).trans hi) hb hD
  exact ⟨A,hh⟩

end CutData
end SixVertexEH.FHouse
end
end

-- Source FBlocks.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {S : Finset I} {T : ℕ} {b₀ : ℝ} [Fintype V]

theorem pureOn (S : Finset I) (U : I → Finset V) (hw : 0 < w)
    (hU : ∀ i ∈ S, w ≤ sz (U i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j))
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → CompleteTo J (U i) (U j) ∨ Anticomplete J (U i) (U j)) :
    PureBlockade J Finset.univ S.card w := by
  let ι : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let p := fun j => (ι j).val
  have inj : Function.Injective p := Subtype.val_injective.comp ι.injective
  have mem (j) : p j ∈ S := (ι j).property
  exact ⟨U ∘ p,⟨fun i =>
    ⟨Finset.subset_univ _,Count.nonempty (hw.trans_le (hU _ (mem i))),hU _ (mem i)⟩,
    fun i j hij => hd _ (mem i) _ (mem j) (inj.ne hij)⟩,
    fun i j hij => hp _ (mem i) _ (mem j) (inj.ne hij)⟩

theorem CutData.block [Fintype I] (h : CutData J X e r f) (hw : 0 < w)
    (ht : 2 ≤ T) (hi : Fintype.card I ≤ T) (hb : 1 ≤ b₀)
    (hI : b₀^4 ≤ (Fintype.card I:ℝ))
    (hx : ∀ i, T*w ≤ sz (X i)) (hd : Pairwise fun i j => Disjoint (X i) (X j)) :
    ∃ k : ℕ, b₀ ≤ (k:ℝ) ∧ k ≤ T ∧ PureBlockade J Finset.univ k w := by
  obtain ⟨S,hs,hS⟩ := h.chooseCuts ht hi hb hI
  unfold FixedCuts at hS
  choose! U hu hh he using hS
  have hp : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hU (i) (hi : i ∈ S) : w ≤ sz (U i) := by
    apply le_of_mul_le_mul_left _ hp
    exact (hx i).trans (by unfold sz;exact_mod_cast hh _ hi)
  refine ⟨S.card,hs,(Finset.card_le_univ S).trans hi,pureOn S U hw hU
    (fun _ ha _ hb hn => (hd hn).mono (hu _ ha) (hu _ hb)) ?_⟩
  intro i hi j hj hij
  obtain ⟨a,ha⟩ := Count.nonempty (hw.trans_le (hU _ hi))
  obtain ⟨b,hb⟩ := Count.nonempty (hw.trans_le (hU _ hj))
  have eqv (x) (hx : x ∈ U i) (y) (hy : y ∈ U j) : J.Adj x y ↔ f i j a ≠ f j i b := by
    rw [h.aff _ _ hij _ (hu _ hi hx) _ (hu _ hj hy),
      he _ hi _ hj hij _ hx _ ha,he _ hj _ hi hij.symm _ hy _ hb]
  by_cases hn : f i j a = f j i b
  · exact .inr (fun x hx y hy he => (eqv x hx y hy).mp he hn)
  exact .inl (fun x hx y hy => (eqv x hx y hy).mpr hn)

end SixVertexEH.FHouse
end
end

-- Source FChunks.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
open Transfer
variable {V : Type} {X : Finset V} {G J : SimpleGraph V} {s l T : ℕ} {w d : ℝ}

/-- If no piece is large, combine entire pieces until first reaching s. -/
theorem exactPieces (hs : 1 ≤ s) (hx : s ≤ X.card) (h : ¬ HasChunk G X s) :
    ∃ A ⊆ X, s ≤ A.card ∧ A.card+1 < 2*s ∧ Anticomplete G A (X \ A) := by
  let T := X.powerset.filter (fun A => A.card < s ∧ Anticomplete G A (X \ A))
  have ht : ∅ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp;omega,by simp [Anticomplete]⟩
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,ht⟩
  obtain ⟨ha,hsize,hae⟩ := Finset.mem_filter.mp hA
  have ha' := Finset.mem_powerset.mp ha
  have hx' : (X \ A).Nonempty := by
    rw [← Finset.card_pos,Finset.card_sdiff_of_subset ha'];omega
  obtain ⟨B,hb,hb',hbs,hbe⟩ := piece hs hx' (fun hh => h (chunkMono hh Finset.sdiff_subset))
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    (fun _ hu hv => (Finset.mem_sdiff.mp (hb hv)).2 hu)
  have hu := Finset.union_subset ha' (hb.trans Finset.sdiff_subset)
  have he : Anticomplete G (A ∪ B) (X \ (A ∪ B)) := by
    intro x hx y hy
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    have hm := Finset.mem_sdiff.mpr ⟨hy,fun h => hn (Finset.mem_union_left B h)⟩
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hae x hx y hm
    · exact hbe x hx y (Finset.mem_sdiff.mpr ⟨hm,fun h => hn (Finset.mem_union_right A h)⟩)
  have hc := Finset.card_union_of_disjoint hd
  have := Finset.card_pos.mpr hb'
  refine ⟨_,hu,?_,by omega,he⟩
  by_contra! hlt
  have hbig := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hlt,he⟩)
  omega

/-- Lines 2665–2670. The strict estimate for both summands avoids any
loss from rounding the threshold up to an integer. -/
theorem combinePieces (hw : 0 < w) (h : ¬ HasChunk G X ⌈w⌉₊)
    (hx : l*(2*w) ≤ sz X) :
    ∃ B : Fin l → Finset V, Blocks X B w ∧ Pairwise (fun i j => Anticomplete G (B i) (B j)) := by
  induction l generalizing X with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hx
    have h0 : 0 ≤ l*(2*w) := by positivity
    have hm : ⌈w⌉₊ ≤ X.card := Nat.ceil_le.mpr (by change w ≤ sz X;linarith)
    obtain ⟨A,ha,h₁,h₂,he⟩ := exactPieces (Nat.ceil_pos.mpr hw) hm h
    have hl : sz A < 2*w := by
      have hl' : sz A + 2 ≤ 2*(⌈w⌉₊:ℝ) := by
        unfold sz
        exact_mod_cast (by omega : A.card+2 ≤ 2*⌈w⌉₊)
      linarith [Nat.ceil_lt_add_one hw.le]
    obtain ⟨B,hB,hb⟩ := ih (X := X \ A) (fun hu => h (chunkMono hu Finset.sdiff_subset))
      (by rw [Count.sub ha];linarith)
    have hA : w ≤ sz A := Nat.ceil_le.mp h₁
    exact Bulk.prepend ha Finset.sdiff_subset (Finset.disjoint_left.mpr
      (fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu)) he
      (Count.nonempty (hw.trans_le hA)) hA hB hb

variable [Fintype V]

theorem extractChunk (hw : 0 < w) (hx : T*(2*w) ≤ sz X) (hd : d ≤ w)
    (hG : G = J ∨ G = Jᶜ) (hn : ¬PureBlockade J Finset.univ T d) :
    ∃ Y ⊆ X, w ≤ sz Y ∧ (subgraphOn G Y).Connected := by
  by_cases h : HasChunk G X ⌈w⌉₊
  · obtain ⟨Y,hy,hy',hc⟩ := h
    exact ⟨Y,hy,Nat.ceil_le.mp hy'.ge,hc⟩
  obtain ⟨B,hb,hp⟩ := combinePieces hw h hx
  apply False.elim
  apply hn
  refine ⟨B,⟨fun i => ⟨Finset.subset_univ _,(hb.1 i).2.1,hd.trans (hb.1 i).2.2⟩,hb.2⟩,?_⟩
  intro i j hij
  rcases hG with hG|hG <;> subst G
  · exact .inr (hp hij)
  left
  intro x hx y hy
  by_contra he
  exact hp hij x hx y hy ((J.compl_adj ..).mpr
    ⟨fun e => Finset.disjoint_left.mp (hb.2 hij) hx (e.symm ▸ hy),he⟩)

theorem chunks (hw : 0 < w) (ht : 1 ≤ (T:ℝ)) (hx : w ≤ sz X)
    (hn : ¬PureBlockade J Finset.univ T (w/(4*(T:ℝ)^2))) :
    ∃ C : Finset V, ∃ Y : Finset V, Y ⊆ C ∧ C ⊆ X ∧ w/(4*(T:ℝ)^2) ≤ sz Y ∧
      (subgraphOn J C).Connected ∧ (subgraphOn Jᶜ Y).Connected := by
  have ht' : 0 < (T:ℝ) := by linarith
  have hw' : w/(4*(T:ℝ)^2) ≤ w/(2*T) := div_le_div_of_nonneg_left hw.le
    (by positivity) (by nlinarith)
  obtain ⟨C,hc,hl,he⟩ := extractChunk (G:=J) (by positivity) (le_trans (le_of_eq
    (show T*(2*(w/(2*T))) = w by field_simp)) hx) hw' (.inl rfl) hn
  obtain ⟨Y,hy,hl',he'⟩ := extractChunk (G:=Jᶜ) (by positivity) (le_trans (le_of_eq
    (show T*(2*(w/(4*(T:ℝ)^2))) = w/(2*T) by field_simp;norm_num)) hl) le_rfl (.inr rfl) hn
  exact ⟨C,Y,hy,hc,hl',he,he'⟩

end SixVertexEH.FHouse
end
end

-- Source FAfter.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {T : ℕ} {Y : Fin T → Finset V} {p : Fin T → V} [Fintype V]

theorem second (hg : Avoids G graphF) (ht : 4 ≤ T) (hw : 0 < w)
    (hb : RootedComb Gᶜ Finset.univ Y p r w)
    (S : Finset (Fin T)) (hs : (T:ℝ)^(1/4:ℝ) ≤ sz S)
    (ha : ∀ i ∈ S, ∀ j ∈ S, Gᶜ.Adj (p i) (p j) → Anticomplete Gᶜ (Y i) (Y j)) :
    ∃ k : ℕ, (T:ℝ)^(1/16:ℝ) ≤ (k:ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w/(T:ℝ)^4) := by
  have ht' : (4:ℝ) ≤ T := by exact_mod_cast ht
  have hp : 0 < (T:ℝ) := by linarith
  have ht₁ : 1 ≤ (T:ℝ) := by linarith
  have hwi : T*(w/(T:ℝ)^4) ≤ w/(4*(T:ℝ)^2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ w*(T:ℝ)^3 by positivity)]
  by_cases h : PureBlockade Gᶜ Finset.univ T (w/(4*(T:ℝ)^2))
  · obtain ⟨U,hu,h⟩ := h
    have hu' := (le_mul_of_one_le_left (by positivity : 0 ≤ w/(T:ℝ)^4) ht₁).trans hwi
    refine ⟨T,?_,le_rfl,U,⟨fun i => ⟨(hu.1 i).1,(hu.1 i).2.1,hu'.trans (hu.1 i).2.2⟩,hu.2⟩,h⟩
    simpa using Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num : (1/16:ℝ) ≤ 1)
  have hh (i : S) := chunks hw ht₁ (hb.1.1 i.val).2.2 h
  choose C X hx using hh
  let ι : S ↪ Fin T := ⟨Subtype.val,Subtype.val_injective⟩
  have hkit := (Kit.ofComb hg hb).narrow ι (Y ∘ ι) (fun _ => Finset.Subset.refl _)
  obtain ⟨f,hf⟩ := affine (C:=C) (X:=X) hkit (fun i j => ha _ i.property _ j.property)
    (fun i => ⟨(hx i).1,(hx i).2.1,(hx i).2.2.2⟩)
  apply hf.block (by positivity) (by omega)
  · rw [Fintype.card_coe]
    simpa using Finset.card_le_univ S
  · exact Real.one_le_rpow ht₁ (by norm_num)
  · rw [← Real.rpow_mul_natCast hp.le,Fintype.card_coe]
    rw [show (1/16:ℝ) * (↑(4:ℕ):ℝ) = 1/4 by norm_num]
    exact hs
  · exact fun i => hwi.trans (hx i).2.2.1
  intro i j hij
  exact (hb.1.2 (ι.injective.ne hij)).mono ((hx i).1.trans (hx i).2.1) ((hx j).1.trans (hx j).2.1)

end SixVertexEH.FHouse
end
end

-- Source FApply.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse

/-- The statement of the handle selection lemma, to isolate its use. -/
def HandlesStep : Prop :=
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Avoids G graphF → ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    (∃ k : ℕ, (T : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (16 * T))) ∨
    ∃ S : Finset (Fin T), (T : ℝ) ^ ((1 : ℝ) / 4) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, Gᶜ.Adj (e i) (e j) → Anticomplete Gᶜ (B i) (B j)

theorem purity (h : HandlesStep) : ∃ T₀, CombPurity graphF (1 / 16) 4 T₀ := by
  obtain ⟨N,h⟩ := h
  refine ⟨max 4 N,?_⟩
  intro n G hg T ht w hw B e r hb
  have ht' : 4 ≤ T := (le_max_left ..).trans ht
  have h₄ : (4:ℝ) ≤ T := by exact_mod_cast ht'
  have hp : 0 < (T:ℝ) := by linarith
  rw [show (T:ℝ)^(4:ℝ) = (T:ℝ)^4 by norm_num]
  rcases h T ((le_max_right ..).trans ht) n G hg w hw B e r hb with
    ⟨k,hk,hk',U,hu,hp'⟩|⟨S,hs,ha⟩
  · have he : 16*(T:ℝ) ≤ (T:ℝ)^4 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ (by norm_num) h₄ 3]) hp.le
    have hh := div_le_div_of_nonneg_left hw.le (by positivity) he
    refine ⟨k,le_trans ?_ hk,hk',U,
      ⟨fun i => ⟨(hu.1 i).1,(hu.1 i).2.1,hh.trans (hu.1 i).2.2⟩,hu.2⟩,hp'⟩
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact second hg ht' hw hb S hs ha

theorem graphOfPurity (h : ∃ T₀, CombPurity graphF (1 / 16) 4 T₀) : EH graphF := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨F,p,hf,hp,ha⟩ := Rows.deletion (H:=graphF) 4 3 2
    (by unfold graphF;decide +kernel) (by unfold graphF;decide) (by decide)
  exact lem_10_5 F graphF p (1/12) _ (1/16) 4 T
    ⟨hf,hp,ha,Select.graphFIndex_eh,Select.graphF_mix,by norm_num,by norm_num,by norm_num,hT⟩

end SixVertexEH.FHouse
end
end
