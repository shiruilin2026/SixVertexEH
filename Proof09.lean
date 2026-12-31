import Proof08

-- Source PrimeGrow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.GrowPrime
variable {I : Type} {Q : SimpleGraph I} {S W : Finset I} {x y i j : I}

theorem selfTwin (Q : SimpleGraph I) (W : Finset I) (i : I) : Twin Q W i i :=
  fun _ _ _ => Iff.rfl

theorem other (hn : 4 ≤ W.card) (i j : I) : ∃ k ∈ W, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hs : W ⊆ ({i,j} : Finset I) := by
    intro k hk
    by_cases he : k = i
    · simp [he]
    simp [h k hk he]
  have hu := (Finset.card_le_card hs).trans (Finset.card_insert_le ..)
  rw [Finset.card_singleton] at hu
  omega

/-- A proper prime set of size at least four has a prime extension by one or two vertices. -/
theorem nextPrime (hs : PrimeOn Q S) (hw : PrimeOn Q W) (h : W ⊆ S)
    (hn : 4 ≤ W.card) (hne : W ≠ S) :
    ∃ T, W ⊂ T ∧ T ⊆ S ∧ PrimeOn Q T ∧ (T \ W).card ≤ 2 := by
  obtain ⟨z,hz,hz',hf⟩ := notFlat hs h (by omega) hne
  by_cases hu : ∀ i ∈ W, ¬ Twin Q W i z
  · refine ⟨insert z W,Finset.ssubset_insert hz',Finset.insert_subset hz h,single hw hf hu,?_⟩
    have ha : insert z W \ W ⊆ {z} := fun _ hv =>
      Finset.mem_singleton.mpr ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).resolve_right
        (Finset.mem_sdiff.mp hv).2)
    exact (Finset.card_le_card ha).trans (by simp)
  push Not at hu
  obtain ⟨i,hi,ht⟩ := hu
  let M := S.filter (Twin Q W i)
  have mi : i ∈ M := Finset.mem_filter.mpr ⟨h hi,selfTwin Q W i⟩
  have mz : z ∈ M := Finset.mem_filter.mpr ⟨hz,ht⟩
  have mW (v) (hv : v ∈ M) (hv' : v ∈ W) : v = i :=
    unique hw hn hv' hi (selfTwin Q W v) (Finset.mem_filter.mp hv).2
  have hM : M ≠ S := by
    obtain ⟨k,hk,hki,_⟩ := other hn i i
    exact fun hm => hki (mW _ (hm.ge (h hk)) hk)
  obtain ⟨y,hy,hy',hyf⟩ := notFlat hs (show M ⊆ S from Finset.filter_subset ..)
    (Finset.one_lt_card.mpr ⟨z,mz,i,mi,fun he => hz' (he.symm ▸ hi)⟩) hM
  have hu : ¬ Twin Q W i y := fun ht => hy' (Finset.mem_filter.mpr ⟨hy,ht⟩)
  have : ∃ x ∈ M, ¬ (Q.Adj y x ↔ Q.Adj y i) := by
    by_contra! hd
    exact hyf (fun _ ha _ hb => (hd _ ha).trans (hd _ hb).symm)
  obtain ⟨x,hx,hd⟩ := this
  obtain ⟨hx',ht'⟩ := Finset.mem_filter.mp hx
  have hxw : x ∉ W := by
    intro hv
    exact hd (by rw [mW _ hx hv])
  let T := insert x (insert y W)
  have h₁ : W ⊂ T := ⟨fun _ hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv),
    fun hh => hxw (hh (Finset.mem_insert_self ..))⟩
  refine ⟨T,h₁,Finset.insert_subset hx' (Finset.insert_subset hy h),
    double hw hn hi ht' hu hd,?_⟩
  have ha : T \ W ⊆ {x,y} := by
    intro a ha
    simp only [T,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    tauto
  exact (Finset.card_le_card ha).trans ((Finset.card_insert_le ..).trans (by simp))

end SixVertexEH.GrowPrime
end
end

-- Source FourBits.lean
section
open SimpleGraph
namespace SixVertexEH.PetalBits

abbrev Bits := Fin 4 → Bool
abbrev Each (P : Bits → Prop) := ∀ a b c d : Bool, P ![a,b,c,d]
theorem ofEach {P : Bits → Prop} (h : Each P) (p : Bits) : P p := by
  have he : ![p 0,p 1,p 2,p 3] = p := by funext i;fin_cases i <;> rfl
  exact he ▸ h (p 0) (p 1) (p 2) (p 3)

abbrev Thin (p : Bits) (b : Bool) :=
  ∀ i j k : Fin 4, p i = b → p j = b → i ≠ j → p k = b
abbrev Opp (p q : Bits) (i : Fin 4) := p i = true ∧ q i = false
abbrev Edge (i j : Fin 4) := i.val + 1 = j.val ∨ j.val + 1 = i.val
abbrev Half (p q : Bits) :=
  ∀ i j k : Fin 4, Opp p q i → Opp q p j → Opp q p k → (Edge i j ↔ Edge i k)
abbrev Good (p q : Bits) := Half p q ∧ Half q p
abbrev Sep (p : Bits) (i j : Fin 4) := p i = true ∧ p j = false

set_option synthInstance.maxSize 8192
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem testOne : Each (fun p => ¬ Thin p true → ¬ Thin p false →
    ∃ i j, i ≠ j ∧ Each (fun q => Sep q i j → Good p q →
      ∃ k l, k ≠ l ∧ Each (fun r => Sep r k l → Good p r → ¬ Good q r))) := by
  unfold Each Thin Good Half Opp Edge Sep
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem testTwo : Each (fun p => ¬ Thin p true → Thin p false →
    Each (fun q => Thin q true → ¬ Thin q false → Good p q →
      ∃ i j, i ≠ j ∧ Each (fun r => Sep r i j → (Thin r true ∨ Thin r false) →
        Good p r → ¬ Good q r))) := by
  unfold Each Thin Good Half Opp Edge Sep
  decide +kernel

theorem orient {V : Type} (Z : Finset V) (p : V → Bits)
    (h : ∀ x ∈ Z, ∀ y ∈ Z, Good (p x) (p y))
    (hs : ∀ i j : Fin 4, i ≠ j → ∃ x ∈ Z, Sep (p x) i j) :
    (∀ x ∈ Z, Thin (p x) true) ∨ (∀ x ∈ Z, Thin (p x) false) := by
  have step (x) (hx : x ∈ Z) : Thin (p x) true ∨ Thin (p x) false := by
    by_contra! hh
    obtain ⟨i,j,hij,ha⟩ := ofEach testOne (p x) hh.1 hh.2
    obtain ⟨y,hy,hy'⟩ := hs _ _ hij
    obtain ⟨k,l,hkl,hb⟩ := ofEach ha (p y) hy' (h _ hx _ hy)
    obtain ⟨z,hz,hz'⟩ := hs _ _ hkl
    exact ofEach hb (p z) hz' (h _ hx _ hz) (h _ hy _ hz)
  by_contra! hn
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hn
  have ha := ofEach testTwo (p x) hx' ((step _ hx).resolve_left hx')
  obtain ⟨i,j,hij,hb⟩ := ofEach ha (p y) ((step _ hy).resolve_right hy') hy' (h _ hx _ hy)
  obtain ⟨z,hz,hz'⟩ := hs _ _ hij
  exact ofEach hb (p z) hz' (step _ hz) (h _ hx _ hz) (h _ hy _ hz)

end SixVertexEH.PetalBits
end

-- Source PathStart.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {G : SimpleGraph V} {S W : Finset I}

theorem primeIndices [Fintype I] (f : I → V) (hi : Function.Injective f) :
    PrimeOn G (Finset.univ.image f) ↔ PrimeOn (G.comap f) Finset.univ := by
  constructor
  · intro h M hm hn
    have hm' : ModuleOn G (Finset.univ.image f) (M.image f) := by
      refine module_iff.mpr ⟨Finset.image_mono _ hm.1,?_⟩
      intro x hx hx' a ha b hb
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
      exact (module_iff.mp hm).2 _ hi' (fun h => hx' (Finset.mem_image_of_mem _ h)) _ hj _ hk
    exact (Finset.image_injective hi) (h _ hm' (by rwa [Finset.card_image_of_injective _ hi]))
  intro h M hm hn
  let N := Finset.univ.filter fun i => f i ∈ M
  have en : N.image f = M := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hm.1 hx)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hx⟩)
  have hm' : ModuleOn (G.comap f) Finset.univ N := by
    refine module_iff.mpr ⟨Finset.subset_univ _,?_⟩
    intro i hi hi' j hj k hk
    exact (module_iff.mp hm).2 _ (Finset.mem_image_of_mem _ hi)
      (fun h => hi' (Finset.mem_filter.mpr ⟨hi,h⟩))
      _ (Finset.mem_filter.mp hj).2 _ (Finset.mem_filter.mp hk).2
  have hh := h _ hm' (hn.trans (en ▸ Finset.card_image_le))
  rw [← en,hh]

theorem primePath : PrimeOn (pathGraph 4) Finset.univ := by
  unfold PrimeOn ModuleOn Full EmptyTo
  simp only [pathGraph_adj]
  decide +kernel

theorem primeCompl (h : PrimeOn Q S) : PrimeOn Qᶜ S := by
  intro M hm hn
  apply h _ _ hn
  refine module_iff.mpr ⟨hm.1,?_⟩
  intro x hx hx' i hi j hj
  have he := (module_iff.mp hm).2 _ hx hx' _ hi _ hj
  have h₁ : x ≠ i := fun h => hx' (h.symm ▸ hi)
  have h₂ : x ≠ j := fun h => hx' (h.symm ▸ hj)
  rw [compl_adj,compl_adj,and_iff_right h₁,and_iff_right h₂,not_iff_not] at he
  exact he

theorem noCut (h : PrimeOn Q S) (hn : 4 ≤ S.card) : ¬ Cog.Cut Q S := by
  rintro ⟨X,Y,⟨x,hx⟩,⟨y,hy⟩,hd,rfl,ha⟩
  have ht : X.card ≤ 1 := by
    by_contra! hh
    have hm : ModuleOn Q (X ∪ Y) X := by
      refine ⟨Finset.subset_union_left,?_⟩
      intro z hz hz'
      exact .inr (fun _ hi he => ha _ hi _ ((Finset.mem_union.mp hz).resolve_left hz') he.symm)
    exact Finset.disjoint_left.mp hd ((h X hm hh).ge (Finset.mem_union_right _ hy)) hy
  have hu : Y.card ≤ 1 := by
    by_contra! hh
    have hm : ModuleOn Q (X ∪ Y) Y := by
      refine ⟨Finset.subset_union_right,?_⟩
      intro z hz hz'
      exact .inr (ha _ ((Finset.mem_union.mp hz).resolve_right hz'))
    exact Finset.disjoint_left.mp hd hx ((h Y hm hh).ge (Finset.mem_union_left _ hx))
  have := Finset.card_union_le X Y
  omega

theorem start [Fintype I] (h : PrimeOn Q Finset.univ) (hn : 4 ≤ Fintype.card I) :
    Nonempty (pathGraph 4 ↪g Q) := by
  have hn' : 4 ≤ (Finset.univ : Finset I).card := by simpa using hn
  by_contra ha
  exact (Cog.dichotomy Q ha _ (show 2 ≤ (Finset.univ : Finset I).card by omega)).elim
    (noCut h hn') (noCut (primeCompl h) hn')

end SixVertexEH.GrowPrime
end
end

-- Source PetalHead.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}
/-- The rows using a given column. -/
def supportOf [Fintype I] (F : I → Finset V) (x : V) : Finset I :=
  Finset.univ.filter (fun i => x ∈ F i)

/-- Disjoint petals with a common, possibly empty, core. -/
def Petals (F : I → Finset V) (Z : Finset V) : Prop :=
  ∃ (C : Finset V) (E : I → Finset V), C ⊆ Z ∧
    (∀ i, E i ⊆ Z ∧ (E i).Nonempty ∧ Disjoint C (E i) ∧ F i = C ∪ E i) ∧
    Pairwise (fun i j => Disjoint (E i) (E j))


namespace Flower
variable {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V} {W S : Finset I}
  {x y : V} {i j k : I}

def Diff (F : I → Finset V) (i : I) (x y : V) : Prop :=
  x ∈ F i ∧ y ∉ F i

structure Family (Q : SimpleGraph I) (F : I → Finset V) (Z : Finset V) : Prop where
  sub : ∀ i, F i ⊆ Z
  sep : ∀ i j, i ≠ j → ∃ x, x ∈ F i ∧ x ∉ F j
  rule : ∀ {i j k x y}, Diff F i x y → Diff F j y x → Diff F k y x → (Q.Adj i j ↔ Q.Adj i k)

def Simple (F : I → Finset V) (W : Finset I) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ x ∈ F i, x ∈ F j → ∀ k ∈ W, x ∈ F k

theorem Family.reverse (h : Family Q F Z) : Family Q (fun i => Z \ F i) Z := by
  refine ⟨fun _ => Finset.sdiff_subset,?_,?_⟩
  · intro i j hn
    obtain ⟨x,hx,hx'⟩ := h.sep _ _ hn.symm
    exact ⟨x,Finset.mem_sdiff.mpr ⟨h.sub _ hx,hx'⟩,fun h => (Finset.mem_sdiff.mp h).2 hx⟩
  · have flip {i x y} (h' : Diff (fun i => Z \ F i) i x y) (hy : y ∈ Z) : Diff F i y x :=
      ⟨by by_contra hn;exact h'.2 (Finset.mem_sdiff.mpr ⟨hy,hn⟩),(Finset.mem_sdiff.mp h'.1).2⟩
    intro i j k x y ha hb hc
    exact h.rule (flip ha (Finset.mem_sdiff.mp hb.1).1)
      (flip hb (Finset.mem_sdiff.mp ha.1).1) (flip hc (Finset.mem_sdiff.mp ha.1).1)

theorem ofSupport [Fintype I] (hs : ∀ i, F i ⊆ Z) (hp : Pairwise (fun i j => ¬ F i ⊆ F j))
    (h : ∀ x ∈ Z, ∀ y ∈ Z,
      let A := supportOf F x \ supportOf F y
      let B := supportOf F y \ supportOf F x
      CompleteTo Q A B ∨ Anticomplete Q A B) : Family Q F Z := by
  have mem {i x y} (he : Diff F i x y) : i ∈ supportOf F x \ supportOf F y := by
    simp [supportOf,he.1,he.2]
  refine ⟨hs,fun _ _ hn => Finset.not_subset.mp (hp hn),?_⟩
  intro i j k x y ha hb hc
  rcases h _ (hs _ ha.1) _ (hs _ hb.1) with hh|hh
  · exact iff_of_true (hh _ (mem ha) _ (mem hb)) (hh _ (mem ha) _ (mem hc))
  · exact iff_of_false (hh _ (mem ha) _ (mem hb)) (hh _ (mem ha) _ (mem hc))

theorem petals [Fintype I] (h : Family Q F Z) (hn : 4 ≤ Fintype.card I)
    (hs : Simple F Finset.univ) : Petals F Z := by
  let C := Z.filter fun x => ∀ i, x ∈ F i
  have hC (i) : C ⊆ F i := fun _ hx => (Finset.mem_filter.mp hx).2 i
  refine ⟨C,fun i => F i \ C,Finset.filter_subset ..,?_,?_⟩
  · intro i
    obtain ⟨j,_,hj,_⟩ := GrowPrime.other (W:=Finset.univ) (by simpa using hn) i i
    obtain ⟨x,hx,hx'⟩ := h.sep _ _ hj.symm
    refine ⟨Finset.sdiff_subset.trans (h.sub i),⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h => hx' (hC _ h)⟩⟩,
      Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha),?_⟩
    exact (Finset.union_sdiff_of_subset (hC i)).symm
  intro i j hn
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  exact hb (Finset.mem_filter.mpr ⟨h.sub _ ha,fun k =>
    hs i (Finset.mem_univ _) j (Finset.mem_univ _) hn x ha
      (Finset.mem_sdiff.mp hx').1 k (Finset.mem_univ _)⟩)

end Flower
end SixVertexEH
namespace SixVertexEH.Flower
open PetalBits GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V}

theorem init (h : Family Q F Z) (f : pathGraph 4 ↪g Q) :
    Simple F (Finset.univ.image f) ∨ Simple (fun i => Z \ F i) (Finset.univ.image f) := by
  let p (x : V) (i : Fin 4) := decide (x ∈ F (f i))
  have opp {x y i} (ha : Opp (p x) (p y) i) : Diff F (f i) x y := by
    simpa [p,Opp,Diff] using ha
  have half (x y : V) : Half (p x) (p y) := by
    intro i j k hi hj hk
    have ht := h.rule (opp hi) (opp hj) (opp hk)
    rwa [f.map_adj_iff,f.map_adj_iff,pathGraph_adj,pathGraph_adj] at ht
  have sep (i j : Fin 4) (hn : i ≠ j) : ∃ x ∈ Z, PetalBits.Sep (p x) i j := by
    obtain ⟨x,hx,hx'⟩ := h.sep _ _ (f.injective.ne hn)
    exact ⟨x,h.sub _ hx,by simp [PetalBits.Sep,p,hx,hx']⟩
  have lift (T : I → Finset V) (b : Bool) (hs : ∀ i, T i ⊆ Z)
      (he : ∀ x ∈ Z, ∀ i, x ∈ T (f i) ↔ p x i = b)
      (ht : ∀ x ∈ Z, Thin (p x) b) : Simple T (Finset.univ.image f) := by
    intro i hi j hj hn x hx hy k hk
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hk
    have hz := hs _ hx
    exact (he _ hz w).mpr (ht _ hz u v w ((he _ hz _).mp hx)
      ((he _ hz _).mp hy) (fun hh => hn (congrArg f hh)))
  exact (orient Z p (fun x _ y _ => ⟨half x y,half y x⟩) sep).imp
    (lift F true h.sub (by simp [p]))
    (lift _ false h.reverse.sub (by intro x hx i;simp [p,hx]))

theorem seed [Fintype I] (h : Family Q F Z) (hp : PrimeOn Q Finset.univ)
    (hn : 4 ≤ Fintype.card I) :
    ∃ W : Finset I, 4 ≤ W.card ∧ PrimeOn Q W ∧ (Simple F W ∨ Simple (fun i => Z \ F i) W) := by
  obtain ⟨f⟩ := start hp hn
  refine ⟨_,?_,?_,init h f⟩
  · rw [Finset.card_image_of_injective _ f.injective];simp
  · apply (primeIndices f f.injective).mpr
    have he : Q.comap f = pathGraph 4 := by ext i j;exact f.map_adj_iff
    rw [he]
    exact primePath

end SixVertexEH.Flower
end
end

-- Source Contacts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Flower
open GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V} {W S : Finset I}
  {x y : V} {i j k z t : I}

structure Stage (Q : SimpleGraph I) (F : I → Finset V) (Z : Finset V) (W : Finset I) : Prop where
  fam : Family Q F Z
  prime : PrimeOn Q W
  size : 4 ≤ W.card
  sun : Simple F W

def Core (F : I → Finset V) (W : Finset I) (x : V) := ∀ i ∈ W, x ∈ F i
def Own (F : I → Finset V) (W : Finset I) (i : I) (x : V) :=
  x ∈ F i ∧ ∀ j ∈ W, j ≠ i → x ∉ F j
def Meets (F : I → Finset V) (W : Finset I) (z i : I) :=
  ∃ x ∈ F z, Own F W i x
def All (F : I → Finset V) (W : Finset I) (z : I) := ∀ i ∈ W, Meets F W z i
def NoneOf (F : I → Finset V) (W : Finset I) (z : I) := ∀ i ∈ W, ¬ Meets F W z i
def Single (F : I → Finset V) (W : Finset I) (z i : I) :=
  Meets F W z i ∧ ∀ j ∈ W, j ≠ i → ¬ Meets F W z j

namespace Stage
theorem own (h : Stage Q F Z W) (hi : i ∈ W) (hx : x ∈ F i)
    (hn : ¬ Core F W x) : Own F W i x :=
  ⟨hx,fun _ hj he hx' => hn (h.sun _ hi _ hj he.symm _ hx hx')⟩

theorem petal (h : Stage Q F Z W) (hi : i ∈ W) : ∃ x, Own F W i x := by
  obtain ⟨j,hj,hne,_⟩ := other h.size i i
  obtain ⟨x,hx,hx'⟩ := h.fam.sep i j hne.symm
  exact ⟨x,h.own hi hx (fun hh => hx' (hh _ hj))⟩

theorem baseSingle (h : Stage Q F Z W) (hi : i ∈ W) : Single F W i i := by
  obtain ⟨x,hx⟩ := h.petal hi
  exact ⟨⟨x,hx.1,hx⟩,fun _ _ hn ⟨_,hy,hy'⟩ => hy'.2 _ hi hn.symm hy⟩

theorem same (h : Stage Q F Z W) (hi : i ∈ W) (hj : j ∈ W)
    (hm : Meets F W z j) (hn : ¬ Meets F W z i) : Q.Adj i z ↔ Q.Adj i j := by
  obtain ⟨x,hx⟩ := h.petal hi
  obtain ⟨y,hy,hy'⟩ := hm
  have hne : j ≠ i := fun e => hn (e ▸ show Meets F W z j from ⟨y,hy,hy'⟩)
  exact h.fam.rule (x:=x) (y:=y) ⟨hx.1,hy'.2 _ hi hne.symm⟩
    ⟨hy,fun hh => hn ⟨x,hh,hx⟩⟩ ⟨hy'.1,hx.2 _ hj hne⟩

theorem classify (h : Stage Q F Z W) (hi : i ∈ W) (hm : Meets F W z i) :
    All F W z ∨ Single F W z i := by
  let T := W.filter (Meets F W z)
  have ht : ModuleOn Q W T := by
    refine module_iff.mpr ⟨Finset.filter_subset ..,?_⟩
    intro v hv hn j hj k hk
    have hn' : ¬ Meets F W z v := fun hh => hn (Finset.mem_filter.mpr ⟨hv,hh⟩)
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    exact (h.same hv hj hj' hn').symm.trans (h.same hv hk hk' hn')
  by_cases hc : 2 ≤ T.card
  · left
    intro j hj
    exact (Finset.mem_filter.mp ((h.prime _ ht hc).ge hj)).2
  exact .inr ⟨hm,fun j hj hne hh => hc (Finset.one_lt_card.mpr
    ⟨j,Finset.mem_filter.mpr ⟨hj,hh⟩,i,Finset.mem_filter.mpr ⟨hi,hm⟩,hne⟩)⟩

theorem contains (h : Stage Q F Z W) (ha : All F W z) (hi : i ∈ W)
    (hx : Own F W i x) : x ∈ F z := by
  by_contra hn
  have step (j) (hj : j ∈ W.erase i) : Q.Adj i z ↔ Q.Adj i j := by
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨y,hy,hy'⟩ := ha _ hj
    exact h.fam.rule (x:=x) (y:=y) ⟨hx.1,hy'.2 _ hi hne.symm⟩
      ⟨hy,hn⟩ ⟨hy'.1,hx.2 _ hj hne⟩
  exact notSame h.prime h.size hi (fun _ hj _ hk => (step _ hj).symm.trans (step _ hk))

theorem missCore (h : Stage Q F Z W) (ha : All F W z) :
    ∃ x, Core F W x ∧ x ∉ F z := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.size)
  have hne : i ≠ z := by
    intro he;subst z
    obtain ⟨j,hj,hji,_⟩ := other h.size i i
    exact (h.baseSingle hi).2 _ hj hji (ha _ hj)
  obtain ⟨x,hx,hx'⟩ := h.fam.sep _ _ hne
  exact ⟨x,Classical.byContradiction (fun hn => hx' (h.contains ha hi (h.own hi hx hn))),hx'⟩

end Stage
end SixVertexEH.Flower
end
end

-- Source OneSide.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Flower
open GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V} {W S : Finset I}
  {x y : V} {i j k z t : I}

namespace Stage

def Fresh (F : I → Finset V) (W : Finset I) (x : V) := ∀ i ∈ W, x ∉ F i

theorem singleFresh (h : Stage Q F Z W) (hi : i ∈ W) (hs : Single F W z i)
    (hy : y ∈ F z) (hy' : y ∉ F i) : Fresh F W y := by
  intro j hj hh
  have hne : j ≠ i := fun he => hy' (he ▸ hh)
  exact hs.2 _ hj hne ⟨y,hy,h.own hj hh (fun c => hy' (c _ hi))⟩

theorem flat (h : Stage Q F Z W) (hx : Core F W x) (hx' : x ∉ F z)
    (hy : Fresh F W y) (hy' : y ∈ F z) : Flat Q W z :=
  fun _ hi _ hj => h.fam.rule (x:=y) (y:=x) ⟨hy',hx'⟩
    ⟨hx _ hi,hy _ hi⟩ ⟨hx _ hj,hy _ hj⟩

theorem singleCore (h : Stage Q F Z W) (hi : i ∈ W) (hs : Single F W z i)
    (hx : Core F W x) : x ∈ F z := by
  by_cases he : z = i
  · exact he.symm ▸ hx _ hi
  obtain ⟨y,hy,hy'⟩ := h.fam.sep _ _ he
  have ht : Twin Q W i z := fun _ hj hn => h.same hj hi hs.1 (hs.2 _ hj hn)
  by_contra hn
  exact twinMixed h.prime h.size hi ht (h.flat hx hn (h.singleFresh hi hs hy hy') hy)

theorem singlePair (h : Stage Q F Z W) (hi : i ∈ W) (hs : Single F W z i)
    (hu : ¬ Single F W t i) : Q.Adj t z ↔ Q.Adj t i := by
  by_cases ht : Meets F W t i
  · have ha := (h.classify hi ht).resolve_right hu
    obtain ⟨x,hx,hx'⟩ := h.missCore ha
    obtain ⟨j,hj,hji,_⟩ := other h.size i i
    obtain ⟨y,hy,hy'⟩ := ha _ hj
    exact h.fam.rule (x:=y) (y:=x) ⟨hy,hx'⟩
      ⟨h.singleCore hi hs hx,fun h' => hs.2 _ hj hji ⟨y,h',hy'⟩⟩
      ⟨hx _ hi,hy'.2 _ hi hji.symm⟩
  obtain ⟨x,hx,hx'⟩ := hs.1
  have hne : t ≠ z := fun he => hu (he.symm ▸ hs)
  obtain ⟨y,hy,hy'⟩ := h.fam.sep _ _ hne
  have hyn : y ∉ F i := by
    intro hyi
    exact ht ⟨y,hy,h.own hi hyi (fun hh => hy' (h.singleCore hi hs hh))⟩
  exact h.fam.rule (x:=y) (y:=x) ⟨hy,fun h' => ht ⟨x,h',hx'⟩⟩ ⟨hx,hy'⟩ ⟨hx'.1,hyn⟩

/-- All singleton rows at a given old index form one module, regardless
of the number of new rows. -/
theorem noSingle (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hz : z ∈ S) (hz' : z ∉ W) (hi : i ∈ W) : ¬ Single F W z i := by
  intro hs
  let M := S.filter (fun k => Single F W k i)
  have mi : i ∈ M := Finset.mem_filter.mpr ⟨hw hi,h.baseSingle hi⟩
  have mz : z ∈ M := Finset.mem_filter.mpr ⟨hz,hs⟩
  have hm : ModuleOn Q S M := by
    refine module_iff.mpr ⟨Finset.filter_subset ..,?_⟩
    intro v hv hn a ha b hb
    have hv' : ¬ Single F W v i := fun hh => hn (Finset.mem_filter.mpr ⟨hv,hh⟩)
    exact (h.singlePair hi (Finset.mem_filter.mp ha).2 hv').trans
      (h.singlePair hi (Finset.mem_filter.mp hb).2 hv').symm
  have he := hp _ hm (Finset.one_lt_card.mpr ⟨i,mi,z,mz,fun e => hz' (e ▸ hi)⟩)
  obtain ⟨j,hj,hji,_⟩ := other h.size i i
  have hj' := (Finset.mem_filter.mp (show j ∈ M from he.ge (hw hj))).2
  exact hj'.2 _ hj hji (h.baseSingle hj).1

theorem twoCases (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hz : z ∈ S) (hz' : z ∉ W) : All F W z ∨ NoneOf F W z := by
  by_cases ha : All F W z
  · exact .inl ha
  exact .inr fun _ hi hm => h.noSingle hp hw hz hz' hi ((h.classify hi hm).resolve_left ha)

end Stage
end SixVertexEH.Flower
end
end

-- Source TwoNew.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Flower
open GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V} {W S : Finset I}
  {x y : V} {i j k z t : I}

namespace Stage

theorem lastTwo (hc : (S \ W).card ≤ 2) (hz : z ∈ S) (hz' : z ∉ W)
    (ht : t ∈ S) (ht' : t ∉ W) (hne : z ≠ t) (hi : i ∈ S) (hi' : i ≠ z) (hi'' : i ≠ t) :
    i ∈ W := by
  have h₁ : ({z,t} : Finset I) ⊆ S \ W := Finset.insert_subset
    (Finset.mem_sdiff.mpr ⟨hz,hz'⟩) (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨ht,ht'⟩))
  have he := Finset.eq_of_subset_of_card_le h₁ (by simpa [hne] using hc)
  by_contra hn
  have : i ∈ ({z,t} : Finset I) := he.ge (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  simp [hi',hi''] at this

theorem allFlat (h : Stage Q F Z W) (ha : All F W z) : Flat Q W z := by
  obtain ⟨x,hx,hx'⟩ := h.missCore ha
  intro i hi j hj
  obtain ⟨k,hk,hki,hkj⟩ := other h.size i j
  obtain ⟨y,hy,hy'⟩ := ha _ hk
  exact h.fam.rule (x:=y) (y:=x) ⟨hy,hx'⟩
    ⟨hx _ hi,hy'.2 _ hi hki.symm⟩ ⟨hx _ hj,hy'.2 _ hj hkj.symm⟩

theorem fresh (h : Stage Q F Z W) (hz : NoneOf F W z) : ∃ y ∈ F z, Fresh F W y := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.size)
  have hne : z ≠ i := fun e => hz _ hi (e.symm ▸ (h.baseSingle hi).1)
  obtain ⟨y,hy,hy'⟩ := h.fam.sep _ _ hne
  exact ⟨y,hy,fun _ hj hh => hz _ hj ⟨y,hy,h.own hj hh (fun hh => hy' (hh _ hi))⟩⟩

theorem cannotFlat (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hc : (S \ W).card ≤ 2) (hz : z ∈ S) (hz' : z ∉ W) (hf : Flat Q W z)
    (step : ∀ t ∈ S, t ∉ W → NoneOf F W t → (∀ x, Core F W x → x ∈ F t) →
      ∀ i ∈ W, Q.Adj z t ↔ Q.Adj z i) : False := by
  obtain ⟨t,ht,ht',hm⟩ := notFlat hp hw (by have := h.size;omega) (fun e => hz' (e.ge hz))
  have hne : z ≠ t := fun he => hm (he ▸ hf)
  have hn := (h.twoCases hp hw ht ht').resolve_left (fun ha => hm (h.allFlat ha))
  obtain ⟨y,hy,hy'⟩ := h.fresh hn
  have he := step t ht ht' hn (fun x hx => Classical.byContradiction
    (fun hh => hm (h.flat hx hh hy' hy)))
  apply notSame hp (h.size.trans (Finset.card_le_card hw)) hz
  intro i hi j hj
  obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hj',hj⟩ := Finset.mem_erase.mp hj
  by_cases hit : i = t
  · subst i
    by_cases hjt : j = t
    · rw [hjt]
    exact he _ (lastTwo hc hz hz' ht ht' hne hj hj' hjt)
  have hiw := lastTwo hc hz hz' ht ht' hne hi hi' hit
  by_cases hjt : j = t
  · subst j;exact (he _ hiw).symm
  exact hf _ hiw _ (lastTwo hc hz hz' ht ht' hne hj hj' hjt)

theorem onlyNew (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hc : (S \ W).card ≤ 2) (hz : z ∈ S) (hz' : z ∉ W) : NoneOf F W z := by
  apply (h.twoCases hp hw hz hz').resolve_left
  intro ha
  apply h.cannotFlat hp hw hc hz hz' (h.allFlat ha)
  intro t _ _ hn ht i hi
  obtain ⟨x,hx,hx'⟩ := h.missCore ha
  obtain ⟨j,hj,hji,_⟩ := other h.size i i
  obtain ⟨y,hy,hy'⟩ := ha _ hj
  exact h.fam.rule (x:=y) (y:=x) ⟨hy,hx'⟩ ⟨ht _ hx,fun hh => hn _ hj ⟨y,hh,hy'⟩⟩
    ⟨hx _ hi,hy'.2 _ hi hji.symm⟩

theorem noShared (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hc : (S \ W).card ≤ 2) (hz : z ∈ S) (hz' : z ∉ W) (ht : t ∈ S) (ht' : t ∉ W)
    (hne : z ≠ t) (hy : y ∈ F z) (hy' : y ∈ F t) (hf : Fresh F W y) : False := by
  have h₁ := h.onlyNew hp hw hc hz hz'
  have h₂ := h.onlyNew hp hw hc ht ht'
  have hm : ModuleOn Q S {z,t} := by
    refine module_iff.mpr ⟨Finset.insert_subset hz (Finset.singleton_subset_iff.mpr ht),?_⟩
    intro v hv hn a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn ha hb
    have hv' := lastTwo hc hz hz' ht ht' hne hv hn.1 hn.2
    obtain ⟨x,hx⟩ := h.petal hv'
    have he : Q.Adj v z ↔ Q.Adj v t := h.fam.rule (x:=x) (y:=y)
      ⟨hx.1,hf _ hv'⟩ ⟨hy,fun hh => h₁ _ hv' ⟨x,hh,hx⟩⟩ ⟨hy',fun hh => h₂ _ hv' ⟨x,hh,hx⟩⟩
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto
  have h₃ := hp _ hm (by simp [hne])
  have hn := h.size.trans (Finset.card_le_card hw)
  rw [← h₃] at hn
  simp [hne] at hn

end Stage
end SixVertexEH.Flower
end
end

-- Source PetalEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Flower
open GrowPrime
variable {I V : Type} {Q : SimpleGraph I} {Z : Finset V} {F : I → Finset V} {W S : Finset I}
  {x y : V} {i j k z t : I}

theorem Stage.extend (h : Stage Q F Z W) (hp : PrimeOn Q S) (hw : W ⊆ S)
    (hc : (S \ W).card ≤ 2) : Simple F S := by
  have keep (x : V) (hx : Core F W x) (z : I) (hz : z ∈ S) : x ∈ F z := by
    by_cases hz' : z ∈ W
    · exact hx _ hz'
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := h.fresh (h.onlyNew hp hw hc hz hz')
    apply h.cannotFlat hp hw hc hz hz' (h.flat hx hn hy' hy)
    intro t ht ht' _ htC i hi
    have hne : z ≠ t := fun e => hn (e.symm ▸ htC x hx)
    exact h.fam.rule (x:=y) (y:=x) ⟨hy,hn⟩
      ⟨htC _ hx,fun h' => h.noShared hp hw hc hz hz' ht ht' hne hy h' hy'⟩ ⟨hx _ hi,hy' _ hi⟩
  intro i hi j hj hn x hx hx' k hk
  apply keep _ _ _ hk
  by_contra hnot
  have hnw {a b} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (h₁ : x ∈ F a) (h₂ : x ∈ F b) : a ∉ W := by
    intro haw
    have hy := h.own haw h₁ hnot
    by_cases hbw : b ∈ W
    · exact hy.2 _ hbw hab.symm h₂
    exact h.onlyNew hp hw hc hb hbw _ haw ⟨x,h₂,hy⟩
  have hi' := hnw hi hj hn hx hx'
  have hj' := hnw hj hi hn.symm hx' hx
  exact h.noShared hp hw hc hi hi' hj hj' hn hx hx'
    (fun _ hw' he => h.onlyNew hp hw hc hi hi' _ hw' ⟨x,hx,h.own hw' he hnot⟩)

theorem complete [Fintype I] (h : Family Q F Z) (hp : PrimeOn Q Finset.univ)
    (hn : 4 ≤ Fintype.card I) (hw : PrimeOn Q W) (hc : 4 ≤ W.card)
    (hs : Simple F W) : Petals F Z := by
  let B := (Finset.univ : Finset I).powerset.filter fun T =>
    4 ≤ T.card ∧ PrimeOn Q T ∧ Simple F T
  have hb : W ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hc,hw,hs⟩
  obtain ⟨M,hm,hmax⟩ := Finset.exists_max_image B Finset.card ⟨W,hb⟩
  obtain ⟨hm',hm₁,hm₂,hm₃⟩ := Finset.mem_filter.mp hm
  by_cases he : M = Finset.univ
  · exact petals h hn (he ▸ hm₃)
  obtain ⟨T,hs',ht,hp',hc'⟩ := nextPrime hp hm₂ (Finset.mem_powerset.mp hm') hm₁ he
  have hM : Stage Q F Z M := ⟨h,hm₂,hm₁,hm₃⟩
  have hu : T ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,
    hm₁.trans (Finset.card_le_card hs'.1),hp',hM.extend hp' hs'.1 hc'⟩
  exact ((Finset.card_lt_card hs').not_ge (hmax T hu)).elim

end SixVertexEH.Flower
namespace SixVertexEH
open Flower
variable {V I : Type}

/-- Lemma 7.3. Incomparable sets have disjoint petals in one orientation. -/
theorem lem_7_3 [Fintype I] (Q : SimpleGraph I) (Z : Finset V) (F : I → Finset V)
    (hyp : PrimeOn Q Finset.univ ∧
      4 ≤ Fintype.card I ∧
      (∀ i, F i ⊆ Z) ∧
      Pairwise (fun i j => ¬ F i ⊆ F j) ∧
      (∀ x ∈ Z, ∀ y ∈ Z,
      let A := supportOf F x \ supportOf F y
      let B := supportOf F y \ supportOf F x
      CompleteTo Q A B ∨ Anticomplete Q A B)) :
    Petals F Z ∨ Petals (fun i => Z \ F i) Z := by
  obtain ⟨hp,hn,hs,hi,h⟩ := hyp
  have hf := ofSupport hs hi h
  obtain ⟨W,hc,hw,he⟩ := seed hf hp hn
  exact he.imp (complete hf hp hn hw hc) (complete hf.reverse hp hn hw hc)

end SixVertexEH
end
end

-- Source Tier.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Tiers
variable {I V : Type} {f : I → Finset V} {S A : Finset I} {i j : I} {k m : ℕ}

def Chain (f : I → Finset V) (A : Finset I) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (f i ⊂ f j ∨ f j ⊂ f i)

def Below (f : I → Finset V) (i : I) (A : Finset I) : Prop :=
  Chain f A ∧ ∀ j ∈ A, f j ⊂ f i

theorem Below.extend (h : Below f i A) :
    Chain f (insert i A) ∧ (insert i A).card = A.card+1 := by
  have hn : i ∉ A := fun hi => (h.2 _ hi).2 (Finset.Subset.refl _)
  refine ⟨?_,Finset.card_insert_of_notMem hn⟩
  intro u hu v hv hne
  rcases Finset.mem_insert.mp hu with e|hu'
  · subst u
    exact .inr (h.2 _ ((Finset.mem_insert.mp hv).resolve_left hne.symm))
  rcases Finset.mem_insert.mp hv with e|hv'
  · subst v;exact .inl (h.2 _ hu')
  exact h.1 _ hu' _ hv' hne

theorem Below.push (h : Below f i A) (he : f i ⊂ f j) : Below f j (insert i A) := by
  refine ⟨h.extend.1,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact he
  exact ⟨(h.2 _ hv).1.trans he.1,fun h₁ => he.2 (h₁.trans (h.2 _ hv).1)⟩

theorem product (f : I → Finset V) (S : Finset I) (hi : Set.InjOn f (S:Set I))
    (hc : ∀ A ⊆ S, Chain f A → A.card ≤ k)
    (ha : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ f i ⊆ f j) → A.card ≤ m) :
    S.card ≤ k*m := by
  have ex (i : I) : ∃ A ⊆ S, Below f i A ∧ ∀ B ⊆ S, Below f i B → B.card ≤ A.card := by
    let T := S.powerset.filter (Below f i)
    have h₀ : ∅ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp [Below,Chain]⟩
    obtain ⟨A,hA,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,h₀⟩
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hA
    exact ⟨A,Finset.mem_powerset.mp hs,hb,fun B ht he =>
      hm B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,he⟩)⟩
  choose C hC hB hM using ex
  have level (i) (hi : i ∈ S) : (C i).card < k := by
    have h := hc _ (Finset.insert_subset hi (hC i)) (hB i).extend.1
    rwa [(hB i).extend.2] at h
  apply Rows.classes (T:=Finset.range k) S (fun i => (C i).card)
    (fun i hi => Finset.mem_range.mpr (level i hi)) (by simp)
  intro A hs he
  apply ha _ hs
  intro i h₁ j h₂ hn hsub
  have ht : f i ⊂ f j := ⟨hsub,fun hh => hn (hi (hs h₁) (hs h₂) (Finset.Subset.antisymm hsub hh))⟩
  have h := hM j _ (Finset.insert_subset (hs h₁) (hC i)) ((hB i).push ht)
  rw [(hB i).extend.2,he _ h₁ _ h₂] at h
  omega

end Tiers
end SixVertexEH
end
end

-- Source OnePin.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoRows
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r : V}
  {S A : Finset I} {a b : I → V} {η : ℝ} {m k : ℕ}

abbrev C := cycleGraph 5

theorem order (i : Fin 5) : ∃ j k l m,
    C.Adj i j ∧ ¬ C.Adj i k ∧ ¬ C.Adj i l ∧ C.Adj i m ∧ C.Adj j k ∧ ¬ C.Adj j l ∧
    ¬ C.Adj j m ∧ C.Adj k l ∧ ¬ C.Adj k m ∧ C.Adj l m ∧ j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ m ≠ i := by
  revert i
  simp only [C,cycleGraph_adj]
  decide +kernel

theorem noOne (h : Avoids G pentagonLeaf) {f : Fin 5 → V}
    (hf : ∀ i j, G.Adj (f i) (f j) ↔ C.Adj i j)
    (x : V) (i : Fin 5) (hx : G.Adj x (f i)) (hn : ∀ j, j ≠ i → ¬ G.Adj x (f j)) : False := by
  obtain ⟨j,k,l,m,ha,hb,hc,hd,he,hg,hh,hu,hv,hw,hj,hk,hl,hm⟩ := order i
  exact h (Copy.toPentagonLeaf ((hf _ _).mpr ha) (mt (hf _ _).mp hb) (mt (hf _ _).mp hc)
    ((hf _ _).mpr hd) hx.symm ((hf _ _).mpr he) (mt (hf _ _).mp hg) (mt (hf _ _).mp hh)
    (fun h => hn _ hj h.symm) ((hf _ _).mpr hu) (mt (hf _ _).mp hv) (fun h => hn _ hk h.symm)
    ((hf _ _).mpr hw) (fun h => hn _ hl h.symm) (fun h => hn _ hm h.symm))

def q (G : SimpleGraph V) (R : Finset V) (η : ℝ) := ⌊(homOn G R:ℝ)^(1/η)⌋₊

theorem qpos (h : 1 ≤ homOn G R) (hw : Works C η) : 1 ≤ q G R η := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  have hη := hw.1
  exact Real.one_le_rpow (by exact_mod_cast h) (by positivity)

theorem indexBound (h : Avoids G pentagonLeaf) (hw : Works C η) (hi : Set.InjOn a (S:Set I))
    (hr : ∀ i ∈ S, a i ∈ R) (hp : ∀ i ∈ S, ∃ x, G.Adj x (a i) ∧
      ∀ j ∈ S, j ≠ i → ¬ G.Adj x (a j)) : S.card ≤ q G R η := by
  rw [← Finset.card_image_of_injOn hi]
  apply worksBound hw
  · intro v hv;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv;exact hr _ hi
  intro f hf
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (hf 0)
  obtain ⟨x,hx,hn⟩ := hp i hi
  rw [he] at hx
  apply noOne h (f:=f) (fun _ _ => f.map_adj_iff) x 0 hx
  intro j hj
  obtain ⟨k,hk,he'⟩ := Finset.mem_image.mp (hf j)
  rw [← he']
  exact hn k hk (fun h' => hj (f.injective (he'.symm.trans ((congrArg a h').trans he))))

end SixVertexEH.TwoRows
end
end

-- Source Profiles.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoRows
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r : V}
  {S A : Finset I} {a b : I → V} {η : ℝ} {m k : ℕ}

def prof (G : SimpleGraph V) (a : I → V) (Y : Finset V) (i : I) := trace G (a i) Y

theorem chainBound (h : Avoids G pentagonLeaf) (hw : Works C η)
    (hi : Set.InjOn a (S:Set I)) (hr : ∀ i ∈ S, a i ∈ R)
    (hc : Tiers.Chain (prof G a Y) S) : S.card ≤ q G R η := by
  rw [← Finset.card_image_of_injOn hi]
  apply worksBound hw
  · intro v hv;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv;exact hr _ hi
  intro f hf
  choose g hg he using fun i => Finset.mem_image.mp (hf i)
  let T (i : Fin 5) := prof G a Y (g i)
  have sub (A : Finset (Fin 5)) (i) (hi : i ∈ A)
      (hm : ∀ j ∈ A, (T j).card ≤ (T i).card) (j) (hj : j ∈ A) (hne : j ≠ i) :
      T j ⊂ T i := by
    have hn : g j ≠ g i := fun h => hne (f.injective ((he j).symm.trans ((congrArg a h).trans (he i))))
    rcases hc _ (hg j) _ (hg i) hn with h|h
    · exact h
    exact ((Finset.card_lt_card h).not_ge (hm j hj)).elim
  obtain ⟨i,hi',hm⟩ := Finset.exists_max_image Finset.univ (fun j => (T j).card)
    (Finset.univ_nonempty (α:=Fin 5))
  let A := Finset.univ.erase i
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image A (fun j => (T j).card)
    ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (sub _ _ hi' hm _ (Finset.mem_univ j)
    (Finset.mem_erase.mp hj).1).2
  have heq (k) : T k = trace G (f k) Y := by unfold T prof;rw [he]
  have hxy := Count.traceSub G (f i) Y ((heq i) ▸ hx)
  apply noOne h (f:=f) (fun _ _ => f.map_adj_iff) x i
  · rw [← traceMember G hxy,← heq];exact hx
  intro k hk had
  have hxk : x ∈ T k := by rw [heq];exact (traceMember G hxy _).mpr had
  by_cases hne : k = j
  · exact hx' (hne ▸ hxk)
  exact hx' ((sub _ _ hj hj' k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩) hne).1 hxk)

structure Lists (G : SimpleGraph V) (R P Y : Finset V) (a b : I → V) : Prop where
  inj : Function.Injective a
  pins : Function.Injective (fun i => trace G (a i) P)
  left : ∀ i, a i ∈ R
  right : ∀ i, b i ∈ Y
  sub : Y ⊆ R
  first : ∃ p ∈ P, (∀ i, G.Adj p (a i)) ∧ EmptyTo G p Y
  second : ∃ p ∈ P, (∀ i, ¬ G.Adj p (a i)) ∧ Full G p Y
  diag : ∀ i j, G.Adj (a i) (b i) ↔ G.Adj (a j) (b j)

def Regular (G : SimpleGraph V) (a b : I → V) (S : Finset I) : Prop :=
  ∃ d : Prop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (G.Adj (a i) (b j) ↔ d)

theorem matchBit (h : Split.NoEnds G R P) {x y z t p : V} (hp : p ∈ P)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (ht : t ∈ R)
    (ha : G.Adj p x) (hb : G.Adj p y) (hc : ¬ G.Adj p z) (hd : ¬ G.Adj p t)
    (h₁ : G.Adj x z) (h₂ : ¬ G.Adj x t) (h₃ : ¬ G.Adj y z) (h₄ : G.Adj y t)
    (he : G.Adj z t) : G.Adj x y := by
  by_contra hn
  exact h _ hp _ hx _ hz _ ht _ hy ha hc hd hb h₁ he h₄.symm h₂ hn (fun h => h₃ h.symm)

theorem Lists.matched (l : Lists G R P Y a b) (h : Split.NoEnds G R P)
    {i j : I} {x y : V} (hx : x ∈ Y) (hy : y ∈ Y)
    (hx' : Flower.Diff (prof G a Y) i x y) (hy' : Flower.Diff (prof G a Y) j y x) :
    G.Adj (a i) (a j) ↔ G.Adj x y := by
  obtain ⟨p,hp,ha,hb⟩ := l.first
  obtain ⟨t,ht,hc,hd⟩ := l.second
  have h₁ := (traceMember G hx (a i)).mp hx'.1
  have h₂ := mt (traceMember G hy (a i)).mpr hx'.2
  have h₃ := mt (traceMember G hx (a j)).mpr hy'.2
  have h₄ := (traceMember G hy (a j)).mp hy'.1
  exact ⟨matchBit h ht (l.sub hx) (l.sub hy) (l.left _) (l.left _) (hd _ hx) (hd _ hy)
    (hc i) (hc j) h₁ h₃ h₂ h₄,
    matchBit h hp (l.left _) (l.left _) (l.sub hx) (l.sub hy) (ha i) (ha j)
      (hb _ hx) (hb _ hy) h₁.symm (fun h => h₂ h.symm) (fun h => h₃ h.symm) h₄.symm⟩

end SixVertexEH.TwoRows
end
end

-- Source Caps.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoRows
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r : V}
  {S A : Finset I} {a b : I → V} {η : ℝ} {m k : ℕ}

def Cap (G : SimpleGraph V) (a b : I → V) (S : Finset I) (k : ℕ) : Prop :=
  ∀ A ⊆ S, Regular G a b A → A.card ≤ k

theorem Cap.sub (h : Cap G a b S k) (hs : A ⊆ S) : Cap G a b A k :=
  fun _ ha => h _ (ha.trans hs)

theorem Cap.limit (h : Cap G a b S k) (hs : S.Nonempty) : 1 ≤ k := by
  obtain ⟨i,hi⟩ := hs
  have := h {i} (Finset.singleton_subset_iff.mpr hi) ⟨True,by simp⟩
  simpa using this

theorem Cap.lift (h : Cap G a b S k) :
    Cap G (fun i : S => a i.val) (fun i : S => b i.val) Finset.univ k := by
  intro A _ ha
  obtain ⟨d,hd⟩ := ha
  rw [← Finset.card_image_of_injective _ (Subtype.val_injective (p:=fun i => i ∈ S))]
  refine h _ ?_ ⟨d,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  intro i hi j hj hn
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  exact hd u hu v hv (fun he => hn (congrArg Subtype.val he))

theorem Lists.restrict (l : Lists G R P Y a b) (S : Finset I) :
    Lists G R P Y (fun i : S => a i.val) (fun i : S => b i.val) := by
  obtain ⟨p,hp,he,hn⟩ := l.first
  obtain ⟨p',hp',he',hn'⟩ := l.second
  exact ⟨fun _ _ hh => Subtype.ext (l.inj hh),fun _ _ hh => Subtype.ext (l.pins hh),
    fun _ => l.left _,fun _ => l.right _,l.sub,
    ⟨p,hp,fun _ => he _,hn⟩,⟨p',hp',fun _ => he' _,hn'⟩,fun _ _ => l.diag _ _⟩

theorem Lists.sameProfile (l : Lists G R P Y a b)
    (he : ∀ i ∈ S, ∀ j ∈ S, prof G a Y i = prof G a Y j) : Regular G a b S := by
  rcases S.eq_empty_or_nonempty with h|hs
  · exact ⟨True,by simp [h]⟩
  obtain ⟨u,_⟩ := hs
  refine ⟨G.Adj (a u) (b u),?_⟩
  intro i hi j hj _
  have ha := agree (l.right j) (G:=G) (a:=a i) (b:=a j) (he _ hi _ hj)
  rw [G.adj_comm (a i),ha,G.adj_comm (b j)]
  exact l.diag j u

def zeroAt (G : SimpleGraph V) (a b : I → V) (i j : I) : Prop := ¬ G.Adj (a j) (b i)

/-- The case of a sunflower in the complement. Each column is either
zero everywhere or has at most one zero. -/
theorem oneZero [Fintype I] (l : Lists G R P Y a b) (hk : Cap G a b Finset.univ k)
    (hs : Petals (fun i => Y \ prof G a Y i) Y) : Fintype.card I ≤ 3*k := by
  obtain ⟨D,E,_,he,hd⟩ := hs
  have heq (i j : I) : zeroAt G a b i j ↔ b i ∈ D ∪ E j := by
    rw [← (he j).2.2.2]
    simp only [zeroAt,prof,Finset.mem_sdiff,l.right,true_and,traceMember G (l.right i),G.adj_comm (b i)]
  have he' (i j : I) (hn : b i ∉ D) (hz : zeroAt G a b i j) : b i ∈ E j :=
    (Finset.mem_union.mp ((heq _ _).mp hz)).resolve_left hn
  by_cases ha : ∀ i, G.Adj (a i) (b i)
  · have hp (i) (_ : i ∈ (Finset.univ : Finset I)) :
        (Finset.univ.filter (zeroAt G a b i)).card ≤ 1 := by
      have hn : b i ∉ D := fun h => (heq i i).mpr (Finset.mem_union_left _ h) (ha i)
      refine Finset.card_le_one.mpr ?_
      intro j hj r hr
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne)
        (he' _ _ hn (Finset.mem_filter.mp hj).2) (he' _ _ hn (Finset.mem_filter.mp hr).2)
    obtain ⟨A,hs,hc,ht⟩ := thinRelation (zeroAt G a b) Finset.univ hp
    have hh := hk _ hs ⟨True,fun i hi j hj hn =>
      iff_true_intro (Classical.byContradiction (ht _ hj _ hi hn.symm))⟩
    rw [Finset.card_univ] at hc
    exact hc.trans (Nat.mul_le_mul_left _ hh)
  push Not at ha
  obtain ⟨u,hu⟩ := ha
  have hz (i j) (hne : i ≠ j) : G.Adj (a i) (b j) ↔ b j ∉ D := by
    constructor
    · exact fun h h' => (heq j i).mpr (Finset.mem_union_left _ h') h
    intro hn
    by_contra h
    exact Finset.disjoint_left.mp (hd hne) (he' _ _ hn h)
      (he' _ _ hn (mt (l.diag j u).mp hu))
  rw [← Finset.card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_right k (show 2 ≤ 3 by decide))
  apply classes (T:=Finset.univ) _ (fun i => decide (b i ∈ D)) (fun _ _ => Finset.mem_univ _) (by simp)
  intro A hs he
  rcases A.eq_empty_or_nonempty with h|hh
  · simp [h]
  obtain ⟨v,hv⟩ := hh
  refine hk _ hs ⟨b v ∉ D,?_⟩
  intro i _ j hj hn
  have he' : b j ∈ D ↔ b v ∈ D := by simpa using he j hj v hv
  exact (hz i j hn).trans (not_congr he')

end SixVertexEH.TwoRows
end
end

-- Source PrimeIndices.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoRows
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r : V}
  {S A : Finset I} {a b : I → V} {η : ℝ} {m k : ℕ}

theorem pick (h : TraceSetting G pentagonLeaf R P e r) (a : I → V) (S : Finset I)
    (hi : Set.InjOn a (S:Set I)) (hr : ∀ i ∈ S, a i ∈ R)
    (ht : Set.InjOn (fun i => trace G (a i) P) (S:Set I)) (hn : S.Nonempty) :
    ∃ A ⊆ S, S.card ≤ A.card*primeLoss G R P ∧ PrimeOn (G.comap (fun i : A => a i.val)) Finset.univ := by
  have hx : S.image a ⊆ R := by
    intro v hv;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv;exact hr i hi
  have hx' : Set.InjOn (fun u => trace G u P) (S.image a:Set V) := by
    intro u hu v hv he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact congrArg a (ht hi hj he)
  obtain ⟨X,hX,hc,hp⟩ := Split.select (Split.noEndsPent h.free h.marker) h.pins h.rows
    hx (Finset.card_pos.mpr (hn.image a)) hx'
  let A := S.filter fun i => a i ∈ X
  have hs : A ⊆ S := Finset.filter_subset ..
  have he : A.image a = X := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hX hv)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hv⟩)
  have ha : Set.InjOn a (A:Set I) := fun _ hu _ hv => hi (hs hu) (hs hv)
  rw [Finset.card_image_of_injOn hi,← he,Finset.card_image_of_injOn ha] at hc
  refine ⟨A,hs,hc,(GrowPrime.primeIndices _ (fun i j hh =>
    Subtype.ext (ha i.property j.property hh))).mp ?_⟩
  have he' : Finset.univ.image (fun i : A => a i.val) = X := by
    rw [← he]
    ext v
    simp
  rw [← he'] at hp
  exact hp

theorem Lists.petals [Fintype I] (l : Lists G R P Y a b) (h : Split.NoEnds G R P)
    (hp : PrimeOn (G.comap a) Finset.univ) (hn : 4 ≤ Fintype.card I)
    (ht : Pairwise (fun i j => ¬ prof G a Y i ⊆ prof G a Y j)) :
    Petals (prof G a Y) Y ∨ Petals (fun i => Y \ prof G a Y i) Y := by
  refine lem_7_3 _ Y _ ⟨hp,hn,fun _ => Count.traceSub ..,ht,?_⟩
  intro x hx y hy
  have hv {i x y} (hi : i ∈ supportOf (prof G a Y) x \ supportOf (prof G a Y) y) :
      Flower.Diff (prof G a Y) i x y := by
    simpa [supportOf,Flower.Diff] using hi
  by_cases he : G.Adj x y
  · exact .inl (fun _ hi _ hj => (l.matched h hx hy (hv hi) (hv hj)).mpr he)
  exact .inr (fun _ hi _ hj => mt (l.matched h hx hy (hv hi) (hv hj)).mp he)

theorem Lists.primeBound [Fintype I] (l : Lists G R P Y a b)
    (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (hk : Cap G a b Finset.univ k) (hp : PrimeOn (G.comap a) Finset.univ)
    (ht : Pairwise (fun i j => ¬ prof G a Y i ⊆ prof G a Y j)) :
    Fintype.card I ≤ 3*k*q G R η := by
  have hq := qpos h.rows hw
  by_cases hn : 4 ≤ Fintype.card I
  swap
  · by_cases hu : Nonempty I
    · have hk' := hk.limit Finset.univ_nonempty
      exact le_trans (by omega : Fintype.card I ≤ 3*k) (Nat.le_mul_of_pos_right _ hq)
    have hfalse : IsEmpty I := ⟨fun i => hu ⟨i⟩⟩
    simp
  rcases l.petals (Split.noEndsPent h.free h.marker) hp hn ht with hs|hs
  swap
  · exact (oneZero l hk hs).trans (Nat.le_mul_of_pos_right _ hq)
  have hn' : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hk' := hk.limit Finset.univ_nonempty
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < 3*k))
  rw [← Finset.card_univ]
  apply indexBound h.free hw l.inj.injOn (fun i _ => l.left i)
  obtain ⟨D,E,_,he,hd⟩ := hs
  intro i _
  obtain ⟨x,hx⟩ := (he i).2.1
  have hx' : x ∈ Y := (he i).1 hx
  refine ⟨x,(traceMember G hx' _).mp ?_,?_⟩
  · change x ∈ prof G a Y i
    rw [(he i).2.2.2]
    exact Finset.mem_union_right _ hx
  intro j _ hn ha
  have hv : x ∈ prof G a Y j := (traceMember G hx' _).mpr ha
  rw [(he j).2.2.2] at hv
  rcases Finset.mem_union.mp hv with hv|hv
  · exact Finset.disjoint_left.mp (he i).2.2.1 hv hx
  exact Finset.disjoint_left.mp (hd hn) hv hx

end SixVertexEH.TwoRows
end
end

-- Source PairSize.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoRows
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y : Finset V} {e r : V}
  {S A : Finset I} {a b : I → V} {η : ℝ} {m k : ℕ}

theorem Lists.count (l : Lists G R P Y a b) (h : TraceSetting G pentagonLeaf R P e r)
    (hw : Works C η) (hk : Cap G a b S k) :
    S.card ≤ q G R η * (3*k*q G R η * primeLoss G R P) * k := by
  apply groups S (prof G a Y)
  swap
  · intro A ha he
    exact hk _ ha (l.sameProfile he)
  apply repBound
  intro T ht hinj
  apply Tiers.product _ _ hinj
  · intro B _ hb
    exact chainBound h.free hw l.inj.injOn (fun _ _ => l.left _) hb
  intro B hb hB
  rcases B.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨A,ha,hc,hp⟩ := pick h a B l.inj.injOn (fun _ _ => l.left _) l.pins.injOn hne
  apply hc.trans
  apply Nat.mul_le_mul_right
  rw [← Fintype.card_coe]
  apply (l.restrict A).primeBound h hw (hk.sub ((ha.trans hb).trans ht)).lift hp
  exact fun i j hij => hB _ (ha i.property) _ (ha j.property) (fun he => hij (Subtype.ext he))

theorem Lists.best (l : Lists G R P Y a b) (h : TraceSetting G pentagonLeaf R P e r)
    (hw : Works C η) (S : Finset I) : ∃ T ⊆ S, Regular G a b T ∧
    S.card ≤ q G R η * (3*T.card*q G R η * primeLoss G R P) * T.card := by
  let B := S.powerset.filter (Regular G a b)
  have hb : ∅ ∈ B := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),True,by simp⟩
  obtain ⟨T,ht,hm⟩ := Finset.exists_max_image B Finset.card ⟨_,hb⟩
  obtain ⟨hs,hr⟩ := Finset.mem_filter.mp ht
  exact ⟨T,Finset.mem_powerset.mp hs,hr,l.count h hw (fun A ha he =>
    hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,he⟩))⟩

theorem make [Fintype I] (hi : Function.Injective a)
    (ht : Function.Injective (fun i => trace G (a i) P)) (hr : ∀ i, a i ∈ R)
    (hr' : ∀ i, b i ∈ R) (hp : ∃ p ∈ P, ∀ i, G.Adj p (a i) ∧ ¬ G.Adj p (b i))
    (hp' : ∃ p ∈ P, ∀ i, ¬ G.Adj p (a i) ∧ G.Adj p (b i))
    (hd : ∀ i j, G.Adj (a i) (b i) ↔ G.Adj (a j) (b j)) :
    Lists G R P (Finset.univ.image b) a b := by
  obtain ⟨p,hp,h₁⟩ := hp
  obtain ⟨t,ht',h₂⟩ := hp'
  refine ⟨hi,ht,hr,fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _),?_,
    ⟨p,hp,fun i => (h₁ i).1,?_⟩,⟨t,ht',fun i => (h₂ i).1,?_⟩,hd⟩
  · intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx;exact hr' _
  · intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx;exact (h₁ i).2
  · intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx;exact (h₂ i).2

theorem cost (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (hc : m ≤ q G R η * (3*k*q G R η * primeLoss G R P) * k) :
    Real.sqrt m / (3 * primeLoss G R P * (homOn G R : ℝ) ^ (2 * (1 / η))) ≤ k := by
  have hp := Split.lossPos h.pins h.rows
  have hh : 0 < homOn G R := h.rows
  have hq : 0 < q G R η := qpos h.rows hw
  let D := 3*primeLoss G R P * q G R η^2
  have hd : 1 ≤ D := by unfold D;exact Nat.succ_le_of_lt (by positivity)
  have H : m ≤ (k*D)^2 := by
    refine hc.trans ?_
    calc
      _ = k^2*D := by unfold D;ring
      _ ≤ k^2*D^2 := Nat.mul_le_mul_left _ (by rw [sq];exact Nat.le_mul_of_pos_right _ hd)
      _ = _ := (mul_pow ..).symm
  have he : (homOn G R : ℝ) ^ (2 * (1 / η)) = ((homOn G R : ℝ) ^ (1 / η))^2 := by
    rw [mul_comm,Real.rpow_mul (by positivity),Real.rpow_two]
  rw [div_le_iff₀ (by positivity),he]
  have hb : Real.sqrt m ≤ (↑(k*D):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast H⟩
  refine hb.trans ?_
  unfold D
  push_cast
  gcongr
  exact Nat.floor_le (by positivity)

end SixVertexEH.TwoRows
namespace SixVertexEH
open TwoRows
variable {V : Type}
/-- Lemma 7.4. Two oppositely separated row lists admit many indices with a
common off-diagonal adjacency bit. -/
theorem lem_7_4 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (η : ℝ) (m : ℕ)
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
      ∃ d : Prop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (G.Adj (a i) (b j) ↔ d) := by
  obtain ⟨h,hw,_,_,ha,hb,_,hp,hp',hi,hd⟩ := hyp
  have l := make (a:=a) (b:=b) a.injective hi ha hb hp hp' hd
  obtain ⟨T,_,hr,hc⟩ := l.best h hw Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact ⟨T,cost h hw hc,hr⟩

end SixVertexEH
end
end

-- Source CollectCycles.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}

def hasCopy (G : SimpleGraph V) (X P K : Finset V) : Prop :=
  ∃ f : C ↪g G, ∀ i, f i ∈ X ∧ trace G (f i) P ⊆ K

def RowLabel (G : SimpleGraph V) (v : V) (P K : Finset V) (o : Option V) : Prop :=
  (o = none ∧ trace G v P = K) ∨ ∃ x ∈ K, o = some x ∧ x ∉ trace G v P

theorem label (G : SimpleGraph V) (P K : Finset V) (h : K ⊆ P) (v : V) :
    ∃ o ∈ insert none (P.image some), trace G v P ⊆ K → RowLabel G v P K o := by
  by_cases he : K ⊆ trace G v P
  · exact ⟨none,Finset.mem_insert_self ..,fun hh =>
      .inl ⟨rfl,Finset.Subset.antisymm hh he⟩⟩
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp he
  exact ⟨some x,Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (h hx)),
    fun _ => .inr ⟨_,hx,rfl,hx'⟩⟩

theorem discard (hw : Works C η)
    (hx : X ⊆ R) (hi : Set.InjOn (fun x => trace G x P) (X:Set V)) (hk : K ⊆ P)
    (hm : ∀ L ⊆ P, hasCopy G X P L → K.card ≤ L.card) :
    (X.filter (fun x => trace G x P ⊆ K)).card ≤ (P.card+1)*q G R η := by
  choose o ho hl using label G P K hk
  refine classes _ o (fun v _ => ho v) ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le _)) ?_
  intro A ha he
  have hs : A ⊆ X := ha.trans (Finset.filter_subset _ _)
  have ht (v) (hv : v ∈ A) := (Finset.mem_filter.mp (ha hv)).2
  apply worksBound hw (hs.trans hx)
  intro f hf
  rcases hl _ (ht _ (hf 0)) with hh|⟨p,hp,h₀,_⟩
  · have h₁ : trace G (f 1) P = K := by
      rcases hl _ (ht _ (hf 1)) with h₁|⟨x,_,hx,_⟩
      · exact h₁.2
      rw [he _ (hf 1) _ (hf 0),hh.1] at hx
      contradiction
    exact (show (1:Fin 5) ≠ 0 by decide) (f.injective (hi (hs (hf 1)) (hs (hf 0))
      (h₁.trans hh.2.symm)))
  · apply (Finset.card_erase_lt_of_mem hp).not_ge
    apply hm _ ((Finset.erase_subset _ _).trans hk)
    refine ⟨f,fun i => ⟨hs (hf i),?_⟩⟩
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,ht _ (hf i) hx⟩
    rintro rfl
    have he' := hl _ (ht _ (hf i))
    rw [he _ (hf i) _ (hf 0),h₀] at he'
    rcases he' with ⟨hh,_⟩|⟨y,_,hh,hy⟩
    · contradiction
    exact hy (Option.some.inj hh ▸ hx)

end SixVertexEH.Records
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}

abbrev Entry (G : SimpleGraph V) := C ↪g G
def Witness (P : Finset V) (f g : Entry G) : Prop :=
  ∀ i, ∃ p ∈ P, G.Adj p (f i) ∧ ∀ u, ¬ G.Adj p (g u)

structure Archive (G : SimpleGraph V) (X P : Finset V) (T : Finset (Entry G)) : Prop where
  mem : ∀ f ∈ T, ∀ i, f i ∈ X
  inj : ∀ i, Set.InjOn (fun f => f i) (T:Set (Entry G))
  sep : ∀ f ∈ T, ∀ g ∈ T, f ≠ g → Witness P f g ∨ Witness P g f

theorem pack (hw : Works C η)
    (hx : X ⊆ R) (hi : Set.InjOn (fun x => trace G x P) (X:Set V)) :
    ∃ T, Archive G X P T ∧ X.card ≤ T.card * ((P.card+1)*q G R η) + q G R η := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h₀ : hasCopy G X P P
    swap
    · refine ⟨∅,⟨by simp,by simp,by simp⟩,?_⟩
      rw [Finset.card_empty,zero_mul,zero_add]
      exact worksBound hw hx fun f hf => h₀ ⟨f,fun i => ⟨hf i,Count.traceSub ..⟩⟩
    let B := P.powerset.filter (hasCopy G X P)
    have hp : P ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,h₀⟩
    obtain ⟨K,hk,hm⟩ := Finset.exists_min_image B Finset.card ⟨_,hp⟩
    obtain ⟨hk',f,hf⟩ := Finset.mem_filter.mp hk
    have hK := Finset.mem_powerset.mp hk'
    let D := X.filter (fun x => trace G x P ⊆ K)
    have hd := discard hw hx hi hK (fun L hl hh =>
      hm L (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hl,hh⟩))
    have hD : D ⊆ X := Finset.filter_subset ..
    have hfd (i) : f i ∈ D := Finset.mem_filter.mpr (hf i)
    have hxs : X \ D ⊂ X := ⟨Finset.sdiff_subset,fun he =>
      (Finset.mem_sdiff.mp (he (hf 0).1)).2 (hfd _)⟩
    obtain ⟨T,hT,hc⟩ := ih _ hxs (hxs.1.trans hx)
      (fun _ hu _ hv => hi (hxs.1 hu) (hxs.1 hv))
    have dis {g} (hg : g ∈ T) (i) : f i ≠ g i :=
      fun he => (Finset.mem_sdiff.mp (hT.mem _ hg i)).2 (he ▸ hfd i)
    have wit {g} (hg : g ∈ T) : Witness P g f := by
      intro v
      obtain ⟨hg',hn⟩ := Finset.mem_sdiff.mp (hT.mem _ hg v)
      obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp (fun hh => hn (Finset.mem_filter.mpr ⟨hg',hh⟩))
      have hP := Count.traceSub G _ _ hp
      exact ⟨p,hP,(traceMember G hP _).mp hp,fun i he =>
        hp' ((hf i).2 ((traceMember G hP _).mpr he))⟩

    refine ⟨insert f T,⟨?_,?_,?_⟩,?_⟩
    · intro g hg i
      rcases Finset.mem_insert.mp hg with he|hg
      · exact he.symm ▸ (hf i).1
      exact hxs.1 (hT.mem g hg i)
    · intro i g hg u hu he
      rcases Finset.mem_insert.mp hg with hg|hg <;> rcases Finset.mem_insert.mp hu with hu|hu
      · exact hg.trans hu.symm
      · subst g;exact (dis hu i he).elim
      · subst u;exact (dis hg i he.symm).elim
      · exact hT.inj i hg hu he
    · intro g hg u hu hn
      rcases Finset.mem_insert.mp hg with hg|hg <;> rcases Finset.mem_insert.mp hu with hu|hu
      · exact (hn (hg.trans hu.symm)).elim
      · subst g;exact .inr (wit hu)
      · subst u;exact .inl (wit hg)
      · exact hT.sep _ hg _ hu hn
    · rw [Finset.card_insert_of_notMem (fun hh => dis hh 0 rfl),Nat.succ_mul]
      have ha := Finset.card_sdiff_add_card_eq_card hD
      change D.card ≤ _ at hd
      omega

end SixVertexEH.Records
end
end
