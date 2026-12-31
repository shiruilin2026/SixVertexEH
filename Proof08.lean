import Proof07
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Source Codebook.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type} {G : SimpleGraph V} {R P D Y : Finset V} {F : Finset (Finset V)}
  {e r : V} {m : Finset I → V}

namespace FreePins

def slice (G : SimpleGraph V) (R D S : Finset V) :=
  R.filter (fun v => trace G v D = S)

theorem slices (h : FreePins G R Y D F) {S : Finset V} (hs : S ⊆ D) :
    F ⊆ traces G (slice G R D S) Y := by
  intro t ht
  obtain ⟨v,hv,he,hv'⟩ := h t ht _ hs
  exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hv'⟩,he⟩

theorem sliceBit {v p : V} {S : Finset V} (hv : v ∈ slice G R D S) (hp : p ∈ D) :
    G.Adj p v ↔ p ∈ S := by
  rw [← Rows.traceMember G hp,(Finset.mem_filter.mp hv).2]

def code (D : Finset V) (m : Finset I → V) (i : I) :=
  D.filter (fun p => ∃ t, m t = p ∧ i ∈ t)

def part (G : SimpleGraph V) (R D : Finset V) (m : Finset I → V) (i : I) :=
  slice G R D (code D m i)

theorem bit (hi : Function.Injective m) (hd : ∀ t, m t ∈ D) {i : I} {a : V}
    (ha : a ∈ part G R D m i) (t : Finset I) : G.Adj (m t) a ↔ i ∈ t := by
  rw [sliceBit ha (hd t)]
  exact ⟨fun h => by
    obtain ⟨u,hu,h⟩ := (Finset.mem_filter.mp h).2
    rwa [← hi hu],fun h => Finset.mem_filter.mpr ⟨hd _,t,rfl,h⟩⟩

theorem partSub (G : SimpleGraph V) (R D : Finset V) (m : Finset I → V) (i : I) :
    part G R D m i ⊆ R := Finset.filter_subset _ _

theorem separate (hi : Function.Injective m) (hd : ∀ t, m t ∈ D) {i j : I} (hne : i ≠ j) :
    Disjoint (part G R D m i) (part G R D m j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have h := (bit hi hd hw {i}).mp ((bit hi hd hv {i}).mpr (Finset.mem_singleton_self _))
  exact hne (Finset.mem_singleton.mp h).symm

theorem book [Fintype I] (hc : D.card = 2^Fintype.card I) :
    ∃ m : Finset I → V, Function.Injective m ∧ ∀ t, m t ∈ D := by
  let i : Finset I ≃ D := Fintype.equivOfCardEq (by simp [hc])
  exact ⟨fun t => (i t).val,fun u v he => i.injective (Subtype.ext he),fun t => (i t).property⟩

end FreePins

namespace Roof
open FreePins

theorem forceThird (h : TraceSetting G houseLeaf R P e r) (hd : D ⊆ P)
    (hs : G.IsIndepSet D) (hi : Function.Injective m) (hm : ∀ t, m t ∈ D)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : V} (ha : a ∈ part G R D m i) (hb : b ∈ part G R D m j) (hc : c ∈ part G R D m k)
    (hab : G.Adj a b) : G.Adj a c := by
  by_contra hac
  have h₁ := bit hi hm ha
  have h₂ := bit hi hm hb
  have h₃ := bit hi hm hc
  have hp (t) := hd (hm t)
  have hn (t u) : ¬ G.Adj (m t) (m u) := fun he => hs (hm t) (hm u) he.ne he
  have ha' := partSub _ _ _ _ _ ha
  have hb' := partSub _ _ _ _ _ hb
  have hc' := partSub _ _ _ _ _ hc
  by_cases hbc : G.Adj b c
  · exact path h ha' hb' hc' (hp {i,j}) (hp {i}) hab hac hbc (hn _ _)
      ((h₁ _).mpr (by simp)) ((h₂ _).mpr (by simp)) (mt (h₃ _).mp (by simp [hik.symm,hjk.symm]))
      ((h₁ _).mpr (by simp)) (mt (h₂ _).mp (by simp [hij.symm])) (mt (h₃ _).mp (by simp [hik.symm]))
  · exact triple h ha' hb' hc' (hp {i,j,k}) (hp {i,k}) (hp {j}) hab hac hbc
      (hn _ _) (hn _ _) (hn _ _)
      ((h₁ _).mpr (by simp)) ((h₂ _).mpr (by simp)) ((h₃ _).mpr (by simp))
      ((h₁ _).mpr (by simp)) (mt (h₂ _).mp (by simp [hij.symm,hjk])) ((h₃ _).mpr (by simp))
      (mt (h₁ _).mp (by simp [hij])) ((h₂ _).mpr (by simp)) (mt (h₃ _).mp (by simp [hjk.symm]))

end Roof
end SixVertexEH
end
end

-- Source Choices.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Roof
open FreePins
variable {V I : Type} {G : SimpleGraph V} {R P D Y : Finset V} {F : Finset (Finset V)}
  {e r : V} {m : Finset I → V}

theorem uniform (h : TraceSetting G houseLeaf R P e r) (hd : D ⊆ P)
    (hs : G.IsIndepSet D) (hi : Function.Injective m) (hm : ∀ t, m t ∈ D)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : (part G R D m k).Nonempty) :
    CompleteTo G (part G R D m i) (part G R D m j) ∨
    Anticomplete G (part G R D m i) (part G R D m j) := by
  by_cases hn : Anticomplete G (part G R D m i) (part G R D m j)
  · exact .inr hn
  unfold Anticomplete EmptyTo at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  obtain ⟨c,hc⟩ := hc
  have h₁ := forceThird h hd hs hi hm hij hik hjk ha hb hc hab
  left
  intro x hx y hy
  have h₂ := forceThird h hd hs hi hm hik hij hjk.symm ha hc hy h₁
  have h₃ := forceThird h hd hs hi hm hij.symm hjk hik hy ha hc h₂.symm
  exact (forceThird h hd hs hi hm hjk hij.symm hik.symm hy hc hx h₃).symm

theorem codeSubset (D : Finset V) (m : Finset I → V) (i : I) : code D m i ⊆ D :=
  Finset.filter_subset _ _

theorem splitCopies (h : TraceSetting G houseLeaf R P e r) (hd : D ⊆ P)
    (hc : D.card = 8) (hf : FreePins G R Y D F) (hn : F.Nonempty) :
    ∃ A ⊆ R, ∃ B ⊆ R, Disjoint A B ∧ F ⊆ traces G A Y ∧ F ⊆ traces G B Y ∧
      (CompleteTo G A B ∨ Anticomplete G A B) := by
  by_cases hs : G.IsIndepSet D
  · obtain ⟨m,hi,hm⟩ := book (I:=Fin 3) (D:=D) (by simpa using hc)
    have h₁ (i : Fin 3) : F ⊆ traces G (part G R D m i) Y :=
      hf.slices (codeSubset D m i)
    obtain ⟨w,hw⟩ := hn
    obtain ⟨v,hv,_⟩ := Finset.mem_image.mp (h₁ 2 hw)
    exact ⟨_,partSub _ _ _ m 0,_,partSub _ _ _ m 1,separate hi hm (by decide),
      h₁ _,h₁ _,uniform h hd hs hi hm (k:=2) (by decide) (by decide) (by decide) ⟨v,hv⟩⟩
  · have he : ∃ x ∈ D, ∃ y ∈ D, G.Adj x y := by
      by_contra! h'
      exact hs fun _ hx _ hy _ => h' _ hx _ hy
    obtain ⟨x,hx,y,hy,hxy⟩ := he
    let A := slice G R D {x}
    let B := slice G R D {y}
    have ha : A ⊆ R := Finset.filter_subset _ _
    have hb : B ⊆ R := Finset.filter_subset _ _
    have hxa (a) (hu : a ∈ A) := (sliceBit hu hx).mpr (Finset.mem_singleton_self _)
    have hxb (b) (hv : b ∈ B) : ¬ G.Adj x b :=
      mt (sliceBit hv hx).mp (by simp [hxy.ne])
    refine ⟨A,ha,B,hb,Finset.disjoint_left.mpr (fun _ hu hv => hxb _ hv (hxa _ hu)),
      hf.slices (Finset.singleton_subset_iff.mpr hx),hf.slices (Finset.singleton_subset_iff.mpr hy),
      .inr ?_⟩
    intro a hu b hv hab
    have hya : ¬ G.Adj y a := mt (sliceBit hu hy).mp (by simp [hxy.ne.symm])
    have hyb := (sliceBit hv hy).mpr (Finset.mem_singleton_self _)
    exact opposite h (ha hu) (hb hv) (hd hx) (hd hy) hab (hxa a hu) (hxb b hv) hya hyb hxy

end SixVertexEH.Roof
end
end

-- Source HouseEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Roof
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R P : Finset V} {e r : V} {η : ℝ} {t : ℕ}

theorem bound (h : TraceSetting G houseLeaf R P e r) (hw : Works house η)
    (ht : 10 + 1/η ≤ (t:ℝ)) : FreePins.Bound G R P 8 (Rows.base G R P ^ t) := by
  intro Y D hy hd _ hc F hf
  rcases F.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨A,ha,B,hb,hs,h₁,h₂,he⟩ := splitCopies h hd hc hf hn
  have hu : 1 ≤ Rows.base G R P := le_trans (by decide) (Rows.small h).1
  have hη := hw.1
  rcases he with he|he
  · have hh := lem_8_3 G R P e r A B Y F ⟨h,ha,hb,hy,hs,he,h₁,h₂⟩
    have ht' : 2 ≤ t := by
      exact_mod_cast (show (2:ℝ) ≤ t by linarith [show 0 < 1/η by positivity])
    exact hh.trans ((Nat.pow_le_pow_left (Rows.small h).2.2 2).trans (Nat.pow_le_pow_right hu ht'))
  · have hh := lem_8_2 G R P e r η A B Y F ⟨h,hw,ha,hb,hy,hs,he,h₁,h₂⟩
    have hu' : (1:ℝ) ≤ Rows.base G R P := by exact_mod_cast hu
    have heq : sz P + homOn G R + 2 = (Rows.base G R P:ℝ) := by
      unfold sz Rows.base;push_cast;ring
    rw [heq] at hh
    have hh' := hh.trans (Real.rpow_le_rpow_of_exponent_le hu' ht)
    rw [Real.rpow_natCast,sz] at hh'
    exact_mod_cast hh'

omit [Fintype V] in
theorem repLower {X : Finset V} (hx : X ⊆ R)
    (hi : Set.InjOn (fun a => trace G a P) (X:Set V)) : X.card ≤ (traces G R P).card := by
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_le_card (Finset.image_mono _ hx)

theorem tracesBound : ∃ D : ℝ, TraceCondition houseLeaf D := by
  obtain ⟨η,hw⟩ := thm_2_3 house (by simp)
  let t := ⌈10 + 1/η⌉₊
  refine ⟨↑(8+t),Rows.ofBound (by omega) ?_⟩
  intro n G R P e r h X hx _ hi
  have hu := bound h hw (show 10 + 1/η ≤ (t:ℝ) from Nat.le_ceil _)
  have h₁ : 1 ≤ Rows.base G R P := by unfold Rows.base;omega
  have h₂ : P.card+1 ≤ Rows.base G R P := by unfold Rows.base;omega
  have he := repLower hx hi
  rw [pow_add]
  exact he.trans ((FreePins.remove hu (one_le_pow₀ h₁)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)))

end Roof

/-- Theorem 8.1. A private leaf at the roof of the house. -/
theorem thm_8_1 : EH houseLeaf := by
  apply Rows.applyLeaf 5 0 1 _ _ (by decide) Roof.tracesBound
    Select.houseLeafIndex_eh Select.houseLeaf_mix <;> unfold houseLeaf <;> decide +kernel

end SixVertexEH
end
end

-- Source Layers.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- Five independent layers of size s, with all edges between cyclic neighbors. -/
def pentagonLayers (s : ℕ) : SimpleGraph (Fin 5 × Fin s) :=
  (cycleGraph 5).comap Prod.fst

/-- A partition of the crossing edges into nonempty Cartesian products. -/
def RectanglePartition (G : SimpleGraph V) (A B : Finset V) (l : ℕ) : Prop :=
  ∃ X Y : Fin l → Finset V,
    (∀ i, X i ⊆ A ∧ Y i ⊆ B ∧ (X i).Nonempty ∧ (Y i).Nonempty ∧ CompleteTo G (X i) (Y i)) ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃! i, a ∈ X i ∧ b ∈ Y i


namespace Square

/-- Duplicating a vertex as a nonadjacent twin preserves EH. -/
theorem blowUp (K : SimpleGraph V) (hK : EH K) :
    ∀ {W : Type} [Fintype W], (p : W → V) → EH (K.comap p) := by
  suffices hh : ∀ n : ℕ, ∀ {W : Type} [Fintype W], Fintype.card W = n →
      ∀ p : W → V, EH (K.comap p) from fun _ _ p => hh _ rfl p
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hn p
    by_cases h : Function.Injective p
    · exact Reduction.ehPull (Embedding.comap ⟨p,h⟩ K) hK
    unfold Function.Injective at h
    push Not at h
    obtain ⟨a,b,he,hab⟩ := h
    let Q := {w : W // w ≠ b}
    let q : Q → V := fun u => p u.val
    let v : Q := ⟨a,hab⟩
    have hq : Fintype.card Q < n := by
      unfold Q
      rw [Fintype.card_subtype_compl (fun w => w = b),Fintype.card_subtype_eq,hn]
      have : 0 < n := by rw [← hn];exact Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    let f : (K.comap q).induce {u | u ≠ v} ↪g K.comap p :=
      ⟨⟨fun x => x.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩,by intro i j;rfl⟩
    let g : Fin 2 → W := ![a,b]
    have gp (i : Fin 2) : p (g i) = p a := by fin_cases i <;> simp [g,he]
    let e : (⊥ : SimpleGraph (Fin 2)) ↪g K.comap p :=
      ⟨⟨g,by intro i j;fin_cases i <;> fin_cases j <;> simp [g,hab,hab.symm]⟩,by
        intro i j
        change K.Adj (p (g i)) (p (g j)) ↔ False
        rw [gp,gp];simp⟩
    refine thm_2_1 _ _ v _ ⟨ih _ hq rfl q,Reduction.twoVertices _,f,e,?_,?_,?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x,rfl⟩ ⟨i,h⟩
      change g i = x.val.val at h
      fin_cases i
      · exact x.property (Subtype.ext h.symm)
      · exact x.val.property h.symm
    · intro w
      by_cases ha : w = a
      · exact .inr ⟨0,ha.symm⟩
      by_cases hb : w = b
      · exact .inr ⟨1,hb.symm⟩
      exact .inl ⟨⟨⟨w,hb⟩,fun h => ha (congrArg Subtype.val h)⟩,rfl⟩
    · intro x y
      change K.Adj (p x.val.val) (p (g y)) ↔ K.Adj (p x.val.val) (p a)
      rw [gp]

theorem layersEH (s : ℕ) : EH (pentagonLayers s) := blowUp _ pentagon_eh Prod.fst

end Square
end SixVertexEH
end
end

-- Source TwinTrap.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Square
abbrev D := Fin 5 × Fin 2
abbrev C := cycleGraph 5
variable {V : Type} {G : SimpleGraph V} {b : D → V} {x y : V} {d f g j : Fin 5}

theorem neighbors (d : Fin 5) : ∃ f g, C.Adj d f ∧ C.Adj d g ∧ f ≠ g := by
  revert d
  simp only [C,cycleGraph_adj]
  decide +kernel

theorem extend (h : C.Adj d f) (h' : C.Adj d g) (hne : f ≠ g) :
    ¬ C.Adj f g ∧ ∃ j, C.Adj f j ∧ ¬ C.Adj d j ∧ ¬ C.Adj g j ∧ d ≠ j := by
  revert d f g
  simp only [C,cycleGraph_adj]
  decide +kernel

theorem alternate (t : Fin 2) : ∃ u, u ≠ t := exists_ne _

/-- A square built from three consecutive layers, with the last leaf
taken from the next layer. -/
theorem trap (h : Avoids G squareLeaves)
    (hb : ∀ i k : D, G.Adj (b i) (b k) ↔ C.Adj i.1 k.1)
    (hdf : C.Adj d f) (hdg : C.Adj d g) (hne : f ≠ g) (u v w : Fin 2)
    (hxy : G.Adj x y)
    (hxf : G.Adj x (b (f,v))) (hxg : G.Adj x (b (g,w))) (hxd : ¬ G.Adj x (b (d,u)))
    (hyf : ¬ G.Adj y (b (f,v))) (hyg : ¬ G.Adj y (b (g,w))) (hyd : ¬ G.Adj y (b (d,u)))
    (hj : ∀ j, d ≠ j → ¬ C.Adj d j → ¬ G.Adj x (b (j,0)) ∧ ¬ G.Adj y (b (j,0))) : False := by
  obtain ⟨hfg,j,hfj,hdj,hgj,hn⟩ := extend hdf hdg hne
  obtain ⟨hxj,hyj⟩ := hj _ hn hdj
  exact h (Copy.toSquareLeaves hxf hxd hxg hxy hxj
    ((hb _ (d,u)).mpr hdf.symm) (mt (hb _ (g,w)).mp hfg) (fun h => hyf h.symm)
    ((hb _ (j,0)).mpr hfj) ((hb _ _).mpr hdg)
    (fun h => hyd h.symm) (mt (hb _ _).mp hdj) (fun h => hyg h.symm) (mt (hb _ _).mp hgj) hyj)

theorem oneSided (h : Avoids G squareLeaves)
    (hb : ∀ i k : D, G.Adj (b i) (b k) ↔ C.Adj i.1 k.1)
    (hdf : C.Adj d f) (hdg : C.Adj d g) (hne : f ≠ g)
    (t : Fin 2) (hx : G.Adj x (b (d,t)))
    (hfar : ∀ i : D, i ≠ (d,t) → ¬ C.Adj d i.1 → ¬ G.Adj x (b i))
    (v w : Fin 2) (hf : ¬ G.Adj x (b (f,v))) (hg : ¬ G.Adj x (b (g,w))) : False := by
  obtain ⟨u,hu⟩ := alternate t
  exact trap h hb hdf hdg hne u v w hx.symm ((hb _ _).mpr hdf) ((hb _ _).mpr hdg)
    (mt (hb _ _).mp (C.loopless.irrefl _)) hf hg (hfar _ (by simp [hu]) (C.loopless.irrefl _))
    (fun j hj hn => ⟨mt (hb _ _).mp hn,hfar _ (by simp [hj.symm]) hn⟩)

end Square
open Square
variable {V : Type}

/-- Lemma 6.2. No outside vertex has just one neighbor in an induced D₂. -/
theorem lem_6_2 [Fintype V] (G : SimpleGraph V) (f : pentagonLayers 2 ↪g G) (x : V)
    (hyp : Avoids G squareLeaves ∧
      x ∉ Set.range f) :
    ¬ ∃! i, G.Adj x (f i) := by
  obtain ⟨h,_⟩ := hyp
  rintro ⟨⟨d,t⟩,hx,hu⟩
  obtain ⟨a,b,ha,hb,hn⟩ := neighbors d
  exact oneSided h (b:=f) (fun _ _ => f.map_adj_iff) ha hb hn t hx
    (fun i hi _ he => hi (hu i he)) 0 0
    (fun he => ha.ne (congrArg Prod.fst (hu (a,0) he)).symm)
    (fun he => hb.ne (congrArg Prod.fst (hu (b,0) he)).symm)

end SixVertexEH
end
end

-- Source Arrows.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V : Type} {G : SimpleGraph V} {a b : D → V} {p : V} {d f g : Fin 5}

structure Paired (G : SimpleGraph V) (a b : D → V) (p : V) : Prop where
  free : Avoids G squareLeaves
  edges : ∀ i k, G.Adj (b i) (b k) ↔ C.Adj i.1 k.1
  diag : ∀ i, G.Adj (a i) (b i)
  pin : ∀ i, G.Adj p (a i)
  miss : ∀ i, ¬ G.Adj p (b i)
  cross : ∀ i j, i ≠ j → G.Adj (a i) (b j) → G.Adj (a i) (a j) ∧ G.Adj (b i) (b j)

namespace Paired

theorem far (h : Paired G a b p) (i k : D) (hne : k ≠ i) (hn : ¬ C.Adj i.1 k.1) :
    ¬ G.Adj (a i) (b k) := fun he => hn ((h.edges _ _).mp (h.cross _ _ hne.symm he).2)

theorem unique (h : Paired G a b p) (hdf : C.Adj d f) (hdg : C.Adj d g) (hne : f ≠ g)
    (v w : Fin 2) (hf : G.Adj (a (d,0)) (b (f,v))) (hg : G.Adj (a (d,0)) (b (g,w))) :
    False :=
  trap h.free h.edges hdf hdg hne 1 v w (h.pin (d,0)).symm hf hg
    (h.far _ _ (by simp) (C.loopless.irrefl _)) (h.miss _) (h.miss _) (h.miss _)
    (fun j hj hn => ⟨h.far _ _ (by simp [hj.symm]) hn,h.miss _⟩)

/-- If one neighboring layer has a missed vertex, the entire other layer
is seen. The pin prohibits any edge into both layers. -/
theorem arrow (h : Paired G a b p) (d : Fin 5) :
    ∃ f, C.Adj d f ∧ ∀ j t, (j,t) ≠ (d,(0:Fin 2)) → (G.Adj (a (d,0)) (b (j,t)) ↔ j = f) := by
  obtain ⟨u,v,hu,hv,hn⟩ := neighbors d
  have hex : ∃ f, C.Adj d f ∧ ∀ t, G.Adj (a (d,0)) (b (f,t)) := by
    by_cases ht : ∀ t, G.Adj (a (d,0)) (b (v,t))
    · exact ⟨v,hv,ht⟩
    push Not at ht
    obtain ⟨t,ht⟩ := ht
    refine ⟨u,hu,?_⟩
    intro s
    by_contra hs
    exact oneSided h.free h.edges hu hv hn 0 (h.diag _) (h.far _) s t hs ht
  obtain ⟨f,hf,ha⟩ := hex
  refine ⟨f,hf,?_⟩
  intro j t hj
  constructor
  · intro he
    by_contra hne
    have he' := (h.edges _ _).mp (h.cross _ _ hj.symm he).2
    exact h.unique hf he' (Ne.symm hne) 0 t (ha 0) he
  · rintro rfl;exact ha t

theorem route (h : C.Adj f g) : ∃ i j,
    C.Adj i f ∧ C.Adj g j ∧ ¬ C.Adj i g ∧ ¬ C.Adj f j ∧ ¬ C.Adj i j ∧ i ≠ g ∧ j ≠ f := by
  revert f g
  simp only [C,cycleGraph_adj]
  decide +kernel

/-- Consecutive arrows and a transversal in the unused twin positions
give a forbidden square with private leaves. -/
theorem impossible (h : Paired G a b p) : False := by
  obtain ⟨f,hf,h₁⟩ := h.arrow 0
  obtain ⟨g,hg,h₂⟩ := h.arrow f
  obtain ⟨i,j,hif,hgj,hig,hfj,hij,hig',hjf⟩ := route hg
  have ha := (h.cross (0,0) (f,0) (by simp [hf.ne])
    ((h₁ f 0 (by simp [hf.ne.symm])).mpr rfl)).1
  have h₃ (k) := h₁ k 1 (by simp)
  have h₄ (k) := h₂ k 1 (by simp)
  exact h.free (Copy.toSquareLeaves
    ((h.edges (f,1) (g,1)).mpr hg) (fun he => hg.ne ((h₄ f).mp he.symm))
    ((h₃ f).mpr rfl).symm ((h.edges (f,1) (i,1)).mpr hif.symm)
    (mt (h.edges (f,1) (j,1)).mp hfj)
    ((h₄ g).mpr rfl).symm (fun he => hg.ne.symm ((h₃ g).mp he.symm))
    (fun he => hig ((h.edges (i,1) (g,1)).mp he.symm)) ((h.edges (g,1) (j,1)).mpr hgj)
    ha.symm (mt (h₄ i).mp hig') (mt (h₄ j).mp hgj.ne.symm)
    (mt (h₃ i).mp hif.ne) (mt (h₃ j).mp hjf) (mt (h.edges _ _).mp hij))

end Paired
end SixVertexEH.Square
end
end

-- Source Walks.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V : Type} {G : SimpleGraph V} {A B R P : Finset V} {a b c d e r p : V}

def Rule (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B, ¬ G.Adj a c → ¬ G.Adj b d →
    G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d

theorem Rule.swap (h : Rule G A B) : Rule G B A :=
  fun _ ha _ hc _ hb _ hd hn hn' he he' he'' =>
    (h _ hb _ hd _ ha _ hc hn' hn he.symm he''.symm he'.symm).symm

theorem rule (h : TraceSetting G squareLeaves R P e r) (hp : p ∈ P)
    (ha : A ⊆ R) (hb : B ⊆ R) (hf : Full G p A) (hn : EmptyTo G p B) : Rule G A B := by
  intro a h₁ c h₂ b h₃ d h₄ hac hbd hab hcb had
  by_contra hcd
  obtain ⟨_,_,_,_,_,_,he,hu,_⟩ := h.marker
  exact h.free (Copy.toSquareLeaves (hf _ h₁) (hn _ h₃) (hf _ h₂) (he _ hp).symm
    (hn _ h₄) hab hac (fun h => hu _ (ha h₁) h.symm) had hcb.symm
    (fun h => hu _ (hb h₃) h.symm) hbd (fun h => hu _ (ha h₂) h.symm)
    hcd (hu _ (hb h₄)))

/-- Reachability by nonedges among the neighbors of b in A. -/
inductive Along (G : SimpleGraph V) (A : Finset V) (b : V) : V → V → Prop
  | start (a : V) (ha : a ∈ A) (he : G.Adj a b) : Along G A b a a
  | step {a u v} (h : Along G A b a u) (hv : v ∈ A) (he : G.Adj v b)
      (hn : ¬ G.Adj u v) : Along G A b a v

namespace Along

theorem last (h : Along G A b a c) : c ∈ A ∧ G.Adj c b := by
  cases h with
  | start ha he => exact ⟨ha,he⟩
  | step _ hv he _ => exact ⟨hv,he⟩

theorem first (h : Along G A b a c) : a ∈ A ∧ G.Adj a b := by
  induction h with
  | start ha he => exact ⟨ha,he⟩
  | step _ _ _ _ ih => exact ih

theorem trans (h : Along G A b a c) (h' : Along G A b c d) : Along G A b a d := by
  induction h' with
  | start => exact h
  | step _ hv he hn ih => exact ih.step hv he hn

theorem symm (h : Along G A b a c) : Along G A b c a := by
  induction h with
  | start ha he => exact .start _ ha he
  | step h hv he hn ih =>
    exact (Along.step (.start _ hv he) h.last.1 h.last.2 (fun e => hn e.symm)).trans ih

theorem shift (h : Along G A b a c) (ht : Rule G A B) (hb : b ∈ B) (hd : d ∈ B)
    (hn : ¬ G.Adj b d) (he : G.Adj a d) : Along G A d a c := by
  induction h with
  | start ha _ => exact .start _ ha he
  | step h hv he' hu ih =>
    exact ih.step hv (ht _ h.last.1 _ hv _ hb _ hd hu hn h.last.2 he' ih.last.2) hu

end Along

def side (G : SimpleGraph V) (A : Finset V) (b a : V) :=
  A.filter (fun c => Along G A b a c)

theorem memSide : c ∈ side G A b a ↔ Along G A b a c :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨h.last.1,h⟩⟩

theorem sameSide (h : Along G A b a c) : side G A b a = side G A b c := by
  ext v
  rw [memSide,memSide]
  exact ⟨h.symm.trans,h.trans⟩

theorem sameAcross (h : Along G B a b d) (ht : Rule G A B) :
    side G A b a = side G A d a := by
  induction h with
  | start => rfl
  | step h hv he hn ih =>
    refine ih.trans ?_
    ext x
    rw [memSide,memSide]
    exact ⟨fun u => u.shift ht h.last.1 hv hn he.symm,
      fun u => u.shift ht hv h.last.1 (fun e => hn e.symm) h.last.2.symm⟩

end SixVertexEH.Square
end
end

-- Source Tile.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V : Type} {G : SimpleGraph V} {A B R P : Finset V} {a b c d e r p : V}

def box (G : SimpleGraph V) (A B : Finset V) (t : V × V) :=
  (side G A t.2 t.1,side G B t.1 t.2)

def rects (G : SimpleGraph V) (A B : Finset V) :=
  ((A ×ˢ B).filter (fun t => G.Adj t.1 t.2)).image (box G A B)

theorem boxEq (h : Rule G A B) (hc : c ∈ side G A b a) (hd : d ∈ side G B a b) :
    G.Adj c d ∧ box G A B (a,b) = box G A B (c,d) := by
  have hv := memSide.mp hc
  have hw := memSide.mp hd
  have hcd : Along G A d a c := memSide.mp ((sameAcross hw h).le hc)
  exact ⟨hcd.last.2,Prod.ext ((sameAcross hw h).trans (sameSide hcd))
    ((sameSide hw).trans (sameAcross hcd h.swap))⟩

theorem tiles {t : Finset V × Finset V} (h : Rule G A B) (ht : t ∈ rects G A B) :
    t.1 ⊆ A ∧ t.2 ⊆ B ∧ t.1.Nonempty ∧ t.2.Nonempty ∧ CompleteTo G t.1 t.2 ∧
    ∀ c ∈ t.1, ∀ d ∈ t.2, t = box G A B (c,d) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hab,he⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,
    ⟨a,memSide.mpr (.start _ ha he)⟩,⟨b,memSide.mpr (.start _ hb he.symm)⟩,
    fun c hc d hd => (boxEq h hc hd).1,fun c hc d hd => (boxEq h hc hd).2⟩

theorem partition (h : Rule G A B) :
    RectanglePartition G A B (rects G A B).card := by
  let Q := rects G A B
  let f := Q.equivFin.symm
  refine ⟨fun i => (f i).val.1,fun i => (f i).val.2,?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := tiles h (f i).property
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · intro a ha b hb he
    have ht : box G A B (a,b) ∈ Q := Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩
    let t : Q := ⟨_,ht⟩
    refine ⟨f.symm t,?_,?_⟩
    · dsimp only
      rw [f.apply_symm_apply]
      exact ⟨memSide.mpr (.start _ ha he),memSide.mpr (.start _ hb he.symm)⟩
    · intro j hj
      apply f.injective
      rw [f.apply_symm_apply]
      exact Subtype.ext ((tiles h (f j).property).2.2.2.2.2 _ hj.1 _ hj.2)

theorem shareLeft (h : Rule G A B) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ B)
    (he : G.Adj a b) (he' : G.Adj a d) (hn : ¬ G.Adj b d) :
    box G A B (a,b) = box G A B (a,d) := by
  have hh : Along G B a b d := (Along.start b hb he.symm).step hd he'.symm hn
  exact (boxEq h (memSide.mpr (.start _ ha he)) (memSide.mpr hh)).2

theorem shareRight (h : Rule G A B) (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B)
    (he : G.Adj a b) (he' : G.Adj c b) (hn : ¬ G.Adj a c) :
    box G A B (a,b) = box G A B (c,b) := by
  have hh : Along G A b a c := (Along.start a ha he).step hc he' hn
  exact (boxEq h (memSide.mpr hh) (memSide.mpr (.start _ hb he.symm))).2

end SixVertexEH.Square
end
end

-- Source Independent.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type} {G : SimpleGraph V} {R : Finset V} {S : Finset I} {k : ℕ}

theorem fewIncoming (P : I → I → Prop) (hs : S.Nonempty)
    (h : ∀ i ∈ S, (S.filter (P i)).card ≤ k) :
    ∃ i ∈ S, (S.filter (fun j => P j i)).card ≤ k := by
  have he : ∑ i ∈ S, (S.filter (fun j => P j i)).card = ∑ i ∈ S, (S.filter (P i)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty hs hn
  rw [he] at hlt
  exact hlt.not_ge (Finset.sum_le_sum h)

/-- Greedy independent selection for an asymmetric conflict relation. -/
theorem thinRelation (P : I → I → Prop) (S : Finset I)
    (h : ∀ i ∈ S, (S.filter (P i)).card ≤ k) :
    ∃ T ⊆ S, S.card ≤ (2*k+1)*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ P i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · exact ⟨∅,Finset.empty_subset _,by simp [he],by simp⟩
    obtain ⟨i,hi,hn⟩ := fewIncoming P hs h
    let D := insert i (S.filter (P i) ∪ S.filter (fun j => P j i))
    have hd : D ⊆ S := Finset.insert_subset hi
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hD : D.card ≤ 2*k+1 := by
      refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
      rw [two_mul]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add (h i hi) hn)
    have he : S \ D ⊂ S := ⟨Finset.sdiff_subset,fun ht => (Finset.mem_sdiff.mp (ht hi)).2
      (Finset.mem_insert_self _ _)⟩
    obtain ⟨T,ht,hT,hP⟩ := ih _ he (fun v hv =>
      (Finset.card_le_card (Finset.filter_subset_filter _ he.1)).trans (h v (he.1 hv)))
    have step (j) (hj : j ∈ T) : j ≠ i ∧ ¬ P i j ∧ ¬ P j i := by
      obtain ⟨hj',hn'⟩ := Finset.mem_sdiff.mp (ht hj)
      simpa [D,hj'] using hn'
    refine ⟨insert i T,Finset.insert_subset hi (ht.trans he.1),?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun hi' => (step i hi').1 rfl),Nat.mul_succ]
      have := Finset.card_sdiff_add_card_eq_card hd
      omega
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha|ha <;> rcases Finset.mem_insert.mp hb with hb|hb
      · exact (hab (ha.trans hb.symm)).elim
      · subst a;exact (step b hb).2.1
      · subst b;exact (step a ha).2.2
      · exact hP a ha b hb hab

theorem cliqueIndices (f : I → V) (h : ∀ i ∈ S, f i ∈ R)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj (f i) (f j)) :
    S.card ≤ homOn G R := by
  have hi : Set.InjOn f (S:Set I) :=
    fun i ha j hb he => Classical.byContradiction fun hn => (hc _ ha _ hb hn).ne he
  rw [← Finset.card_image_of_injOn hi]
  refine LocalTest.homBound ?_ (.inl ?_)
  · intro v hv;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv;exact h _ hi
  · intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact hc _ hi _ hj (fun e => hab (congrArg f e))

end SixVertexEH
end
end

-- Source Conflicts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V I : Type} {G : SimpleGraph V} {A B R : Finset V} {a b : I → V}

structure Reps (G : SimpleGraph V) (A B : Finset V) (a b : I → V) : Prop where
  rule : Rule G A B
  left : ∀ i, a i ∈ A
  right : ∀ i, b i ∈ B
  adj : ∀ i, G.Adj (a i) (b i)
  distinct : Function.Injective (fun i => box G A B (a i,b i))

def conflict (G : SimpleGraph V) (a b : I → V) (i j : I) : Prop :=
  G.Adj (a i) (b j) ∧ ¬ G.Adj (a i) (a j)

def clashes (G : SimpleGraph V) (a b : I → V) (i j : I) : Prop :=
  conflict G a b i j ∨ conflict G b a i j

namespace Reps

theorem swap (h : Reps G A B a b) : Reps G B A b a :=
  ⟨h.rule.swap,h.right,h.left,fun _ => (h.adj _).symm,
    fun _ _ he => h.distinct (congrArg Prod.swap he)⟩

theorem shared (h : Reps G A B a b) {i j : I} (he : conflict G a b i j) :
    box G A B (a j,b j) = box G A B (a i,b j) :=
  shareRight h.rule (h.left _) (h.left _) (h.right _) (h.adj _) he.1 (fun h => he.2 h.symm)

theorem few (h : Reps G A B a b) (hb : B ⊆ R) (S : Finset I) (i : I) :
    (S.filter (conflict G a b i)).card ≤ homOn G R := by
  apply cliqueIndices b (fun _ _ => hb (h.right _))
  intro j hj k hk hjk
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  by_contra hn
  have he := shareLeft h.rule (h.left i) (h.right j) (h.right k) hj'.1 hk'.1 hn
  exact hjk (h.distinct ((h.shared hj').trans (he.trans (h.shared hk').symm)))

theorem select (h : Reps G A B a b) (ha : A ⊆ R) (hb : B ⊆ R) (S : Finset I) :
    ∃ T ⊆ S, S.card ≤ (4*homOn G R+1)*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj (a i) (b j) →
        G.Adj (a i) (a j) ∧ G.Adj (b i) (b j) := by
  let P := clashes G a b
  have hp (i) (_ : i ∈ S) : (S.filter (P i)).card ≤ 2*homOn G R := by
    have hs : S.filter (P i) ⊆ S.filter (conflict G a b i) ∪ S.filter (conflict G b a i) := by
      intro j hj
      obtain ⟨hj',he|he⟩ := Finset.mem_filter.mp hj
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj',he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj',he⟩)
    rw [two_mul]
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (h.few hb S i) (h.swap.few ha S i)))
  obtain ⟨T,ht,hT,hp'⟩ := thinRelation P S hp
  refine ⟨T,ht,by rwa [← mul_assoc,show 2*2=4 by decide] at hT,?_⟩
  intro i hi j hj hij he
  constructor
  · by_contra hn
    exact hp' i hi j hj hij (.inl ⟨he,hn⟩)
  · by_contra hn
    exact hp' j hj i hi hij.symm (.inr ⟨he.symm,fun h => hn h.symm⟩)

end Reps

theorem representatives (h : Rule G A B) :
    ∃ a b : rects G A B → V, Reps G A B a b := by
  have step (t : rects G A B) : ∃ a b, a ∈ A ∧ b ∈ B ∧ G.Adj a b ∧ box G A B (a,b) = t.val := by
    obtain ⟨⟨a,b⟩,hs,he⟩ := Finset.mem_image.mp t.property
    obtain ⟨hs',had⟩ := Finset.mem_filter.mp hs
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hs'
    exact ⟨a,b,ha,hb,had,he⟩
  choose a b ha hb he hf using step
  exact ⟨a,b,h,ha,hb,he,fun i j h => Subtype.ext ((hf i).symm.trans (h.trans (hf j)))⟩

end SixVertexEH.Square
end
end

-- Source RectBound.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Square
variable {V I : Type} {G : SimpleGraph V} {A B R : Finset V} {a b : I → V} {p : V} {σ : ℝ}

theorem Reps.control (h : Reps G A B a b) (hw : Works (pentagonLayers 2) σ)
    (hf : Avoids G squareLeaves) (ha : A ⊆ R) (hb : B ⊆ R) (hu : Full G p A)
    (hv : EmptyTo G p B) (S : Finset I) :
    (S.card : ℝ) ≤ (4*(homOn G R:ℝ)+1)*(homOn G R:ℝ)^(1/σ) := by
  obtain ⟨T,_,hs,hc⟩ := h.select ha hb S
  refine le_trans (Nat.cast_le.mpr hs) ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases T.eq_empty_or_nonempty with he|ht
  · rw [he,Finset.card_empty,Nat.cast_zero];positivity
  have : Nonempty T := ht.to_subtype
  let u (i : T) := a i.val
  let v (i : T) := b i.val
  let Z := G.comap v
  have hi : Function.Injective v := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    have had : G.Adj (a i.val) (v j) := he ▸ show G.Adj (a i.val) (v i) from h.adj _
    exact (hc _ i.property _ j.property hn had).2.ne he
  let f : Z ↪g subgraphOn G R := ⟨⟨fun i => ⟨v i,hb (h.right _)⟩,
    fun _ _ he => hi (congrArg Subtype.val he)⟩,by intro i j;rfl⟩
  have hz : Avoids Z (pentagonLayers 2) := by
    rintro ⟨g⟩
    apply Paired.impossible (G:=G) (a:=u ∘ g) (b:=v ∘ g) (p:=p)
    exact ⟨hf,fun i j => g.map_adj_iff,fun _ => h.adj _,fun _ => hu _ (h.left _),
      fun _ => hv _ (h.right _),fun i j hn =>
        hc _ (g i).property _ (g j).property (fun he => hn (g.injective (Subtype.ext he)))⟩
  have hx := Reduction.boundHost _ _ _ hw hz
  rw [Fintype.card_coe] at hx
  have hσ := hw.1
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
    (hx.trans (Nat.cast_le.mpr (Reduction.homNum_le_embedding f))) (by positivity : 0 ≤ 1/σ))
  rw [← Real.rpow_mul (by positivity),mul_one_div_cancel hσ.ne',Real.rpow_one]
end Square
open Square

/-- Lemma 6.3. The exponent is absolute, independent of the sets and the graph. -/
theorem lem_6_3 :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (R P : Finset (Fin n)) e r,
      TraceSetting G squareLeaves R P e r → ∀ p ∈ P, ∀ A ⊆ R, ∀ B ⊆ R, Disjoint A B →
      Full G p A → EmptyTo G p B →
      let h : ℝ := homOn G R
      ∃ l : ℕ, (l : ℝ) ≤ 2 * h * (4 * h + 1) * h ^ (1 / σ) ∧ RectanglePartition G A B l := by
  obtain ⟨σ,hw⟩ := layersEH 2
  refine ⟨σ,hw.1,?_⟩
  intro n G R P e r h p hp A ha B hb _ hu hv
  have hr := rule h hp ha hb hu hv
  obtain ⟨a,b,hc⟩ := representatives hr
  refine ⟨_,?_,partition hr⟩
  have ht := hc.control hw h.free ha hb hu hv Finset.univ
  rw [Finset.card_univ,Fintype.card_coe] at ht
  have hh : (1:ℝ) ≤ homOn G R := by exact_mod_cast h.rows
  refine ht.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith)
end SixVertexEH
end
end

-- Source Entrywise.lean
section
noncomputable section
open scoped Classical
namespace SixVertexEH.Square
variable {I T : Type} {L : ℕ}

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem yes {p : Prop} (h : p) : bit p = 1 := ite_eq_left h
theorem no {p : Prop} (h : ¬ p) : bit p = 0 := ite_eq_right h

def Factors (P : I → I → Prop) (L : ℕ) : Prop :=
  ∃ (k : ℕ) (x y : Fin k → I → ℝ), k ≤ L ∧ ∀ i j, (∑ r, x r i * y r j) = bit (P i j)

/-- Expand the entrywise product to factor the identity through the space of
all choices of one rank-one summand from each test. -/
theorem countByTests [Fintype I] [Fintype T] (P : T → I → I → Prop)
    (h : ∀ t, Factors (P t) L) (he : ∀ i j, (∀ t, P t i j) ↔ i = j) :
    Fintype.card I ≤ L ^ Fintype.card T := by
  unfold Factors at h
  choose k x y hk hp using h
  let W := ∀ t, Fin (k t)
  let A : Matrix I W ℝ := Matrix.of (fun i w => ∏ t, x t (w t) i)
  let B : Matrix W I ℝ := Matrix.of (fun w j => ∏ t, y t (w t) j)
  have hab : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ w : ∀ t, Fin (k t), (∏ t, x t (w t) i) * ∏ t, y t (w t) j) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t r => x t r i * y t r j)]
    simp_rw [hp]
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact Finset.prod_eq_one (fun t _ => yes ((he i j).mpr hij t))
    · rw [ite_eq_right hij]
      obtain ⟨t,ht⟩ := not_forall.mp (mt (he i j).mp hij)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (no ht)
  have hc := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hab,Matrix.rank_one] at hc
  refine hc.trans ?_
  let f (w : W) (t : T) := Fin.castLE (hk t) (w t)
  have hf : Function.Injective f := fun _ _ he =>
    funext fun t => Fin.ext (congrArg (@Fin.val L) (congrFun he t))
  simpa using Fintype.card_le_of_injective f hf

theorem Factors.test {P : I → I → Prop} (h : Factors P L) (p : Prop) :
    Factors (fun i j => P i j ↔ p) (L+1) := by
  obtain ⟨k,x,y,hk,he⟩ := h
  by_cases hp : p
  · simp only [hp,iff_true]
    exact ⟨_,x,y,by omega,he⟩
  simp only [hp,iff_false]
  refine ⟨k+1,Fin.cases (fun _ => 1) (fun r i => - x r i),
    Fin.cases (fun _ => 1) y,by omega,?_⟩
  intro i j
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,neg_mul,Finset.sum_neg_distrib,he]
  by_cases h : P i j <;> simp [bit,h]

end SixVertexEH.Square
end
end

-- Source Factor.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {I V : Type} {G : SimpleGraph V} {A B R P : Finset V} {L l : ℕ}

theorem splitRect (h : RectanglePartition G A B l) (hl : l ≤ L)
    {a b : I → V} (ha : ∀ i, a i ∈ A) (hb : ∀ j, b j ∈ B) :
    Factors (fun i j => G.Adj (a i) (b j)) L := by
  obtain ⟨X,Y,hx,hu⟩ := h
  refine ⟨l,fun r i => bit (a i ∈ X r),fun r j => bit (b j ∈ Y r),hl,?_⟩
  intro i j
  dsimp only
  by_cases he : G.Adj (a i) (b j)
  · obtain ⟨r,hr,hq⟩ := hu _ (ha i) _ (hb j) he
    rw [yes he,Finset.sum_eq_single r]
    · rw [yes hr.1,yes hr.2,mul_one]
    · intro s _ hn
      by_cases hs : a i ∈ X s
      · rw [no (show b j ∉ Y s from fun hh => hn (hq s ⟨hs,hh⟩)),mul_zero]
      · rw [no hs,zero_mul]
    · simp
  · rw [no he]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : a i ∈ X s
    · rw [no (show b j ∉ Y s from fun hh => he ((hx s).2.2.2.2 _ hs _ hh)),mul_zero]
    · rw [no hs,zero_mul]

def Low (G : SimpleGraph V) (R P : Finset V) (L : ℕ) : Prop :=
  ∀ p ∈ P, ∀ A ⊆ R, ∀ B ⊆ R, Disjoint A B → Full G p A → EmptyTo G p B →
    ∃ l, l ≤ L ∧ RectanglePartition G A B l

theorem testOn (h : Low G R P L) {a b : I → V}
    (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) {p : V} (hp : p ∈ P)
    (he : ∀ i, G.Adj p (a i)) (hn : ∀ j, ¬ G.Adj p (b j)) (q : Prop) :
    Factors (fun i j => G.Adj (a i) (b j) ↔ q) (L+1) := by
  let A := R.filter (fun x => G.Adj p x)
  let B := R.filter (fun x => ¬ G.Adj p x)
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  obtain ⟨l,hl,hr⟩ := h p hp A (Finset.filter_subset ..) B (Finset.filter_subset ..) hd
    (fun _ hv => (Finset.mem_filter.mp hv).2) (fun _ hv => (Finset.mem_filter.mp hv).2)
  exact (splitRect hr hl (a:=a) (b:=b) (fun i => Finset.mem_filter.mpr ⟨ha i,he i⟩)
    (fun i => Finset.mem_filter.mpr ⟨hb i,hn i⟩)).test q

end SixVertexEH.Square
end
end

-- Source CrossCopy.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
abbrev H := pentagonLayers 2
abbrev Tests := {q : D × D // q.1 ≠ q.2}

variable {V I : Type} {G : SimpleGraph V} {R P : Finset V} {a b : H ↪g G} {e r : V} {L : ℕ}

def missed (P : Finset V) (a : H ↪g G) : Finset V :=
  P.filter fun p => ∀ u, ¬ G.Adj p (a u)

def Compatible (a b : H ↪g G) : Prop :=
  ∀ i j, i ≠ j → (G.Adj (a i) (b j) ↔ H.Adj i j)

theorem Compatible.swap (h : Compatible a b) : Compatible b a := by
  intro i j hn
  rw [G.adj_comm,H.adj_comm]
  exact h _ _ hn.symm

/-- Replace the vertex at position u. A pin missed by the old copy
but seeing the new vertex also certifies that the new vertex is fresh. -/
theorem Compatible.sub [Fintype V] (h : Compatible a b)
    (hs : TraceSetting G squareLeaves R P e r) (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) :
    missed P b ⊆ missed P a := by
  intro p hp
  obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hp,?_⟩
  intro u hu
  let c (i : D) := if i = u then a u else b i
  have cu : c u = a u := by simp [c]
  have cv (i : D) (hi : i ≠ u) : c i = b i := by simp [c,hi]
  have unique (i : D) (hi : G.Adj p (c i)) : i = u := by
    by_contra hne
    rw [cv i hne] at hi
    exact hn _ hi
  have cp : G.Adj p (c u) := cu.symm ▸ hu
  have cr (i) : c i ∈ R := by unfold c;split <;> first | exact ha _ | exact hb _
  have ci : Function.Injective c := by
    intro i j hij
    by_cases hi : i = u
    · subst i;exact (unique j (hij ▸ cp)).symm
    by_cases hj : j = u
    · subst j;exact unique i (hij.symm ▸ cp)
    rw [cv i hi,cv j hj] at hij
    exact b.injective hij
  have ca (i j : D) : G.Adj (c i) (c j) ↔ H.Adj i j := by
    by_cases hi : i = u
    · subst i
      by_cases hj : j = u
      · subst j;simp
      rw [cu,cv j hj]
      exact h _ _ (Ne.symm hj)
    by_cases hj : j = u
    · subst j
      rw [cu,cv i hi]
      exact h.swap _ _ hi
    rw [cv i hi,cv j hj]
    exact b.map_adj_iff
  let f : H ↪g G := ⟨⟨c,ci⟩,by intro i j;exact ca i j⟩
  have hout : p ∉ Set.range f := by
    rintro ⟨i,rfl⟩
    exact Finset.disjoint_left.mp hs.marker.1 (cr i) hp
  exact lem_6_2 G f p ⟨hs.free,hout⟩ ⟨u,cp,unique⟩

theorem countCopies [Fintype V] [Fintype I] (hs : TraceSetting G squareLeaves R P e r)
    (hl : Low G R P L) (f : I → (H ↪g G)) (hr : ∀ i u, f i u ∈ R)
    (hi : Function.Injective (fun i => missed P (f i)))
    (hp : ∀ u v : D, u ≠ v → ∃ p ∈ P, (∀ i, G.Adj p (f i u)) ∧ (∀ i, ¬ G.Adj p (f i v))) :
    Fintype.card I ≤ (L+1)^Fintype.card Tests := by
  let Q (q : Tests) (i j : I) := G.Adj (f i q.val.1) (f j q.val.2) ↔ H.Adj q.val.1 q.val.2
  apply countByTests Q
  · rintro ⟨⟨u,v⟩,hn⟩
    obtain ⟨p,hp',he,hm⟩ := hp u v hn
    exact testOn hl (a:=fun i => f i u) (b:=fun i => f i v) (fun i => hr i u)
      (fun i => hr i v) hp' he hm _
  intro i j
  constructor
  · intro h
    have hh : Compatible (f i) (f j) := fun u v hn => h ⟨(u,v),hn⟩
    exact hi (Finset.Subset.antisymm (hh.swap.sub hs (hr j) (hr i)) (hh.sub hs (hr i) (hr j)))
  · rintro rfl q
    exact (f i).map_adj_iff

end SixVertexEH.Square
end
end

-- Source Codes.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V : Type} {G : SimpleGraph V} {X R P : Finset V} {e r : V} {L : ℕ}

def Incomparable (G : SimpleGraph V) (X P : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ p ∈ P, G.Adj p a ∧ ¬ G.Adj p b

def sets (G : SimpleGraph V) (X P : Finset V) : Finset (Finset V) :=
  P.powerset.filter fun K => ∃ f : H ↪g G, (∀ i, f i ∈ X) ∧ missed P f = K

theorem inside {f : H ↪g G} (hf : ∀ i, f i ∈ X) (P : Finset V) :
    missed P f ∈ sets G X P := Finset.mem_filter.mpr
  ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),f,hf,rfl⟩

theorem memSets {k : Finset V} (hk : k ∈ sets G X P) :
    ∃ f : H ↪g G, (∀ i, f i ∈ X) ∧ missed P f = k := (Finset.mem_filter.mp hk).2

theorem setBound [Fintype V] (h : TraceSetting G squareLeaves R P e r)
    (hl : Low G R P L) (hx : X ⊆ R) (hi : Incomparable G X P) :
    (sets G X P).card ≤ P.card ^ Fintype.card Tests * (L+1) ^ Fintype.card Tests := by
  let K := sets G X P
  have ex (k : K) : ∃ f : H ↪g G, (∀ i, f i ∈ X) ∧ missed P f = k.val :=
    memSets k.property
  choose f hf he using ex
  have sep (k : K) (q : Tests) : ∃ p : P, G.Adj p.val (f k q.val.1) ∧ ¬ G.Adj p.val (f k q.val.2) := by
    obtain ⟨p,hp,ha,hb⟩ := hi _ (hf k q.val.1) _ (hf k q.val.2) ((f k).injective.ne q.property)
    exact ⟨⟨p,hp⟩,ha,hb⟩
  choose code ha hb using sep
  change K.card ≤ _
  rw [← Fintype.card_coe,← Finset.card_univ]
  apply Rows.classes (T:=Finset.univ) _ code (fun _ _ => Finset.mem_univ _) (by simp)
  intro U _ hu
  rw [← Fintype.card_coe]
  apply countCopies h hl (fun i : U => f i.val) (fun i u => hx (hf i.val u))
  · intro i j hh
    apply Subtype.ext
    apply Subtype.ext
    exact (he i.val).symm.trans (hh.trans (he j.val))
  intro u v hn
  let q : Tests := ⟨(u,v),hn⟩
  rcases U.eq_empty_or_nonempty with h0|hne
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp h.pins
    exact ⟨p,hp,fun i => (by simpa [h0] using i.property : False).elim,
      fun i => (by simpa [h0] using i.property : False).elim⟩
  obtain ⟨k,hk⟩ := hne
  refine ⟨_,(code k q).property,?_,?_⟩
  · intro i
    rw [hu _ hk _ i.property]
    exact ha _ q
  · intro i
    rw [hu _ hk _ i.property]
    exact hb _ q

end SixVertexEH.Square
end
end

-- Source MaxMiss.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Square
variable {V : Type} {G : SimpleGraph V} {X R P : Finset V} {t : ℕ}

def labels (G : SimpleGraph V) (X P : Finset V) : Finset (Option (Finset V × V)) :=
  insert none (((sets G X P) ×ˢ P).image some)

/-- In a copy through this vertex, the number of missed pins is smaller
than the number this label requires every vertex of its fiber to miss. -/
def Cert (G : SimpleGraph V) (X P : Finset V) (v : V) (o : Option (Finset V × V)) : Prop :=
  ∀ f : H ↪g G, (∀ i, f i ∈ X) → v ∈ Set.range f →
    ∃ K p, o = some (K,p) ∧ p ∈ P ∧ p ∉ K ∧ K ⊆ P ∧
      EmptyTo G v (insert p K) ∧ (missed P f).card ≤ K.card

theorem chooseLabel (hi : Incomparable G X P) (v : V) :
    ∃ o ∈ labels G X P, Cert G X P v o := by
  let Y := (sets G X P).filter fun K =>
    ∃ f : H ↪g G, (∀ i, f i ∈ X) ∧ v ∈ Set.range f ∧ missed P f = K
  have hy (f : H ↪g G) (hf : ∀ i, f i ∈ X) (hv : v ∈ Set.range f) :
      missed P f ∈ Y := Finset.mem_filter.mpr ⟨inside hf P,f,hf,hv,rfl⟩
  rcases Y.eq_empty_or_nonempty with h₀|h₁
  · refine ⟨none,Finset.mem_insert_self ..,fun f hf hv => ?_⟩
    exact (Finset.notMem_empty _ (h₀ ▸ hy f hf hv)).elim
  obtain ⟨K,hk,hm⟩ := Finset.exists_max_image Y Finset.card h₁
  obtain ⟨hk',f,hf,⟨i,rfl⟩,rfl⟩ := Finset.mem_filter.mp hk
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨p,hp,ha,hb⟩ := hi _ (hf j) _ (hf i) (f.injective.ne hj)
  refine ⟨some (missed P f,p),Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
    (Finset.mem_product.mpr ⟨hk',hp⟩)),?_⟩
  intro g hg hv
  refine ⟨_,_,rfl,hp,fun hh => (Finset.mem_filter.mp hh).2 j ha,
    Finset.filter_subset ..,?_,hm _ (hy g hg hv)⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact fun h => hb h.symm
  · exact fun h => (Finset.mem_filter.mp hq).2 i h.symm

theorem labeled (h : Reduction.Poly H t) (hx : X ⊆ R) (hi : Incomparable G X P) :
    X.card ≤ ((sets G X P).card * P.card + 1) * homOn G R ^ t := by
  choose o ho hc using chooseLabel hi
  have hb : (labels G X P).card ≤ (sets G X P).card * P.card + 1 := by
    unfold labels
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_image_le.trans_eq (Finset.card_product ..)
  apply Rows.classes X o (fun v _ => ho v) hb
  intro A ha he
  apply Rows.polyBound h (ha.trans hx)
  intro f hf
  have step (i) := hc (f i) f (fun u => ha (hf u)) ⟨i,rfl⟩
  obtain ⟨K,p,hk,hp,hn,hs,_,hm⟩ := step (0,0)
  have hh : insert p K ⊆ missed P f := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨(Finset.insert_subset hp hs) hq,?_⟩
    intro i
    obtain ⟨L,r,hr,_,_,_,hu,_⟩ := step i
    rw [he _ (hf i) _ (hf (0,0)),hk] at hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact fun ha => hu _ hq ha.symm
  have hcard := (Finset.card_le_card hh).trans hm
  rw [Finset.card_insert_of_notMem hn] at hcard
  omega

end SixVertexEH.Square
end
end

-- Source SquareEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Rows

theorem bump {b k l : ℕ} (hb : 2 ≤ b) (hk : k ≤ b^l) : k+1 ≤ b^(l+1) := by
  have hl : 1 ≤ b^l := one_le_pow₀ (by omega)
  rw [pow_succ]
  exact (show k+1 ≤ b^l*2 by omega).trans (Nat.mul_le_mul_left _ hb)
end Rows

namespace Square
open Rows
variable {V : Type} {G : SimpleGraph V} {R P X : Finset V} {e r : V}

theorem lowExponent : ∃ t : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) R P e r,
    TraceSetting G squareLeaves R P e r → Low G R P (base G R P ^ t) := by
  obtain ⟨σ,hσ,h⟩ := lem_6_3
  obtain ⟨s,hs⟩ := exists_nat_gt (1/σ)
  refine ⟨4+s,?_⟩
  intro n G R P e r h' p hp A ha B hb hd h₁ h₂
  obtain ⟨l,hl,hr⟩ := h n G R P e r h' p hp A ha B hb hd h₁ h₂
  refine ⟨l,?_,hr⟩
  let b := base G R P
  have hu : 4 ≤ b := (small h').1
  have hx : homOn G R + 2 ≤ b := by unfold b base;omega
  have hh : 1 ≤ homOn G R := h'.rows
  have hb' : (1:ℝ) ≤ homOn G R := by exact_mod_cast hh
  have hpow := Real.rpow_le_rpow_of_exponent_le hb' hs.le
  rw [Real.rpow_natCast] at hpow
  have h₃ := hl.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h₄ : l ≤ 2*homOn G R * (4*homOn G R+1) * homOn G R^s := by exact_mod_cast h₃
  have hn : 4*homOn G R + 1 ≤ b^2 :=
    (show 4*homOn G R+1 ≤ 4*b by omega).trans (by rw [sq];gcongr)
  rw [pow_add,show 4=2+2 by decide,pow_add]
  exact h₄.trans (Nat.mul_le_mul (Nat.mul_le_mul (le_trans (by omega) hn) hn)
    (Nat.pow_le_pow_left (by exact Nat.le_of_add_right_le hx) _))

theorem uniform [Fintype V] (h : TraceSetting G squareLeaves R P e r)
    {t u : ℕ} (hl : Low G R P (base G R P ^ t)) (hw : Reduction.Poly H u)
    (hx : X ⊆ R) (hi : Incomparable G X P) :
    X.card ≤ base G R P ^ (((1+(t+1))*Fintype.card Tests + 1 + 1)+u) := by
  let b := base G R P
  obtain ⟨hu,hp,hr⟩ := small h
  have hb : 2 ≤ b := (show 2 ≤ 4 by decide).trans hu
  have hk : (sets G X P).card ≤ b^((1+(t+1))*Fintype.card Tests) := by
    refine (setBound h hl hx hi).trans ?_
    rw [pow_mul,pow_add,pow_one,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left (bump hb le_rfl) _)
  refine (labeled hw hx hi).trans ?_
  rw [pow_add]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hr _)
  apply bump hb
  rw [pow_succ]
  exact Nat.mul_le_mul hk hp

theorem tracesBound : ∃ z : ℝ, TraceCondition squareLeaves z := by
  obtain ⟨t,hl⟩ := lowExponent
  obtain ⟨u,_,hw⟩ := Reduction.polyOfEH (layersEH 2)
  refine ⟨↑(1+(((1+(t+1))*Fintype.card Tests + 1 + 1)+u)),Rows.ofBound (by omega) ?_⟩
  intro n G R P e r h X hx _ hi
  rw [pow_add,pow_one]
  have hp : P.card+1 ≤ base G R P := by unfold base;omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  apply bySize X G (Finset.Subset.refl P)
  intro A ha he
  apply uniform h (hl _ G _ _ _ _ h) hw (ha.trans hx)
  intro a ha' b hb' hn
  exact equalSize (he _ ha' _ hb') (fun hh => hn (hi (ha ha') (ha hb') hh))

end Square

/-- Theorem 6.1. The square with leaves at adjacent corners. -/
theorem thm_6_1 : EH squareLeaves := by
  apply Rows.applyLeaf 4 0 1 _ _ (by decide) Square.tracesBound
    Select.squareLeavesIndex_eh Select.squareLeaves_mix <;> unfold squareLeaves <;> decide +kernel

end SixVertexEH
end
end

-- Source ModBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace GrowPrime
variable {I : Type} {Q : SimpleGraph I} {S W M N : Finset I} {a b x y i j : I}

def Flat (Q : SimpleGraph I) (W : Finset I) (x : I) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, Q.Adj x i ↔ Q.Adj x j

def Twin (Q : SimpleGraph I) (W : Finset I) (i x : I) : Prop :=
  ∀ j ∈ W, j ≠ i → (Q.Adj j x ↔ Q.Adj j i)

theorem module_iff : ModuleOn Q S M ↔
    M ⊆ S ∧ ∀ z ∈ S, z ∉ M → Flat Q M z := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun z hz hn i hi j hj => ?_⟩
    rcases h _ hz hn with ha|ha
    · exact iff_of_true (ha _ hi) (ha _ hj)
    · exact iff_of_false (ha _ hi) (ha _ hj)
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun z hz hn => ?_⟩
    by_cases ha : Full Q z M
    · exact .inl ha
    · right
      intro i hi he
      exact ha (fun j hj => (h _ hz hn _ hi _ hj).mp he)

theorem notFlat (hs : PrimeOn Q S) (hw : W ⊆ S) (hn : 2 ≤ W.card)
    (hne : W ≠ S) : ∃ z ∈ S, z ∉ W ∧ ¬ Flat Q W z := by
  by_contra! hh
  exact hne (hs _ (module_iff.mpr ⟨hw,fun z hz hz' => hh z hz hz'⟩) hn)

theorem notSame (hw : PrimeOn Q W) (hn : 4 ≤ W.card) (hi : i ∈ W) :
    ¬ Flat Q (W.erase i) i := by
  intro hf
  have hm : ModuleOn Q W (W.erase i) := by
    apply module_iff.mpr
    refine ⟨Finset.erase_subset ..,?_⟩
    intro v hv hv'
    have : v = i := by by_contra h;exact hv' (Finset.mem_erase.mpr ⟨h,hv⟩)
    exact this.symm ▸ hf
  have ht := hw _ hm (by rw [Finset.card_erase_of_mem hi];omega)
  exact Finset.notMem_erase i W (ht.ge hi)

theorem unique (hw : PrimeOn Q W) (hn : 4 ≤ W.card) (hi : i ∈ W) (hj : j ∈ W)
    (h₁ : Twin Q W i x) (h₂ : Twin Q W j x) : i = j := by
  by_contra hij
  have hm : ModuleOn Q W {i,j} := by
    refine module_iff.mpr ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),?_⟩
    intro v hv hv' a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv' ha hb
    have e := (h₁ _ hv hv'.1).symm.trans (h₂ _ hv hv'.2)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto
  have ht := hw _ hm (by simp [hij])
  have : W.card = 2 := by rw [← ht];simp [hij]
  omega

theorem twinMixed (hw : PrimeOn Q W) (hn : 4 ≤ W.card) (hi : i ∈ W)
    (ht : Twin Q W i x) : ¬ Flat Q W x := by
  intro hf
  apply notSame hw hn hi
  intro j hj k hk
  obtain ⟨hj',hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hk',hk⟩ := Finset.mem_erase.mp hk
  rw [Q.adj_comm i j,Q.adj_comm i k,← ht j hj hj',← ht k hk hk',Q.adj_comm j x,Q.adj_comm k x]
  exact hf _ hj _ hk

theorem restrict (hm : ModuleOn Q S M) (hs : W ⊆ S) : ModuleOn Q W (M ∩ W) := by
  apply module_iff.mpr
  refine ⟨Finset.inter_subset_right,?_⟩
  intro z hz hn u hu v hv
  exact (module_iff.mp hm).2 _ (hs hz) (fun hh => hn (Finset.mem_inter.mpr ⟨hh,hz⟩))
    _ (Finset.mem_inter.mp hu).1 _ (Finset.mem_inter.mp hv).1

theorem smallTwin (hm : ModuleOn Q S M) (hs : W ⊆ S) (hw : PrimeOn Q W)
    (hn : ¬ W ⊆ M) (hi : i ∈ W) (hi' : i ∈ M) (hx : x ∈ M) : Twin Q W i x := by
  intro j hj hne
  apply (module_iff.mp hm).2 _ (hs hj) _ _ hx _ hi'
  intro hj'
  have h := hw _ (restrict hm hs) (Finset.one_lt_card.mpr
    ⟨j,Finset.mem_inter.mpr ⟨hj',hj⟩,i,Finset.mem_inter.mpr ⟨hi',hi⟩,hne⟩)
  exact hn (h.ge.trans Finset.inter_subset_left)

end GrowPrime
end SixVertexEH
end
end

-- Source Enlarge.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.GrowPrime
variable {I : Type} {Q : SimpleGraph I} {S W M N : Finset I} {x y i j : I}

theorem grow (hw : PrimeOn Q W) (hs : W ⊆ S)
    (hfull : ∀ M, ModuleOn Q S M → W ⊆ M → S ⊆ M)
    (hsep : ∀ x ∈ S, x ∉ W → ∀ y ∈ S, y ∉ W → x ≠ y →
      ¬ ∀ i ∈ W, Q.Adj i x ↔ Q.Adj i y)
    (hnew : ∀ x ∈ S, x ∉ W → ∀ i ∈ W, Twin Q W i x →
      ∃ y ∈ S, ¬ Twin Q W i y ∧ ¬ (Q.Adj y x ↔ Q.Adj y i)) : PrimeOn Q S := by
  intro M hm hn
  apply Finset.Subset.antisymm hm.1
  apply hfull _ hm
  by_contra h
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hn
  have avoid (i) (hi : i ∈ W) (hi' : i ∈ M) (z) (hz : z ∈ M) (hz' : z ∉ W) : False := by
    have ht := smallTwin hm hs hw h hi hi' hz
    obtain ⟨w,hw',ht',hd⟩ := hnew _ (hm.1 hz) hz' _ hi ht
    exact hd ((module_iff.mp hm).2 _ hw'
      (fun hh => ht' (smallTwin hm hs hw h hi hi' hh)) _ hz _ hi')
  by_cases hx' : x ∈ W
  · by_cases hy' : y ∈ W
    · have h' := hw _ (restrict hm hs) (Finset.one_lt_card.mpr
        ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩,y,Finset.mem_inter.mpr ⟨hy,hy'⟩,hxy⟩)
      exact h (h'.ge.trans Finset.inter_subset_left)
    exact avoid _ hx' hx _ hy hy'
  by_cases hy' : y ∈ W
  · exact avoid _ hy' hy _ hx hx'
  apply hsep _ (hm.1 hx) hx' _ (hm.1 hy) hy' hxy
  intro i hi
  exact (module_iff.mp hm).2 _ (hs hi) (fun hi' => avoid _ hi hi' _ hx hx') _ hx _ hy

theorem force (hm : ModuleOn Q S M) (ht : W ⊆ M) (hx : x ∈ S)
    (hf : ¬ Flat Q W x) : x ∈ M := by
  by_contra h
  exact hf (fun _ ha _ hb => (module_iff.mp hm).2 _ hx h _ (ht ha) _ (ht hb))

theorem single (hw : PrimeOn Q W) (hx : ¬ Flat Q W x)
    (ht : ∀ i ∈ W, ¬ Twin Q W i x) : PrimeOn Q (insert x W) := by
  have hx' (v) (hv : v ∈ insert x W) (hn : v ∉ W) : v = x :=
    (Finset.mem_insert.mp hv).resolve_right hn
  refine grow hw (Finset.subset_insert ..) (fun _ hm hs =>
    Finset.insert_subset (force hm hs (Finset.mem_insert_self ..) hx) hs) ?_ ?_
  · intro u hu hu' v hv hv' hne
    exact (hne ((hx' _ hu hu').trans (hx' _ hv hv').symm)).elim
  intro v hv hv' i hi h
  exact (ht i hi ((hx' _ hv hv') ▸ h)).elim

theorem double (hw : PrimeOn Q W) (hn : 4 ≤ W.card) (hi : i ∈ W)
    (ht : Twin Q W i x) (hu : ¬ Twin Q W i y) (hd : ¬ (Q.Adj y x ↔ Q.Adj y i)) :
    PrimeOn Q (insert x (insert y W)) := by
  let T := insert x (insert y W)
  have hx : x ∈ T := Finset.mem_insert_self ..
  have hy : y ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have ho (z) (hz : z ∈ T) (hz' : z ∉ W) : z = x ∨ z = y := by
    rcases Finset.mem_insert.mp hz with h|h
    · exact .inl h
    exact .inr ((Finset.mem_insert.mp h).resolve_right hz')
  have hdiff : ¬ ∀ k ∈ W, Q.Adj k x ↔ Q.Adj k y := fun hh =>
    hu (fun k hk hne => (hh _ hk).symm.trans (ht _ hk hne))
  refine grow hw (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) ?_ ?_ ?_
  · intro M hm hs
    have h₁ := force hm hs hx (twinMixed hw hn hi ht)
    have h₂ : y ∈ M := by
      by_contra hy'
      exact hd ((module_iff.mp hm).2 _ hy hy' _ h₁ _ (hs hi))
    exact Finset.insert_subset h₁ (Finset.insert_subset h₂ hs)
  · intro u h₁ h₂ v h₃ h₄ hne h
    rcases ho _ h₁ h₂ with rfl|rfl <;> rcases ho _ h₃ h₄ with rfl|rfl
    · exact hne rfl
    · exact hdiff h
    · exact hdiff (fun _ hk => (h _ hk).symm)
    · exact hne rfl
  intro v hv hv' j hj ht'
  rcases ho _ hv hv' with eq|eq <;> subst v
  · have he := unique hw hn hi hj ht ht'
    subst j
    exact ⟨_,hy,hu,hd⟩
  · have hne : j ≠ i := fun he => hu (he ▸ ht')
    refine ⟨_,hx,fun h => hne (unique hw hn hj hi h ht),?_⟩
    intro he
    apply hd
    rw [Q.adj_comm y x,he,Q.adj_comm x j,ht _ hj hne,Q.adj_comm y i,
      ht' _ hi hne.symm,Q.adj_comm j i]

end SixVertexEH.GrowPrime
end
end
