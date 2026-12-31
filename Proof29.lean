import Proof28

-- Source UGrid.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

theorem root_pow (s : Scale) (r : ℕ) : root s r ^ 20 = s.gridSize r := by
  rw [root,← pow_mul,Scale.gridSize,Scale.expn]
  congr 1
  ring

theorem rootCast (s : Scale) (r j : ℕ) :
    (s.gridSize r : ℝ)^((j:ℝ)/20) = ((root s r ^ j:ℕ):ℝ) := by
  rw [← root_pow,Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  rw [show ((20:ℕ):ℝ)*(j/20) = (j:ℝ) by push_cast;ring,Real.rpow_natCast]

theorem bound_one (s : Scale) (r : ℕ) :
    (s.gridSize r:ℝ)^(1/20:ℝ) = (root s r:ℝ) := by simpa using rootCast s r 1

theorem bound_nineteen (s : Scale) (r : ℕ) :
    (s.gridSize r:ℝ)^(19/20:ℝ) = ((root s r ^ 19:ℕ):ℝ) := by simpa using rootCast s r 19

abbrev Paint (s : Scale) (r : ℕ) := ColouredGraph s.Family (s.Grid r) (root s r ^ 19)

theorem paint (s : Scale) : ∀ᶠ r : ℕ in atTop, Nonempty (Paint s r) := by
  filter_upwards [eventually_ge_atTop (20 + 12 * Fintype.card s.Family)] with r hr
  have h : 0 < 50*s.dim*s.e := Nat.mul_pos (Nat.mul_pos (by decide) (dimPos s)) s.e_pos
  obtain ⟨J⟩ := exists_colouredGraph s.Family (root s r) (hr.trans (Nat.le_self_pow h.ne' _))
  have hcard : Fintype.card (s.Grid r) = root s r ^ 20 := (card_grid _ _).trans (root_pow s r).symm
  exact ⟨J.comap (Fintype.equivFinOfCardEq hcard).toEmbedding⟩

def plain (J : Paint s r) : SimpleGraph (s.Grid r) where
  Adj a b := ∃ c, J.rel a b c
  symm := ⟨fun _ _ ⟨c,hc⟩ => ⟨c,J.symm hc⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => J.loopless h⟩

def color (J : Paint s r) (a b : s.Grid r) : s.Family :=
  if h : ∃ c, J.rel a b c then h.choose else ∅

theorem color_eq {J : Paint s r} {a b : s.Grid r} (hc : J.rel a b L) :
    color J a b = L := by
  have h : ∃ c, J.rel a b c := ⟨L,hc⟩
  exact (show color J a b = h.choose from dite_eq_left h).trans (J.unique h.choose_spec hc)

def build (f : Maps (Fin s.dim) (Fin (s.letters r)) (s.Grid r)) (pad : s.Grid r)
    (J : Paint s r) (A : Permits H r) : WordData s H r where
  localMap := f
  pad := pad
  grid := plain J
  palette := univ.image Sum.inl
  color a b := Sum.inl (color J a b)
  allow := A.ok

end SixVertexEH.Choices
end
end

-- Source UValid.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

theorem meet {σ τ : H.Sig r} {ξ η : s.Cell → s.Grid r} (h : WordData.Meet H σ τ ξ η) :
    SixCycle.Meet σ τ ξ η := by
  obtain ⟨i,u,he,hn,hf⟩ := h
  exact ⟨i,u,he,hf.symm,hn⟩

theorem valid {f : Maps (Fin s.dim) (Fin (s.letters r)) (s.Grid r)}
    (hf : IsLocal f) (pad : s.Grid r) (J : Paint s r) (A : Permits H r) :
    (build f pad J A).Valid := by
  refine ⟨fun P _ _ u _ => hf P u,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ L _ => mem_image.mpr ⟨L,mem_univ _,rfl⟩
  · rintro x y ⟨L,hL⟩
    exact ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,
      congrArg Sum.inl ((color_eq hL).trans (color_eq (J.symm hL)).symm)⟩
  · rintro a b c ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    exact J.triangle ha hb hc
  · rintro a b c d ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩ ⟨_,hd⟩
    exact J.square ha hb hc hd
  · intro X Y hx hy a ha
    obtain ⟨L,_,rfl⟩ := mem_image.mp ha
    rw [bound_nineteen] at hx hy
    obtain ⟨x,hx,y,hy,h⟩ := J.rich X Y L (Nat.cast_le.mp hx) (Nat.cast_le.mp hy)
    exact ⟨x,hx,y,hy,⟨L,h⟩,congrArg Sum.inl (color_eq h)⟩
  · exact fun _ _ _ _ _ _ h => A.symm h
  · rintro P Q _ _ w z σ σ' τ τ' ξ ξ' η η' u u' v v' h₁ h₂ h₃ h₄ ⟨h,h'⟩
    exact A.cross h₁ h₂ h₃ h₄ (meet h) (meet h')
  intro P _ σ Y hy hs ξ
  rw [bound_one] at hy
  refine A.rich P σ Y ξ ?_ (Nat.cast_le.mp hy)
  intro p hp
  obtain ⟨v,i,hi,hi',rfl⟩ := hs p hp
  exact memPiv v i hi hi'

theorem lists {f : Maps (Fin s.dim) (Fin (s.letters r)) (s.Grid r)}
    (hf : SixCycle.ShortLists (s.gridSize r ^ (s.dim^2/8)) (4000*s.dim^6)
      (s.gridSize r / r^s.e) s.cap H.indices f)
    (pad : s.Grid r) (J : Paint s r) (A : Permits H r) : ShortLists (build f pad J A) := by
  intro v j hj choices L hL hdep good
  let L' (P : s.Family) (x : s.Word r) := if P ∈ choices then L P x else ∅
  have hb (P) (x) : (L' P x).card ≤ s.gridSize r / r^s.e := by
    unfold L'
    split
    next h => exact hL _ h _
    simp
  have hd (P : s.Family) (_ : P.card = j) (x y) (he : SameEntries H.indices f P v x y) :
      L' P x = L' P y := by
    unfold L'
    split
    next h =>
      apply hdep P h x y
      intro T hT u hu hn
      rcases eq_or_ne T P with rfl|h'
      · exact he.2 u hu (fun h => hn (Prod.ext rfl h))
      exact he.1 T (ssubset_of_subset_of_ne hT h') u hu
    rfl
  obtain ⟨F,hF,ht⟩ := hf j hj v L' hb hd
  refine lt_of_le_of_lt (card_le_card ?_) hF
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine ht x _ (mem_filter.mp hx).2 ?_
  intro P hP
  obtain ⟨hc,hl⟩ := mem_filter.mp hP
  refine ⟨(mem_filter.mp hc).2.1,?_⟩
  rw [show L' P x = L P x from ite_eq_left hc]
  exact hl

end SixVertexEH.Choices
end
end

-- Source UEnd.lean
section
noncomputable section
open SimpleGraph SixCycle Filter
open scoped Classical
namespace SixVertexEH
open PaperWords Choices

/-- The joint existence assertion used in Section 20. The hierarchy with its
recovery maps is fixed before the alphabet grows. The other three choices in
Section 19 may depend on r. -/
theorem wordChoices (g : ℕ) (hg : 200 ≤ g) :
    ∃ s : Scale, s.g = g ∧ s.Valid ∧ ∃ H : Hierarchy s, H.Valid ∧ Recovery H ∧
    ∀ᶠ r : ℕ in atTop, ∃ D : WordData s H r, D.Valid ∧ ShortLists D ∧
      ∃ F : SimpleGraph (s.Word r), D.Realizes F := by

  obtain ⟨s,hg',hs⟩ := chooseScale g hg
  obtain ⟨H,hH,hR,hI⟩ := hierarchy hs
  refine ⟨s,hg',hs,H,hH,hR,?_⟩
  have hA := exists_alphabet (params hs) (parts H) (E:=s.expn) s.e_pos rfl
    hs.2.2.2.2.2.2.2.2.2.2 hI
  filter_upwards [hA,Choices.paint s,chooseAllowed hs H] with r ⟨A⟩ ⟨J⟩ ⟨K⟩
  let pad : s.Grid r := fun _ => ⟨0,Nat.zero_lt_of_lt A.one_lt_base⟩
  let D := build A.f pad J K
  have hd : D.Valid := valid A.isLocal pad J K
  refine ⟨D,hd,lists A.lists pad J K,(data hH hd).graph,?_⟩
  intro x y
  exact exists_congr fun P => exists_congr fun L => edgeEq hH hd

end SixVertexEH
end
end

-- Source VDist.lean
section
noncomputable section
open SixCycle SixCycle.Geo Finset
namespace SixVertexEH.WordDegree

variable {D E r t k kJ e : ℕ} {ι : Type}

/-- The allowed pair estimate is only needed for one prescribed
coefficient, signature and row family at a time. -/
def Rich {J : Type} (a : Fin D)
    (ok : Dir E → (J → Grid E r) → (J → Grid E r) → Prop) (k : ℕ) :=
  ∀ X : Finset (Dir E), ∀ f : Dir E → J → Grid E r,
    (∀ v ∈ X, ∃ x : Grid E r, scaled a x = v) → k ≤ X.card →
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ok (y-x) (f x) (f y)

-- Adapted from the class and independent-set estimates in Dai, Ma,
-- Wang and Zhao, SixCycle/Distances.lean. We need just a single colour
-- and one scaled copy of the grid, with the original size thresholds.
theorem classBound [Fintype ι] {J : Type} (c : ι → Fin D) (p : ι)
    (ok : Dir E → (J → Grid E r) → (J → Grid E r) → Prop)
    (edge : Grid E r → Grid E r → Prop)
    (allow : Rich (c p) ok k)
    (colour : ∀ X Y : Finset (Grid E r), kJ ≤ X.card → kJ ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, edge x y)
    (extend : (ι → Grid E r) → J → Grid E r) (s : Finset ((ι → Grid E r) × Grid E r))
    (hclass : ∀ x ∈ s, ∀ y ∈ s, project c p x.1 = project c p y.1)
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      ok w (extend x.1) (extend y.1) → edge x.2 y.2 → False) :
    s.card ≤ k * r ^ E + r ^ E * kJ := by
  classical
  -- the vectors `x` that occur, and the set `Y x` of the vertices that occur with `x`
  let X := s.image Prod.fst
  let Y (x : ι → Grid E r) := (s.filter fun a => a.1 = x).image Prod.snd
  have hY {x : ι → Grid E r} {a : Grid E r} (h : a ∈ Y x) : (x, a) ∈ s := by
    obtain ⟨⟨x', a⟩, h', rfl⟩ := mem_image.mp h
    obtain ⟨hs, rfl⟩ := mem_filter.mp h'
    exact hs
  have hX : ∀ x ∈ X, ∀ y ∈ X, project c p x = project c p y := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    exact hclass x' hx' y' hy'
  have hcard : s.card = ∑ x ∈ X, (Y x).card := by
    rw [card_eq_sum_card_image Prod.fst s]
    refine sum_congr rfl fun x _ => (card_image_of_injOn fun a ha b hb hab => ?_).symm
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  -- fewer than `k + 1` vectors occur with at least `kJ` vertices
  let big := X.filter fun x => kJ ≤ (Y x).card
  have hbig : big.card ≤ k := by
    by_contra! hk
    let ψ (x : ι → Grid E r) := scaled (c p) (x p)
    have hψ : Set.InjOn ψ (X : Set (ι → Grid E r)) := fun x hx y hy h =>
      eq_of_scaled_eq c p (hX x hx y hy) h
    obtain ⟨x₀, -⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
    have : Nonempty (ι → Grid E r) := ⟨x₀⟩
    obtain ⟨u, hu, v, hv, hne, hok⟩ := allow (big.image ψ)
      (fun v => extend (Function.invFunOn ψ X v)) (fun v hv => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hv
        exact ⟨_,rfl⟩) (by
        rw [card_image_of_injOn (hψ.mono (coe_subset.mpr (filter_subset _ _)))]
        exact hk.le)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨hxX, hxY⟩ := mem_filter.mp hx
    obtain ⟨hyX, hyY⟩ := mem_filter.mp hy
    obtain ⟨a, ha, b, hb, hab⟩ := colour (Y x) (Y y) hxY hyY
    obtain ⟨w, hw, hxy⟩ := direction_of_collision c p (hX x hxX y hyX)
      (fun h => hne (congrArg ψ h))
    have hyx : ψ y - ψ x = w := hxy.scaled_sub p
    rw [hψ.leftInvOn_invFunOn hxX, hψ.leftInvOn_invFunOn hyX, hyx] at hok
    exact hind (x, a) (hY ha) (y, b) (hY hb) w hw hxy hok hab
  rw [hcard, ← sum_filter_add_sum_filter_not X fun x => kJ ≤ (Y x).card]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ (r ^ E) fun x _ => ?_).trans (Nat.mul_le_mul_right _ hbig)
    simpa only [card_grid] using card_le_univ (Y x)
  · refine (sum_le_card_nsmul _ _ kJ fun x hx => ?_).trans (Nat.mul_le_mul_right _
      ((card_filter_le _ _).trans (card_le_of_project_eq c p X hX)))
    exact le_of_not_ge (mem_filter.mp hx).2

theorem few [Fintype ι] [DecidableEq ι] {J : Type} (c : ι → Fin D) (p : ι)
    (ok : Dir E → (J → Grid E r) → (J → Grid E r) → Prop)
    (edge : Grid E r → Grid E r → Prop)
    (allow : Rich (c p) ok k)
    (colour : ∀ X Y : Finset (Grid E r), t ^ 19 ≤ X.card → t ^ 19 ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, edge x y)
    (extend : (ι → Grid E r) → J → Grid E r)
    (s : Finset ((ι → Grid E r) × Grid E r))
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      ok w (extend x.1) (extend y.1) → edge x.2 y.2 → False)
    (hr : 1 < r) (hD : Fintype.card ι ≤ D)
    (he : 0 < e) (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t) :
    s.card < (r ^ E / r ^ e) ^ (Fintype.card ι + 1) := by
  refine lt_of_le_of_lt ?_
    (classes_mul_lt hr (Fintype.card_pos_iff.mpr ⟨p⟩) hD he hE hu ht hk)
  rw [← card_projection D E r p, mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun x => project c p x.1)
    (fun _ _ => mem_univ _) _ fun a _ => ?_
  refine classBound c p ok edge allow colour extend _ (fun x hx y hy => ?_)
    fun x hx y hy => hind x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end SixVertexEH.WordDegree
end
end

-- Source VShift.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

/-- For a fixed coefficient i, adding the constant vector 1/i
carries the zero-based pivot set into the paper's pivot set. -/
theorem translated (hd : D.Valid) (hp : H.Qualifies P) (a : Fin s.dim) (σ : H.Sig r) :
    Rich a (fun w => D.allow P w σ) (root s r) := by
  intro X f hs hk
  let c : s.Dir := fun _ => ((a.val:ℝ)+1)⁻¹
  let g (z : s.Dir) := z+c
  have hi : Function.Injective g := fun _ _ e => add_right_cancel e
  have hb : (s.gridSize r:ℝ)^(1/20:ℝ) ≤ sz (X.image g) := by
    rw [bound_one,sz,card_image_of_injective X hi]
    exact Nat.cast_le.mpr hk
  have hv (z) (hz : z ∈ X.image g) :
      ∃ (v : s.Grid r) (i : ℕ), 1 ≤ i ∧ i ≤ s.dim ∧ z = (i:ℝ)⁻¹ • s.point v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨v,rfl⟩ := hs _ hx
    refine ⟨v,a.val+1,Nat.le_add_left _ _,a.isLt,?_⟩
    funext j
    simp [g,c,scaled,Scale.point,div_eq_mul_inv]
    ring
  obtain ⟨z,hz,z',hz',hne,h⟩ := hd.2.2.2.2.2.2.2.2 P hp σ _ hb hv (fun x => f (x-c))
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
  exact ⟨x,hx,y,hy,fun h' => hne (congrArg g h'),by simpa [g] using h⟩

theorem richColour (hh : H.Valid) (hd : D.Valid) (ha : H.Admissible P L)
    (X Y : Finset (s.Grid r)) (hx : root s r ^ 19 ≤ X.card) (hy : root s r ^ 19 ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, (data hh hd).J.rel x y L := by
  have b (T : Finset (s.Grid r)) (h : root s r ^ 19 ≤ T.card) :
      (s.gridSize r:ℝ)^(19/20:ℝ) ≤ sz T := by rw [bound_nineteen];exact Nat.cast_le.mpr h
  obtain ⟨x,hx,y,hy,he,hc⟩ := hd.2.2.2.2.2.1 X Y (b X hx) (b Y hy) _ (hd.2.1 P L ha)
  exact ⟨x,hx,y,hy,he,hc⟩

theorem fewValues (hh : H.Valid) (hd : D.Valid) (hr : 1 < r) (hu : (3*s.dim)^(s.expn*s.dim) ≤ r)
    (hv : (parts H).Admissible s.height (decode H) P L)
    (hP : P ≠ H.parts 0) (h₂ : 2 ≤ s.rows)
    (hW : ∀ x ∈ W, ∀ y ∈ W, ¬ (data hh hd).Edge P L x y) :
    FewValues (maps D) H.indices (s.gridSize r / r^s.e) W P L := by
  let G := data hh hd
  obtain ⟨u,hu'⟩ := G.outside_nonempty hv hP
  intro x _
  change _ < (s.gridSize r / r^s.e) ^ ((G.parts.indices G.h P \ L).card)
  rw [G.card_indices_sdiff hv h₂]
  apply lt_of_le_of_lt (G.card_image_groupValues_le P L _)
  have ha := admissible.mpr hv
  refine few (G.coeff P L) ⟨u,hu'⟩
    (fun w => D.allow P w (projectSig H (G.record L x))) (fun a b => G.J.rel a b L)
    (translated hd ha.1 _ _) (richColour hh hd ha) (G.fill P L) _ ?_
    hr (G.card_outside_le hv) s.e_pos rfl hu (root_pow s r) le_rfl
  intro a ha' b hb w hw halong hok hJ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  obtain ⟨hyW,hyL,hyP⟩ := mem_group.mp hy
  obtain ⟨hzW,hzL,hzP⟩ := mem_group.mp hz
  apply hW y hyW z hzW
  refine ⟨hv,fun i hi => (hyL i hi).symm.trans (hzL i hi),
    fun Q hQ i hi => (hyP Q hQ i hi).symm.trans (hzP Q hQ i hi),hJ,w,hw,halong,
    ha.1,recordOff hh hd,?_⟩
  simp only [G.fill_values] at hok
  rw [← G.record_eq hyL]
  exact hok

end SixVertexEH.WordDegree
end
end

-- Source VLists.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

abbrev bound (s : Scale) (r : ℕ) := s.gridSize r ^ (s.dim^2/8)
abbrev limit (s : Scale) (r : ℕ) := s.gridSize r / r^s.e
abbrev needed (s : Scale) := 4000*s.dim^6

theorem same {v : s.Cell} (he : ∀ T ⊆ P, ∀ u ∈ H.indices T, (T,u) ≠ (P,v) →
    D.localMap T u x = D.localMap T u y) : SameEntries H.indices (maps D) P v x y := by
  have h (T) (ht : T ⊆ P) (u) (hu : u ∈ H.indices T) (hn : (T,u) ≠ (P,v)) :
      maps D T u x = maps D T u y := by simp only [maps,he T ht u hu hn]
  exact ⟨fun T ht u hu => h T ht.1 u hu (fun e => ht.2 (Prod.mk.inj e).1.ge),
    fun u hu hn => h P Subset.rfl u hu (fun e => hn (Prod.mk.inj e).2)⟩

/-- As in SixCycle/Lists, extend a list to all words by taking its common
value on the equivalence class. The paper only quantifies over the
permitted row families with the selected entry in their index set. -/
theorem imageBound (hf : ShortLists D) {j : ℕ} (hj : j ≤ s.cap) (v : s.Cell)
    (A : Finset (s.Word r)) (t : Finset s.Family) (ht : needed s ≤ t.card)
    (hc : ∀ P ∈ t, P ⊆ H.parts 0 ∧ P.card = j ∧ v ∈ H.indices P)
    (L : s.Family → s.Word r → Finset (s.Grid r))
    (hlen : ∀ P ∈ t, ∀ x ∈ A, (L P x).card ≤ limit s r)
    (hread : ∀ P ∈ t, ∀ x ∈ A, ∀ y ∈ A, SameEntries H.indices (maps D) P v x y → L P x = L P y)
    (hhit : ∀ P ∈ t, ∀ x ∈ A, maps D P v x ∈ L P x) :
    (A.image (restrictTo v)).card < bound s r := by
  let S (P : s.Family) (x : s.Word r) := A.filter fun y => P ∈ t ∧ SameEntries H.indices (maps D) P v x y
  let B (P : s.Family) (x : s.Word r) := (S P x).biUnion (L P)
  have hb (P) (x) : (B P x).card ≤ limit s r := by
    by_cases h : (S P x).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyA,hP,hxy⟩ := mem_filter.mp hy
      refine (card_le_card fun w hw => ?_).trans (hlen P hP y hyA)
      obtain ⟨z,hz,hwz⟩ := mem_biUnion.mp hw
      obtain ⟨hzA,_,hxz⟩ := mem_filter.mp hz
      rwa [hread P hP y hyA z hzA (hxy.symm.trans hxz)]
    simp [B,not_nonempty_iff_eq_empty.mp h]
  have hr (P) (x y) (h : SameEntries H.indices (maps D) P v x y) : B P x = B P y := by
    have e : S P x = S P y := filter_congr fun z _ =>
      ⟨fun hz => ⟨hz.1,h.symm.trans hz.2⟩,fun hz => ⟨hz.1,h.trans hz.2⟩⟩
    unfold B
    rw [e]
  have hl := hf v j hj B (fun P _ x => hb P x) (fun P _ x y h => hr P x y (same h))
  refine lt_of_le_of_lt (card_le_card (image_mono (restrictTo v) ?_)) hl
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,ht.trans (card_le_card ?_)⟩
  intro P hP
  obtain ⟨hp,hj',hv⟩ := hc P hP
  have h : usable H P v := ⟨hp,hj'.trans_le hj,hv⟩
  have ha := hhit P hP x hx
  rw [maps,ite_eq_left h] at ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hp,hj',hv⟩,
    mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,hP,SameEntries.refl _⟩,ha⟩⟩

end SixVertexEH.WordDegree
end
end

-- Source VHits.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

abbrev small (H : Hierarchy s) (F : s.Cell) :=
  smallLabels (parts H) s.height s.width (decode H) F

theorem fixed (hf : ShortLists D) {j : ℕ} (hj : j ≤ s.cap) (Z v : s.Cell)
    (t : Finset s.Family) (ht : needed s ≤ t.card)
    (h : ∀ P ∈ t, P ⊆ H.parts 0 ∧ P.card = j ∧
      ∃ L, cover L ⊆ Z ∧ FixedHit (maps D) H.indices (limit s r) W P L v) (x : s.Word r) :
    ((fiber W Z x).image (restrictTo v)).card < bound s r := by
  unfold FixedHit at h
  choose! hsub hcard L hL hmem S hlen hread hhit using h
  refine imageBound hf hj v _ t ht (fun P hp => ⟨hsub P hp,hcard P hp,
    (mem_sdiff.mp (hmem P hp)).1⟩) S (fun P hP y hy => hlen P hP y (mem_fiber.mp hy).1)
    (fun P hP y hy z hz => ?_) fun P hP y hy => hhit P hP y (mem_fiber.mp hy).1
  obtain ⟨hyW,hy⟩ := mem_fiber.mp hy
  obtain ⟨hzW,hz⟩ := mem_fiber.mp hz
  exact hread P hP y hyW z hzW
    (restrictTo_eq.mp (restrictTo_mono (hL P hP) (hy.trans hz.symm)))

theorem hits (hd : ShortLists D) (F : s.Cell) (hW : W.Nonempty)
    (hU : ∀ P L, (P,L) ∈ small H F → (H.indices P \ L).card ≤ s.dim+1)
    (hfew : ∀ P L, (P,L) ∈ small H F → FewValues (maps D) H.indices (limit s r) W P L) :
    ∃ Y ⊆ W, Y.Nonempty ∧ W.card ≤ (s.dim+1)^(small H F).card * Y.card ∧
    ∃ target : s.Family → s.Family → s.Cell,
      (∀ P L, (P,L) ∈ small H F → target P L ∈ H.indices P \ L) ∧
      HitBound (bound s r) (needed s) s.cap Y (small H F) target := by
  obtain ⟨Y,hsub,hne,hcard,target,h⟩ :=
    HitLists.exists_fixedHit (small H F) hW hU fun P L ha => (hfew P L ha).hitLists
  refine ⟨Y,hsub,hne,hcard,target,fun P L ha => (h P L ha).1,?_⟩
  intro j hj Z v t ht hv x _
  refine fixed hd hj Z v t ht (fun P hP => ?_) x
  obtain ⟨hs,L,ha,hZ,rfl⟩ := hv P hP
  exact ⟨(mem_smallLabels.mp ha).1.isRowSet.1,hs,L,hZ,h P L ha⟩

end SixVertexEH.WordDegree
end
end

-- Source VCommon.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

/-- The deletion and common hit argument of Section 20, using the local
admissible labels and the manuscript version of ShortLists. -/
theorem common (hs : s.Valid) (hh : H.Valid) (hd : D.Valid) (hl : ShortLists D)
    (hr : 1 < r) (hu : (3*s.dim)^(s.expn*s.dim) ≤ r)
    (hbig : hitLoss s.dim ≤ Fintype.card (Fin (s.letters r))) {F : s.Cell}
    (hc : SpreadWords W X (H.parts 0) F s.power s.width)
    [DecidableRel (data hh hd).graph.Adj]
    (hdeg : ∀ x ∈ W, (Fintype.card (Fin (s.letters r)) ^ s.width) ^ (3*s.height) *
      (W.filter ((data hh hd).graph.Adj x)).card < W.card) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card ≤ Fintype.card (Fin (s.letters r))*Y.card ∧
    ∃ target : s.Family → s.Family → s.Cell,
      (∀ P L, (P,L) ∈ small H F → target P L ∈ H.indices P \ L) ∧
      HitBound (bound s r) (needed s) s.cap Y (small H F) target := by
  let G := data hh hd
  let p := params hs
  have hh4 : 4 ≤ G.h :=
    (show 4 ≤ (100:ℕ) by decide).trans (Nat.le_self_pow (Nat.succ_ne_zero s.levels) _)
  have hD : (s.dim + 1) * 2 ^ s.cap ≤ s.dim ^ 4 :=
    ((Nat.le_succ _).trans p.uniform_width).trans
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (dimPos s) (by decide)))
  have hN : Fintype.card (Fin (s.letters r)) = (r^s.expn)^s.dim^4 := Fintype.card_fin _
  obtain ⟨Y,hsub,hne,hhalf,hno⟩ := G.exists_subset_no_edge hN (Nat.zero_lt_of_lt hr)
    ((two_mul_pairs_le_hitLoss (dimPos s)).trans hbig) hD p.B_pos hh4 hc.nonempty hc.subset
    hc.fixed hc.retained hdeg
  have hrows (P L) (hv : (P,L) ∈ small H F) : P ≠ H.parts 0 := by
    intro eq
    have hlt := (capOf (admissible.mpr (mem_smallLabels.mp hv).1).1).trans_lt hs.2.2.2.1
    rw [eq,H.counts 0 (Nat.zero_le _)] at hlt
    simp [Scale.count] at hlt
  obtain ⟨Z,hZ,hZne,hcard,htarget⟩ := hits hl F hne
    (fun P L ha => (card_le_card sdiff_subset).trans
      ((G.parts.card_indices_le (mem_smallLabels.mp ha).1.isRowSet.2.2.1).trans
        (Nat.add_le_add_right G.card_le 1)))
    fun P L ha => fewValues hh hd hr hu (mem_smallLabels.mp ha).1 (hrows P L ha)
      ((by decide : 2 ≤ 100).trans p.d_ge) (hno P L ha)
  refine ⟨Z,hZ.trans hsub,hZne,?_,htarget⟩
  calc
    _ ≤ 2 * ((s.dim + 1) ^ (small H F).card * Z.card) :=
      hhalf.trans (Nat.mul_le_mul_left _ hcard)
    _ ≤ hitLoss s.dim * Z.card := by
      rw [← Nat.mul_assoc,hitLoss]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (card_pairs_le G.card_le _)))
    _ ≤ _ := Nat.mul_le_mul_right _ hbig

end SixVertexEH.WordDegree
end
end

-- Source VRec.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

theorem ofRecovery (hr : Recovery H) : Rec H := by
  intro i hi P hp a
  let A := a.active.image Subtype.val
  have ha : A ⊆ H.parts i := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact w.property
  let J := Fin (2*s.rows^2)
  let I := A ×ˢ (univ : Finset J)
  let extend (f : ↥(H.parts i) → J → s.Cell) (p : s.Cell × J) :=
    if h : p.1 ∈ H.parts i then f ⟨p.1,h⟩ p.2 else ∅
  have eq (f) (u : ↥(H.parts i)) (j : J) : extend f (u.val,j) = f u j := by
    simp only [extend,dite_eq_left u.property]
  have hv (j) (hj : j ∈ I) :
      extend a.spare j ∈ H.childrenIn i j.1 a.base ∧ ¬extend a.spare j ⊆ extend a.without j := by
    obtain ⟨u,j⟩ := j
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_product.mp hj).1
    rw [eq,eq]
    obtain ⟨hm,hn⟩ := mem_filter.mp (a.spare_mem _ hv j)
    exact ⟨mem_filter.mpr ⟨hm,hn,a.spare_subset_base _ hv j⟩,a.not_subset_without _ hv j⟩
  have hz (j) (hj : j ∈ I) (k) (hk : k ∈ I) (hne : j ≠ k) :
      extend a.spare j ⊆ extend a.without k := by
    obtain ⟨u,j⟩ := j
    obtain ⟨v,k⟩ := k
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_product.mp hj).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_product.mp hk).1
    rw [eq,eq]
    exact a.subset_without _ hu _ _ hv _ (fun h => hne (congrArg
      (fun p : ↥(H.parts i) × J => (p.1.val,p.2)) h))
  obtain ⟨U,hU,hu⟩ := hr i hi P (family_mem.mp hp) a.base A ha
    (extend a.spare) (extend a.without) hv hz
  let σ (u : ↥(H.parts i)) := univ.filter fun j : J => (u.val,j) ∈ U
  have he : a.meet σ = a.base.filter (fun x => ∀ j ∈ U, x ∈ extend a.without j) := by
    ext x
    rw [OmitData.mem_meet,mem_filter]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro h ⟨u,j⟩ hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_product.mp (hU hj)).1
      rw [eq]
      exact h _ (OmitData.mem_chosen.mpr ⟨v,hv,j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
    intro h Z hZ
    obtain ⟨u,_,j,hj,rfl⟩ := OmitData.mem_chosen.mp hZ
    rw [← eq a.without u j]
    exact h _ (mem_filter.mp hj).2
  refine ⟨σ,?_⟩
  intro u hm
  have h := hu u.val (mem_image.mpr ⟨u,hm,rfl⟩)
  rw [children] at h
  rw [he]
  exact h

end SixVertexEH.WordDegree
end
end

-- Source VDegree.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.WordDegree
open PaperWords Choices
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r} {X W : Finset (s.Word r)}

theorem high (hs : s.Valid) (hh : H.Valid) (hd : D.Valid) (hl : ShortLists D) (hR : Recovery H)
    (hr : 1 < r) (hu : (3*s.dim)^(s.expn*s.dim) ≤ r)
    (hbig : hitLoss s.dim ≤ Fintype.card (Fin (s.letters r)))
    (hw : s.fill r ^ (s.rows - 2*s.power) ≤ W.card) :
    ∃ x ∈ W, W.card ≤ s.fill r ^ (3*s.height) * degIn (data hh hd).graph x W := by
  let p := params hs
  let T := parts H
  have hq : 1 < s.gridSize r := Nat.one_lt_pow (expPos s).ne' hr
  have hα : 1 < Fintype.card (Fin (s.letters r)) := by
    rw [Fintype.card_fin]
    exact Nat.one_lt_pow (Nat.pow_pos (dimPos s)).ne' hq
  have hb : 0 < bound s r := Nat.pow_pos (lt_trans (by decide) hq)
  have hlog : Real.logb (Fintype.card (Fin (s.letters r))) (bound s r) < 1/(s.dim:ℝ)^2 := by
    rw [Fintype.card_fin]
    exact logb_listBound_lt (dimPos s) hq
  have hsize : Fintype.card (Fin (s.letters r)) ^
      (Fintype.card (Fin s.dim) - 2*s.power*s.width) ≤ W.card := by
    rw [Fintype.card_fin,(equalParts_rows p T).size]
    change s.letters r ^ (s.rows*s.width - 2*s.power*s.width) ≤ W.card
    rw [← Nat.sub_mul,Nat.mul_comm, Nat.pow_mul]
    exact hw
  obtain ⟨W₀,F,hspread⟩ := exists_spreadWords (equalParts_rows p T) p.a_pos hα hsize
  by_contra! hdeg
  have hdeg' (x) (hx : x ∈ W) :
      (Fintype.card (Fin (s.letters r)) ^ s.width) ^ (3*s.height) *
        (W.filter ((data hh hd).graph.Adj x)).card < W.card := by
    rw [Fintype.card_fin]
    exact hdeg x hx
  obtain ⟨Y,hsub,hY,hloss,target,htarget,hhit⟩ := common hs hh hd hl hr hu hbig hspread hdeg'
  exact not_hitBound p T (decode H) (ofRecovery hR) hα hb hlog hspread hsize
    hY hsub hloss htarget hhit

end SixVertexEH.WordDegree
end
end

-- Source VDegreeEnd.lean
section
noncomputable section
open Filter SimpleGraph
open scoped Classical
namespace SixVertexEH
open PaperWords WordDegree

/-- Lemma 20.1. The maximum-degree estimate on every sufficiently large W,
without requiring W to lie in a fixed-distance class. -/
theorem lem_20_1 (s : Scale) (H : Hierarchy s)
    (hyp : s.Valid ∧
      H.Valid ∧
      Recovery H) :
    ∀ᶠ r : ℕ in atTop, ∀ D : WordData s H r, D.Valid → ShortLists D →
    ∀ F : SimpleGraph (s.Word r), D.Realizes F →
    ∀ W : Finset (s.Word r), s.fill r ^ (s.rows - 2 * s.power) ≤ W.card →
    ∃ v ∈ W, sz W / (s.fill r : ℝ) ^ (3 * s.height) ≤ (degIn F v W : ℝ) := by

  obtain ⟨hs,hh,hR⟩ := hyp
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop ((3*s.dim)^(s.expn*s.dim)),
    eventually_ge_atTop (SixCycle.hitLoss s.dim)] with r hr hu hb D hd hl F hF W hw
  have hg : F = (data hh hd).graph := by
    ext x y
    rw [hF x y]
    exact exists_congr fun P => exists_congr fun L => (edgeEq hh hd).symm
  subst F
  have hq : 1 < s.gridSize r := Nat.one_lt_pow (expPos s).ne' hr
  have hN : SixCycle.hitLoss s.dim ≤ Fintype.card (Fin (s.letters r)) := by
    rw [Fintype.card_fin]
    exact hb.trans ((Nat.le_self_pow (expPos s).ne' r).trans
      (Nat.le_self_pow (Nat.pow_pos (dimPos s)).ne' (s.gridSize r)))
  obtain ⟨v,hv,h⟩ := high hs hh hd hl hR hr hu hN hw
  have hpos : 0 < s.fill r := Nat.pow_pos (Nat.pow_pos (Nat.zero_lt_of_lt hq))
  refine ⟨v,hv,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  unfold sz
  exact_mod_cast h

end SixVertexEH
end
end
