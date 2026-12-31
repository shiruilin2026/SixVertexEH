import Proof12

-- Source FComponents.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

/-- Every two-edge path with three distinct labels closes to a triangle. -/
structure Closing (G : SimpleGraph V) (p : V → I) : Prop where
  apart : ∀ ⦃x y⦄, G.Adj x y → p x ≠ p y
  close : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → p x ≠ p z → G.Adj x z

namespace Closing
variable {p : V → I} (h : Closing G p)
include h

/-- A component with no triangle alternates between the labels of
the ends of any one of its edges, TeX 2606–2610. -/
theorem two (hab : G.Adj a b)
    (hn : ∀ x y z, G.Reachable a x → G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (hr : G.Reachable a t) : p t = p a ∨ p t = p b := by
  have aux (u : V) (hu : G.Reachable a u) :
      ∃ v, G.Adj u v ∧ ((p u = p a ∧ p v = p b) ∨ (p u = p b ∧ p v = p a)) := by
    rw [reachable_iff_reflTransGen] at hu
    induction hu with
    | refl => exact ⟨b,hab,.inl ⟨rfl,rfl⟩⟩
    | @tail u v hru huv ih =>
      obtain ⟨w,huw,hw⟩ := ih
      have he : p w = p v := by
        by_contra hne
        exact hn w u v (((reachable_iff_reflTransGen _ _).mpr hru).trans huw.reachable)
          huw.symm huv (h.close huw.symm huv hne)
      refine ⟨u,huv.symm,?_⟩
      rcases hw with hw|hw
      · exact .inr ⟨he.symm.trans hw.2,hw.1⟩
      exact .inl ⟨he.symm.trans hw.2,hw.1⟩
  obtain ⟨_,_,hv⟩ := aux t hr
  exact hv.imp And.left And.left

theorem triangle (hxy : G.Reachable x y) (hxz : G.Reachable x z)
    (h₁ : p x ≠ p y) (h₂ : p x ≠ p z) (h₃ : p y ≠ p z) :
    ∃ a b c, G.Reachable x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  by_contra! hn
  have edge : ∃ v, G.Adj x v := by
    by_contra! he
    have eq (u : V) (hu : G.Reachable x u) : x = u := by
      rw [reachable_iff_reflTransGen] at hu
      induction hu with
      | refl => rfl
      | @tail u v _ huv ih => exact (he v (ih.symm ▸ huv)).elim
    exact h₁ (congrArg p (eq y hxy))
  obtain ⟨v,hv⟩ := edge
  exact h₃ (((h.two hv hn hxy).resolve_left h₁.symm).trans
    ((h.two hv hn hxz).resolve_left h₂.symm).symm)

/-- Grow the triangle along a path. A third triangle vertex handles
the case when the previous vertex has the desired label. -/
theorem grow (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hr : G.Reachable a t) :
    (p t ≠ p a → G.Adj t a) ∧ (p t ≠ p b → G.Adj t b) ∧ (p t ≠ p c → G.Adj t c) := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨fun h => (h rfl).elim,fun _ => hab,fun _ => hac⟩
  | @tail u v _ huv ih =>
    have aux (x y z) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
        (hu : p u ≠ p x → G.Adj u x) (hy : p u ≠ p y → G.Adj u y)
        (hz : p u ≠ p z → G.Adj u z) (hv : p v ≠ p x) : G.Adj v x := by
      by_cases hn : p u = p x
      swap
      · exact h.close huv.symm (hu hn) hv
      by_cases he : p v = p y
      · have hvz : p v ≠ p z := he.symm ▸ h.apart hyz
        exact h.close (h.close huv.symm (hz (hn.symm ▸ h.apart hxz)) hvz) hxz.symm hv
      exact h.close (h.close huv.symm (hy (hn.symm ▸ h.apart hxy)) he) hxy.symm hv
    exact ⟨aux a b c hab hac hbc ih.1 ih.2.1 ih.2.2,
      aux b a c hab.symm hbc hac ih.2.1 ih.1 ih.2.2,
      aux c a b hac.symm hbc.symm hab ih.2.2 ih.1 ih.2.1⟩

theorem complete (hxy : G.Reachable x y) (hxz : G.Reachable x z)
    (h₁ : p x ≠ p y) (h₂ : p x ≠ p z) (h₃ : p y ≠ p z) : G.Adj x y := by
  obtain ⟨a,b,c,hxa,hab,hbc,hac⟩ := h.triangle hxy hxz h₁ h₂ h₃
  have hx := h.grow hab hbc hac hxa.symm
  have hy := h.grow hab hbc hac (hxa.symm.trans hxy)
  have ha := h.apart hab
  have hb := h.apart hbc
  have hc := h.apart hac
  have hh : (p x ≠ p a ∧ p y ≠ p a) ∨ (p x ≠ p b ∧ p y ≠ p b) ∨ (p x ≠ p c ∧ p y ≠ p c) := by
    grind
  rcases hh with hh|hh|hh
  · exact h.close (hx.1 hh.1) (hy.1 hh.2).symm h₁
  · exact h.close (hx.2.1 hh.1) (hy.2.1 hh.2).symm h₁
  exact h.close (hx.2.2 hh.1) (hy.2.2 hh.2).symm h₁

end Closing
end SixVertexEH.FHouse
end
end

-- Source FCells.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {L : Type} {g : I → V → L} {s : ℝ}

/-- The graph of tooth edges, with unused vertices isolated. -/
def between (J : SimpleGraph V) (B : I → Finset V) : SimpleGraph (I × V) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ∈ B x.1 ∧ y.2 ∈ B y.1 ∧ J.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Kit.closing (h : Kit J B e r) (hc : Pairwise fun i j => J.Adj (e i) (e j)) :
    Closing (between J B) Prod.fst := by
  refine ⟨fun _ _ he => he.1,?_⟩
  intro x y z hxy hyz hxz
  exact ⟨hxz,hxy.2.1,hyz.2.2.1,h.third (hc hxy.1.symm) hyz.1 hxz
    hxy.2.2.1 hxy.2.1 hyz.2.2.1 hxy.2.2.2.symm hyz.2.2.2⟩

/-- The component label of (i,x) in the trimmed family. -/
def label (J : SimpleGraph V) (B : I → Finset V) (i : I) (x : V) :=
  (between J B).connectedComponentMk (i,x)

def cell (B : I → Finset V) (g : I → V → L) (i : I) (c : L) :=
  (B i).filter (fun x => g i x = c)

theorem labelEq (hij : i ≠ j) (hx : x ∈ B i) (hy : y ∈ B j) (he : J.Adj x y) :
    label J B i x = label J B j y :=
  ConnectedComponent.sound (G:=between J B) (Adj.reachable (show (between J B).Adj (i,x) (j,y)
    from ⟨hij,hx,hy,he⟩))

theorem cellComplete (h : Closing (between J B) Prod.fst) (c : (between J B).ConnectedComponent)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hz : (cell B (label J B) k c).Nonempty) :
    CompleteTo J (cell B (label J B) i c) (cell B (label J B) j c) := by
  intro x hx y hy
  obtain ⟨z,hz⟩ := hz
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hz' := (Finset.mem_filter.mp hz).2
  exact (h.complete (x:=(i,x)) (y:=(j,y)) (z:=(k,z))
    (ConnectedComponent.exact (hx'.trans hy'.symm))
    (ConnectedComponent.exact (hx'.trans hz'.symm)) hij hik hjk).2.2.2

variable [Fintype V]
theorem bigCell (h : Closing (between J B) Prod.fst)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (c : (between J B).ConnectedComponent) (hs : 0 < s)
    (S : Finset I) (hn : 3 ≤ S.card)
    (hu : ∀ i ∈ S, s ≤ sz (cell B (label J B) i c)) :
    PureBlockade J Finset.univ S.card s := by
  apply pureOn S (fun i => cell B (label J B) i c) hs hu
  · exact fun _ _ _ _ hn => (hd hn).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  intro i hi j hj hij
  have hl : 0 < ((S.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),Finset.card_erase_of_mem hi]
    omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hl
  obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
  exact .inl (cellComplete h c hij hki.symm hkj.symm (Count.nonempty (hs.trans_le (hu k hk))))

end SixVertexEH.FHouse
end
end

-- Source FVariance.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.FHouse
variable {I V L : Type} [Fintype I] [Nonempty I] [Fintype L]
  {B : I → Finset V} {g : I → V → L} {S : Finset I} {m W s : ℝ}

/-- Centered indicator for receiving a component. -/
def fluct (i u : I) : ℝ := (if u = i then 1 else 0) - 1/Fintype.card I

omit [Nonempty I] in
theorem oneProb (i : I) : (𝔼 u : I, if u = i then (1:ℝ) else 0) = 1/Fintype.card I := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem centered (i : I) : (𝔼 u : I, fluct i u) = 0 := by
  unfold fluct
  rw [Finset.expect_sub_distrib,oneProb,Fintype.expect_const,sub_self]

theorem secondMoment (i : I) :
    (𝔼 u : I, fluct i u * fluct i u) ≤ 1/Fintype.card I := by
  let p : ℝ := 1/Fintype.card I
  have he (u : I) : fluct i u * fluct i u =
      ((if u = i then (1:ℝ) else 0) - 2*p*fluct i u) - p^2 := by
    unfold fluct p
    split <;> ring
  simp only [he,Finset.expect_sub_distrib,← Finset.mul_expect,oneProb,centered,
    mul_zero,sub_zero,Fintype.expect_const]
  exact sub_le_self _ (sq_nonneg _)

theorem covariance (i : I) (a b : L) :
    (𝔼 f : L → I, fluct i (f a) * fluct i (f b)) ≤
      if b = a then 1/(Fintype.card I:ℝ) else 0 := by
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl,Uniform.single (A:=fun _ : L => I) a (fun u => fluct i u * fluct i u)]
    exact secondMoment i
  rw [ite_eq_right h,Uniform.pair (A:=fun _ : L => I) (Ne.symm h) (fun u v => fluct i u * fluct i v)]
  simp only [← Finset.mul_expect,centered,mul_zero,Fintype.expect_const,le_refl]

def kept (B : I → Finset V) (g : I → V → L) (f : L → I) (i : I) :=
  (B i).filter fun x => f (g i x) = i

omit [Nonempty I] [Fintype L] in
theorem deviation (B : I → Finset V) (g : I → V → L) (f : L → I) (i : I) :
    sz (kept B g f i) - sz (B i)/Fintype.card I = ∑ x ∈ B i, fluct i (f (g i x)) := by
  simp only [fluct,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  simp [sz,kept,div_eq_mul_inv]

/-- TeX 2624–2633. Sum over ordered pairs of vertices. Distinct
component labels have zero covariance. -/
theorem variance (i : I) (hw : sz (B i) = W) (hm : (Fintype.card I:ℝ) = m)
    (hs : ∀ c, sz (cell B g i c) < W/(16*m)) :
    (𝔼 f : L → I, (sz (kept B g f i) - W/m)^2) ≤ (W/m)^2 / 16 := by
  have hp : 0 < m := hm ▸ (by positivity : 0 < (Fintype.card I:ℝ))
  have row (x : V) : (∑ y ∈ B i, 𝔼 f : L → I,
      fluct i (f (g i x)) * fluct i (f (g i y))) ≤ W/(16*m)*(1/m) := by
    refine (Finset.sum_le_sum fun y _ => covariance i (g i x) (g i y)).trans ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hm]
    exact mul_le_mul_of_nonneg_right (hs _).le (by positivity)
  have diff (f : L → I) : sz (kept B g f i) - W/m = ∑ x ∈ B i, fluct i (f (g i x)) := by
    rw [← hw,← hm,deviation]
  simp only [diff,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun x _ => row x).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← show sz (B i) = ((B i).card:ℝ) from rfl,hw]
  field_simp

end SixVertexEH.FHouse
end
end

-- Source FAssign.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.FHouse
variable {I V L : Type} [Fintype I] [Nonempty I] [Fintype L]
  {B : I → Finset V} {g : I → V → L} {S : Finset I} {m W s : ℝ}

/-- Chebyshev at half the mean, written pointwise before taking expectations. -/
theorem tailSmall (i : I) (hw : sz (B i) = W) (hw' : 0 < W)
    (hm : (Fintype.card I:ℝ) = m) (hs : ∀ c, sz (cell B g i c) < W/(16*m)) :
    (𝔼 f : L → I, if sz (kept B g f i) < W/(2*m) then (1:ℝ) else 0) ≤ 1/4 := by
  have hp : 0 < m := hm ▸ (by positivity : 0 < (Fintype.card I:ℝ))
  have h0 : 0 < W/m := by positivity
  have h (f : L → I) :
      (if sz (kept B g f i) < W/(2*m) then (1:ℝ) else 0) * ((W/m)^2/4)
        ≤ (sz (kept B g f i) - W/m)^2 := by
    split
    next h =>
      have hh : W/(2*m) = W/m/2 := by ring
      rw [hh] at h
      nlinarith [sq_nonneg (W/m/2 - sz (kept B g f i))]
    next => rw [zero_mul];exact sq_nonneg _
  have hu := (Finset.expect_le_expect (s:=Finset.univ) (fun f _ => h f)).trans (variance i hw hm hs)
  rw [← Finset.expect_mul] at hu
  exact le_of_mul_le_mul_right (hu.trans_eq (by ring)) (by positivity : 0 < (W/m)^2/4)

/-- An assignment with at least three quarters of the small teeth good. -/
theorem assignment (hw : ∀ i, sz (B i) = W) (hw' : 0 < W) (hm : (Fintype.card I:ℝ) = m)
    (hs : ∀ i ∈ S, ∀ c, sz (cell B g i c) < W/(16*m)) :
    ∃ f : L → I, ∃ U ⊆ S, 3*sz S/4 ≤ sz U ∧
      ∀ i ∈ U, W/(2*m) ≤ sz (kept B g f i) := by
  let bad (f : L → I) (i : I) := sz (kept B g f i) < W/(2*m)
  let lost (f : L → I) := S.filter (bad f)
  have he (f : L → I) : sz (lost f) = ∑ i ∈ S, if bad f i then (1:ℝ) else 0 := by
    simp [sz,lost]
  have hav : (𝔼 f : L → I, sz (lost f)) ≤ sz S/4 := by
    simp only [he,Finset.expect_sum_comm]
    refine (Finset.sum_le_sum fun i hi => tailSmall i (hw i) hw' hm (hs i hi)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,sz];ring
  obtain ⟨f,_,hf⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hav
  have hl : lost f ⊆ S := Finset.filter_subset ..
  refine ⟨f,S \ lost f,Finset.sdiff_subset,by rw [Count.sub hl];linarith,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))

end SixVertexEH.FHouse
end
end

-- Source FFibers.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {L : Type} {S : Finset I} {p q : ℝ}

theorem splitFibers [DecidableEq L] (g : I → L) (hp : 0 < p) (hq : 0 < q) (hs : p*q ≤ sz S) :
    (∃ U ⊆ S, p ≤ sz U ∧ ∀ i ∈ U, ∀ j ∈ U, g i = g j) ∨
    ∃ U ⊆ S, q ≤ sz U ∧ Set.InjOn g (U:Set I) := by
  have hn := Count.nonempty ((mul_pos hp hq).trans_le hs)
  by_cases h : q ≤ sz (S.image g)
  · obtain ⟨U,hu,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (f:=g) (S:Set I) (S.image g) (fun _ h => Finset.mem_image.mp h)
    rw [← he,sz,Finset.card_image_of_injOn hi] at h
    exact .inr ⟨U,hu,h,hi⟩
  obtain ⟨U,hu,hc,he⟩ := largest g (S.image g) hn (fun _ hx => Finset.mem_image_of_mem g hx)
    (le_refl _)
  refine .inl ⟨U,hu,?_,he⟩
  have h₁ : sz S ≤ sz (S.image g) * sz U := by unfold sz;exact_mod_cast hc
  rw [mul_comm p q] at hs
  exact le_of_mul_le_mul_left ((hs.trans h₁).trans
    (mul_le_mul_of_nonneg_right (le_of_not_ge h) (Count.nn U))) hq

theorem twoComponents [Fintype V] (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (f : I → (between J B).ConnectedComponent)
    (hi : Set.InjOn f (S:Set I)) (hw : 0 < w)
    (hs : ∀ i ∈ S, w ≤ sz (cell B (label J B) i (f i))) :
    PureBlockade J Finset.univ S.card w := by
  apply pureOn S (fun i => cell B (label J B) i (f i)) hw hs
  · exact fun _ _ _ _ hn => (hd hn).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  intro i h₁ j h₂ hij
  right
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  exact hij (hi h₁ h₂ (hx'.symm.trans ((labelEq hij hx hy he).trans hy')))

theorem assignedBlocks [Fintype V] (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (f : (between J B).ConnectedComponent → I)
    (hw : 0 < w) (hs : ∀ i ∈ S, w ≤ sz (kept B (label J B) f i)) :
    PureBlockade J Finset.univ S.card w := by
  apply pureOn S (kept B (label J B) f) hw hs
  · exact fun _ _ _ _ hn => (hd hn).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  intro i _ j _ hij
  right
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  exact hij (hx'.symm.trans ((congrArg f (labelEq hij hx hy he)).trans hy'))

end SixVertexEH.FHouse
end
end

-- Source FMany.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable [Fintype V] [Fintype I] {m W : ℝ}

/-- The three component alternatives in the proof of Lemma 10.2,
TeX 2616–2638. -/
theorem many (h : Closing (between J B) Prod.fst)
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hw : ∀ i, sz (B i) = W)
    (hw' : 0 < W) (hm : (Fintype.card I:ℝ) = m) (hm' : 9 ≤ m) :
    ∃ k : ℕ, Real.sqrt m/2 ≤ (k:ℝ) ∧ k ≤ Fintype.card I ∧
      PureBlockade J Finset.univ k (W/(16*m)) := by
  let g := label J B
  let _ := Fintype.ofFinite (between J B).ConnectedComponent
  have hp : 0 < m := by linarith
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hm.symm ▸ hp : 0 < (Fintype.card I:ℝ)))
  let d := W/(16*m)
  have hdp : 0 < d := by unfold d; positivity
  have hs : 3 ≤ Real.sqrt m := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  let U := Finset.univ.filter (fun i => ∃ c, d ≤ sz (cell B g i c))
  by_cases hu : m/2 ≤ sz U
  · have hex (i) (hi : i ∈ U) : ∃ c, d ≤ sz (cell B g i c) := (Finset.mem_filter.mp hi).2
    have : Nonempty (between J B).ConnectedComponent := by
      obtain ⟨i,hi⟩ := Count.nonempty ((by positivity : 0 < m/2).trans_le hu)
      obtain ⟨c,_⟩ := hex i hi
      exact ⟨c⟩
    choose! f hf using hex
    have hl : Real.sqrt m * (Real.sqrt m/2) ≤ sz U := by
      rw [← mul_div_assoc,Real.mul_self_sqrt hp.le]
      exact hu
    rcases splitFibers f (by linarith) (by linarith) hl with ⟨S,ha,hb,he⟩|⟨S,ha,hb,he⟩
    · have hn : 3 ≤ S.card := by
        have he' : (3:ℝ) ≤ S.card := hs.trans hb
        exact_mod_cast he'
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      refine ⟨S.card,by change _ ≤ sz S;linarith,Finset.card_le_univ S,
        bigCell h hd (f i) hdp S hn ?_⟩
      intro j hj
      rw [he i hi j hj]
      exact hf j (ha hj)
    exact ⟨S.card,hb,Finset.card_le_univ S,twoComponents hd f he hdp (fun i hi => hf i (ha hi))⟩
  let A := Finset.univ \ U
  have ha : m/2 ≤ sz A := by
    unfold A
    rw [Count.sub (Finset.subset_univ _),Count.univ,hm]
    linarith
  have small (i) (hi : i ∈ A) (c) : sz (cell B g i c) < W/(16*m) :=
    lt_of_not_ge (fun he => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,he⟩))
  obtain ⟨f,S,_,hS,hf⟩ := assignment hw hw' hm small
  have hk : Real.sqrt m / 2 ≤ sz S := by
    nlinarith [Real.sq_sqrt hp.le]
  have hd' : d ≤ W/(2*m) := div_le_div_of_nonneg_left hw'.le (by positivity) (by linarith)
  exact ⟨S.card,hk,Finset.card_le_univ S,assignedBlocks hd f hdp (fun i hi => hd'.trans (hf i hi))⟩

end SixVertexEH.FHouse
end
end

-- Source FHandle.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {S : Finset I} {u₀ : ℝ}

def closed (J : SimpleGraph V) (e : I → V) (S : Finset I) (i : I) :=
  S.filter (fun j => i = j ∨ J.Adj (e i) (e j))

def separated (J : SimpleGraph V) (B : I → Finset V) (e : I → V) (S : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, J.Adj (e i) (e j) → Anticomplete J (B i) (B j)

namespace Kit
variable (h : Kit J B e r)
include h

/-- In a neighborhood of a handle, a third handle that distinguishes two
adjacent representatives forces their teeth to be anticomplete. -/
theorem dominated (hs : ∀ i ∈ S, J.Adj (e l) (e i))
    (hi : i ∈ S) (hj : j ∈ S) (he : J.Adj (e i) (e j))
    (hx : x ∈ B i) (hy : y ∈ B j) (hxy : J.Adj x y) :
    closed J e S i ⊆ closed J e S j := by
  intro k hk
  obtain ⟨hk,hh⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hk,?_⟩
  rcases hh with rfl|hh
  · exact .inr he.symm
  by_contra! hn
  exact h.diamond (hs _ hi).symm he hh (hs _ hj) (hs _ hk) hn.1 hn.2 x hx y hy hxy

theorem high (hs : ∀ i ∈ S, J.Adj (e l) (e i)) (hu : 0 < u₀) (hs' : u₀^2 ≤ sz S) :
    (∃ A : Finset I, u₀ ≤ sz A ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → J.Adj (e i) (e j)) ∨
    ∃ A : Finset I, u₀ ≤ sz A ∧ separated J B e A := by
  rw [sq] at hs'
  rcases splitFibers (closed J e S) hu hu hs' with ⟨A,ha,hA,he⟩|⟨A,ha,hA,he⟩
  · refine .inl ⟨A,hA,?_⟩
    intro i hi j hj hn
    have hh : j ∈ closed J e S j := Finset.mem_filter.mpr ⟨ha hj,.inl rfl⟩
    rw [← he i hi j hj] at hh
    exact (Finset.mem_filter.mp hh).2.resolve_left hn
  refine .inr ⟨A,hA,?_⟩
  intro i hi j hj hit x hx y hy hxy
  have heq := Finset.Subset.antisymm
    (h.dominated hs (ha hi) (ha hj) hit hx hy hxy)
    (h.dominated hs (ha hj) (ha hi) hit.symm hy hx hxy.symm)
  exact hit.ne (congrArg e (he hi hj heq))

end Kit
end SixVertexEH.FHouse
end
end

-- Source FGreedy.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {S : Finset I} {u₀ : ℝ}

/-- Greedy independent handles in the small-degree case of TeX 2589–2590. -/
theorem greedy (h : ∀ i ∈ S, sz (closed J e S i) ≤ u₀) :
    ∃ A ⊆ S, sz S ≤ u₀ * sz A ∧ ∀ i ∈ A, ∀ j ∈ A, ¬J.Adj (e i) (e j) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · exact ⟨∅,Finset.empty_subset _,by simp [sz,hS],by simp⟩
    obtain ⟨i,hi⟩ := hS
    let D := closed J e S i
    have hd : D ⊆ S := Finset.filter_subset ..
    have h₁ : i ∈ D := Finset.mem_filter.mpr ⟨hi,.inl rfl⟩
    have hsub : S \ D ⊂ S := ⟨Finset.sdiff_subset,
      fun hh => (Finset.mem_sdiff.mp (hh hi)).2 h₁⟩
    obtain ⟨A,ha,hA,hn⟩ := ih _ hsub (fun _ hj =>
      (Count.mono (Finset.filter_subset_filter _ hsub.1)).trans (h _ (hsub.1 hj)))
    have he (j) (hj : j ∈ A) : i ≠ j ∧ ¬ J.Adj (e i) (e j) := by
      obtain ⟨hj,hd⟩ := Finset.mem_sdiff.mp (ha hj)
      exact not_or.mp (fun hh => hd (Finset.mem_filter.mpr ⟨hj,hh⟩))
    refine ⟨insert i A,Finset.insert_subset hi (ha.trans hsub.1),?_,?_⟩
    · have hi' : i ∉ A := fun hh => (he i hh).1 rfl
      have hi'' : sz (insert i A) = sz A + 1 := by simp [sz,hi']
      rw [hi'']
      rw [Count.sub hd] at hA
      have := h i hi
      unfold D at hA
      linarith
    intro j hj k hk
    rcases Finset.mem_insert.mp hj with rfl|hj' <;> rcases Finset.mem_insert.mp hk with rfl|hk'
    · exact J.loopless.irrefl _
    · exact (he _ hk').2
    · exact fun u => (he _ hj').2 u.symm
    exact hn _ hj' _ hk'

theorem Kit.chooseHandles [Fintype I] (h : Kit J B e r)
    (hu : 2 ≤ u₀) (hs : u₀^4 ≤ (Fintype.card I:ℝ)) :
    (∃ A : Finset I, u₀ ≤ sz A ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → J.Adj (e i) (e j)) ∨
    ∃ A : Finset I, u₀ ≤ sz A ∧ separated J B e A := by
  let N (i) := Finset.univ.filter fun j => J.Adj (e i) (e j)
  by_cases he : ∃ i, u₀^2 ≤ sz (N i)
  · obtain ⟨i,hi⟩ := he
    exact h.high (l:=i) (fun _ hj => (Finset.mem_filter.mp hj).2) (by linarith) hi
  push Not at he
  have hl (i) (_ : i ∈ (Finset.univ : Finset I)) :
      sz (closed J e Finset.univ i) ≤ u₀^2+1 := by
    have hsub : closed J e Finset.univ i ⊆ {i} ∪ N i := by
      intro j hj
      obtain ⟨hj,h₁⟩ := Finset.mem_filter.mp hj
      rcases h₁ with rfl|h₁
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h₁⟩)
    refine (Count.mono hsub).trans ((Count.unionBound ..).trans ?_)
    rw [show sz ({i} : Finset I) = 1 by simp [sz]]
    linarith [he i]
  obtain ⟨A,_,hA,hh⟩ := greedy hl
  refine .inr ⟨A,?_,fun _ hi _ hj he => (hh _ hi _ hj he).elim⟩
  rw [Count.univ] at hA
  have hp : 0 < u₀ := by linarith
  have hlo : (u₀^2+1)*u₀ ≤ u₀^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ u₀^3 by positivity),
      show u₀ ≤ u₀^3 by exact le_self_pow₀ (by linarith) (by decide)]
  exact le_of_mul_le_mul_left (hlo.trans (hs.trans hA)) (by positivity)

end SixVertexEH.FHouse
end
end

-- Source FClique.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

variable {T : ℕ} {Y : Fin T → Finset V} {p : Fin T → V} [Fintype V]

/-- Trim to W = ceil(w), and pass to the support of the clique. -/
theorem clique (hg : Avoids G graphF) (hw : 0 < w)
    (hb : RootedComb Gᶜ Finset.univ Y p r w) (S : Finset (Fin T))
    (hs : 9 ≤ sz S) (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Gᶜ.Adj (p i) (p j)) :
    ∃ k : ℕ, Real.sqrt (sz S)/2 ≤ (k:ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w/(16*T)) := by
  let W := ⌈w⌉₊
  let ι : S ↪ Fin T := ⟨Subtype.val,Subtype.val_injective⟩
  have hW : w ≤ (W:ℝ) := Nat.le_ceil _
  have trim (i : S) : ∃ U ⊆ Y (ι i), U.card = W :=
    Finset.exists_subset_card_eq (Nat.ceil_le.mpr (hb.1.1 _).2.2)
  choose U hu hu' using trim
  have hkit := (Kit.ofComb hg hb).narrow ι U hu
  have hcl := hkit.closing (fun i j hij => hc _ i.property _ j.property (ι.injective.ne hij))
  have hd : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => (hb.1.2 (ι.injective.ne hij)).mono (hu i) (hu j)
  have hm : (Fintype.card S:ℝ) = sz S := by rw [Fintype.card_coe];rfl
  obtain ⟨k,hk,hk',B,hB,hp⟩ := many hcl hd (W:=(W:ℝ))
    (fun i => by rw [sz,hu']) (hw.trans_le hW) hm hs
  have hst : S.card ≤ T := by simpa using Finset.card_le_univ S
  have hst' : sz S ≤ T := by unfold sz;exact_mod_cast hst
  have hpos : 0 < sz S := by linarith
  have hl : w/(16*T) ≤ (W:ℝ)/(16*sz S) :=
    (div_le_div_of_nonneg_left hw.le (show 0 < 16*sz S by positivity)
      (by linarith : 16*sz S ≤ 16*T)).trans (div_le_div_of_nonneg_right hW (by positivity))
  rw [Fintype.card_coe] at hk'
  exact ⟨k,hk,hk'.trans hst,B,⟨fun i => ⟨(hB.1 i).1,(hB.1 i).2.1,hl.trans (hB.1 i).2.2⟩,hB.2⟩,hp⟩

end SixVertexEH.FHouse
end
end

-- Source FScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.FHouse
variable {I V : Type} {G J : SimpleGraph V} {A D : Finset V} {X B C : I → Finset V}
  {e : I → V} {f : I → I → V → Bool} {w : ℝ} {i j k l : I} {a b c d r x y z t u v : V}

theorem scales {T : ℕ} (ht : ⌈(2:ℝ)^(40:ℕ)⌉₊ ≤ T) :
    9 ≤ (T:ℝ)^(1/4:ℝ) ∧ ((T:ℝ)^(1/4:ℝ))^4 ≤ (T:ℝ) ∧
    (T:ℝ)^(1/10:ℝ) ≤ Real.sqrt ((T:ℝ)^(1/4:ℝ)) / 2 := by
  have hh : (2:ℝ)^40 ≤ T := Nat.ceil_le.mp ht
  have ht₀ : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have ht₁ : 1 ≤ (T:ℝ) := le_trans (by norm_num) hh
  have h₁ : 2 ≤ (T:ℝ)^(1/40:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/40)
    rw [← Real.rpow_natCast_mul (by norm_num),show (↑(40:ℕ):ℝ)*(1/40) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (by norm_num) h₁ 10
    rw [← Real.rpow_mul_natCast ht₀,show (1/40:ℝ)*(↑(10:ℕ):ℝ) = 1/4 by norm_num] at h
    exact le_trans (by norm_num) h
  · rw [← Real.rpow_mul_natCast ht₀,show (1/4:ℝ)*(↑(4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  · rw [le_div_iff₀ (by norm_num),Real.sqrt_eq_rpow,← Real.rpow_mul ht₀]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (T:ℝ)^(1/10:ℝ))).trans_eq ?_
    rw [← Real.rpow_add (by linarith : 0 < (T:ℝ))]
    norm_num

end SixVertexEH.FHouse
end
end

-- Source FEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open FHouse

/-- Lemma 10.2. Select many handles subject to a condition on adjacent pairs. -/
theorem lem_10_2 :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Avoids G graphF → ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    (∃ k : ℕ, (T : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (16 * T))) ∨
    ∃ S : Finset (Fin T), (T : ℝ) ^ ((1 : ℝ) / 4) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, Gᶜ.Adj (e i) (e j) → Anticomplete Gᶜ (B i) (B j) := by
  refine ⟨⌈(2:ℝ)^(40:ℕ)⌉₊,?_⟩
  intro T ht n G hg w hw B e r hb
  obtain ⟨h₁,h₂,h₃⟩ := scales ht
  have hsize : ((T:ℝ)^(1/4:ℝ))^4 ≤ (Fintype.card (Fin T):ℝ) := by simpa using h₂
  rcases (Kit.ofComb hg hb).chooseHandles (by linarith : 2 ≤ (T:ℝ)^(1/4:ℝ)) hsize with
    ⟨S,hs,hc⟩|⟨S,hs,hh⟩
  · obtain ⟨k,hk,hu,hp⟩ := FHouse.clique hg hw hb S (h₁.trans hs) hc
    have hr := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs) (by norm_num : (0:ℝ) ≤ 2)
    exact .inl ⟨k,h₃.trans (hr.trans hk),hu,hp⟩
  exact .inr ⟨S,hs,hh⟩

/-- Lemma 10.4. Pure blockade extraction for F. -/
theorem lem_10_4 : ∃ T₀, CombPurity graphF (1 / 16) 4 T₀ := by
  exact FHouse.purity lem_10_2

/-- Theorem 10.1. The graph F of Table 1. -/
theorem thm_10_1 : EH graphF := by
  exact FHouse.graphOfPurity lem_10_4

/-- After Section 10 the only prime input remaining for the sufficient
direction of Theorem 1.1 is the domino. -/
theorem Reduction.sufficientOfDomino {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : Fintype.card V = 6) (hd : EH domino)
    (ok : (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA))) : EH H :=
  Reduction.sufficientOfFAndDomino H hn thm_10_1 hd ok

end SixVertexEH
end
end

-- Source GraphFSignatures.lean
section
open SimpleGraph SixVertexEH
open scoped Classical
variable {I V U W : Type}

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
end

-- Source DFirst.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

/-- The first vertex of A in a uniformly permuted ordering. -/
def First [LinearOrder V] (A : Finset V) (π : Equiv.Perm V) (x : V) :=
  ∀ y ∈ A, π x ≤ π y

section
variable [LinearOrder V] [Fintype V]

theorem chanceEq (hx : x ∈ A) (hy : y ∈ A) :
    (𝔼 π : Equiv.Perm V, if First A π x then (1:ℝ) else 0) =
    (𝔼 π : Equiv.Perm V, if First A π y then (1:ℝ) else 0) := by
  let s := Equiv.swap x y
  have mem (z) (hz : z ∈ A) : s z ∈ A := by
    rw [show s = Equiv.swap x y from rfl,Equiv.swap_apply_def]
    split_ifs <;> assumption
  have invol : Function.Involutive (fun π : Equiv.Perm V => s.trans π) := by
    intro π
    ext a
    simp [s]
  apply Fintype.expect_bijective _ invol.bijective
  intro π
  have he : First A π x ↔ First A (s.trans π) y := by
    have hsy : s y = x := Equiv.swap_apply_right _ _
    constructor
    · intro h z hz
      change π (s y) ≤ π (s z)
      rw [hsy]
      exact h _ (mem z hz)
    intro h z hz
    have hh := h _ (mem z hz)
    change π (s y) ≤ π (s (s z)) at hh
    rw [hsy,show s (s z) = z from Equiv.swap_apply_self ..] at hh
    exact hh
  simp only [he]

theorem chance (hx : x ∈ A) :
    (𝔼 π : Equiv.Perm V, if First A π x then (1:ℝ) else 0) = 1 / sz A := by
  have exactly (π : Equiv.Perm V) : (∑ y ∈ A, if First A π y then (1:ℝ) else 0) = 1 := by
    obtain ⟨v,hv,hm⟩ := Finset.exists_min_image A π ⟨_,hx⟩
    rw [Finset.sum_eq_single_of_mem v hv,ite_eq_left (show First A π v from hm)]
    intro y hy hn
    exact ite_eq_right (fun hf : First A π y => hn (π.injective (le_antisymm (hf _ hv) (hm _ hy))))
  rw [eq_div_iff (Count.pos ⟨_,hx⟩).ne',mul_comm]
  calc
    _ = ∑ _y ∈ A, (𝔼 π : Equiv.Perm V, if First A π x then (1:ℝ) else 0) := by
      rw [Finset.sum_const,nsmul_eq_mul,sz]
    _ = ∑ y ∈ A, (𝔼 π : Equiv.Perm V, if First A π y then (1:ℝ) else 0) :=
      Finset.sum_congr rfl (fun _ hy => chanceEq hx hy)
    _ = 1 := by rw [← Finset.expect_sum_comm];simp only [exactly,Fintype.expect_const]

end
end SixVertexEH.Dom
end
end

-- Source DTuran.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

/-- Nonneighbors including the vertex itself. This counts the diagonal
term in dᵢ + 2q in the proof of Lemma 12.3. -/
def misses (G : SimpleGraph V) (A : Finset V) (x : V) := A.filter fun y => ¬ G.Adj x y

theorem selfMiss (G : SimpleGraph V) (hx : x ∈ A) : x ∈ misses G A x :=
  Finset.mem_filter.mpr ⟨hx,G.loopless.irrefl _⟩

variable [LinearOrder V] [Fintype V]

theorem randomClique (G : SimpleGraph V) (A : Finset V) :
    ∃ S ⊆ A, G.IsClique S ∧ sz A ^ 2 ≤ sz S * ∑ x ∈ A, sz (misses G A x) := by
  let C (π : Equiv.Perm V) := A.filter fun x => First (misses G A x) π x
  have he (π : Equiv.Perm V) : sz (C π) =
      ∑ x ∈ A, if First (misses G A x) π x then (1:ℝ) else 0 := by simp [sz,C]
  have hav : (𝔼 π, sz (C π)) = ∑ x ∈ A, 1 / sz (misses G A x) := by
    simp only [he,Finset.expect_sum_comm]
    exact Finset.sum_congr rfl (fun _ hx => chance (selfMiss G hx))
  obtain ⟨π,_,hπ⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hav.ge
  refine ⟨C π,Finset.filter_subset ..,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp hy
    by_contra hn
    exact hxy (π.injective (le_antisymm
      (h₁ y (Finset.mem_filter.mpr ⟨hy,hn⟩))
      (h₂ x (Finset.mem_filter.mpr ⟨hx,fun e => hn e.symm⟩))))
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A
    (r:=fun _ => (1:ℝ)) (f:=fun x => 1 / sz (misses G A x)) (g:=fun x => sz (misses G A x))
    (fun _ _ => one_div_nonneg.mpr (Count.nn _)) (fun _ _ => Count.nn _)
    (fun _ hx => by rw [one_pow,one_div_mul_cancel (Count.pos ⟨_,selfMiss G hx⟩).ne'])
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hπ (Finset.sum_nonneg fun _ _ => Count.nn _))

end SixVertexEH.Dom
end
end

-- Source DEdges.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type} {t k : ℕ}

/-- Both directional maximum-degree bounds on a disjoint pair of blocks. -/
def LowDegreePair (G : SimpleGraph V) (X Y : Finset V) (x : ℝ) : Prop :=
  (∀ v ∈ X, (degIn G v Y : ℝ) ≤ x * sz Y) ∧ (∀ v ∈ Y, (degIn G v X : ℝ) ≤ x * sz X)

/-- Each pair has error at most z, with respect to its own majority. -/
def SmallError (G : SimpleGraph V) (B : I → Finset V) (z : ℝ) : Prop :=
  Pairwise (fun i j => min (density G (B i) (B j)) (density Gᶜ (B i) (B j)) ≤ z)

/-- Actual length k. The width is measured against X. -/
def ErrorIn (G : SimpleGraph V) (X : Finset V) (l w z : ℝ) : Prop :=
  ∃ k : ℕ, l ≤ (k : ℝ) ∧ ∃ B : Fin k → Finset V, Blocks X B (w * sz X) ∧ SmallError G B z

/-- Subblockade with a lower bound on the fraction retained from each block used. -/
def Retained (A : Fin t → Finset V) (ι : Fin k ↪ Fin t) (B : Fin k → Finset V) (w : ℝ) : Prop :=
  ∀ i, B i ⊆ A (ι i) ∧ (B i).Nonempty ∧ w * sz (A (ι i)) ≤ sz (B i)

/-- A subblockade with prescribed minimum length, relative width, and error. -/
def ErrorSub (G : SimpleGraph V) (A : Fin t → Finset V) (l w z : ℝ) : Prop :=
  ∃ k : ℕ, l ≤ (k : ℝ) ∧ ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset V),
    Retained A ι B w ∧ SmallError G B z

/-- One common choice, either complete throughout or density at most ε throughout. -/
def CompleteOrThin (G : SimpleGraph V) (A : I → Finset V) (ε : ℝ) : Prop :=
  Pairwise (fun i j => CompleteTo G (A i) (A j)) ∨
    Pairwise (fun i j => density G (A i) (A j) ≤ ε)

/-- A relatively large induced subgraph of the specified sparsity. -/
def SparsePart (G : SimpleGraph V) (X : Finset V) (w x : ℝ) : Prop :=
  ∃ Y ⊆ X, w * sz X ≤ sz Y ∧ Sparse G x Y

/-- Edges in no induced square, counted in both orientations. -/
def unsquared [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧
    ¬ ∃ f : cycleGraph 4 ↪g G, e.1 ∈ Set.range f ∧ e.2 ∈ Set.range f)).card

end SixVertexEH
end

noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

theorem square (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (had : G.Adj a d)
    (hac : ¬G.Adj a c) (hbd : ¬G.Adj b d) (ha : a ≠ c) (hb : b ≠ d) :
    ∃ f : cycleGraph 4 ↪g G, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  have hi : Function.Injective (![a,b,c,d] : Fin 4 → V) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,ha.symm,hb.symm,hab.ne,hbc.ne,hcd.ne,had.ne,
      hab.ne.symm,hbc.ne.symm,hcd.ne.symm,had.ne.symm]
  refine ⟨⟨⟨![a,b,c,d],hi⟩,?_⟩,rfl,rfl,rfl,rfl⟩
  intro i j
  change G.Adj (![a,b,c,d] i) (![a,b,c,d] j) ↔ (cycleGraph 4).Adj i j
  have hca : ¬G.Adj c a := fun h => hac h.symm
  have hdb : ¬G.Adj d b := fun h => hbd h.symm
  fin_cases i <;> fin_cases j <;>
    simp [hab,hbc,hcd,had,hab.symm,hbc.symm,hcd.symm,had.symm,hac,hbd,hca,hdb,cycleGraph_adj] <;> decide

def bare (G : SimpleGraph V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ ∃ f : cycleGraph 4 ↪g G, a ∈ Set.range f ∧ b ∈ Set.range f
  symm := ⟨fun a b h => ⟨h.1.symm,by
    rintro ⟨f,hb,ha⟩
    exact h.2 ⟨f,ha,hb⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem commonClique (hne : a ≠ c) (hn : ¬G.Adj a c) :
    G.IsClique {b | (bare G).Adj b a ∧ (bare G).Adj b c} := by
  intro b hb d hd hbd
  by_contra h'
  obtain ⟨f,ha,hb',_⟩ := square hb.1.1.symm hb.2.1 hd.2.1.symm hd.1.1.symm hn h' hne hbd
  exact hb.1.2 ⟨f,⟨1,hb'⟩,⟨0,ha⟩⟩

variable [Fintype V]

def nbr (G : SimpleGraph V) (x : V) := trace (bare G) x Finset.univ

@[simp] theorem memNbr : y ∈ nbr G x ↔ (bare G).Adj x y := by
  simp [nbr,trace]

theorem total (G : SimpleGraph V) : ∑ x, sz (nbr G x) = (unsquared G:ℝ) := by
  have he : unsquared G = ∑ x, (nbr G x).card := by
    unfold unsquared
    rw [Finset.card_filter,← Finset.univ_product_univ,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [nbr,trace,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ h₁).elim
    · exact (h₁ h₃).elim
    · rfl
  rw [he,Nat.cast_sum];rfl

end SixVertexEH.Dom
end
end

-- Source DDouble.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

variable [Fintype V]

def weight (G : SimpleGraph V) (x y z : V) : ℝ :=
  if y ∈ nbr G x ∧ z ∈ nbr G x ∧ y ≠ z ∧ ¬ G.Adj y z then 1 else 0

theorem pairCount (G : SimpleGraph V) (y z : V) : ∑ x, weight G x y z ≤ G.cliqueNum := by
  let A := Finset.univ.filter fun x =>
    y ∈ nbr G x ∧ z ∈ nbr G x ∧ y ≠ z ∧ ¬ G.Adj y z
  have hc : G.IsClique A := by
    intro a ha b hb hn
    obtain ⟨_,hay,haz,hyz,h'⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hby,hbz,_⟩ := Finset.mem_filter.mp hb
    exact commonClique hyz h' ⟨memNbr.mp hay,memNbr.mp haz⟩ ⟨memNbr.mp hby,memNbr.mp hbz⟩ hn
  unfold weight
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hc.card_le_cliqueNum

theorem atCenter (G : SimpleGraph V) (x : V) :
    ∑ y ∈ nbr G x, sz (misses G (nbr G x) y) =
      sz (nbr G x) + ∑ y, ∑ z, weight G x y z := by
  have row (y : V) :
      (if y ∈ nbr G x then sz (misses G (nbr G x) y) else 0) =
        (if y ∈ nbr G x then 1 else 0) + ∑ z, weight G x y z := by
    by_cases hy : y ∈ nbr G x
    swap
    · simp [weight,hy]
    let D := misses G (nbr G x) y
    have h₁ : y ∈ D := selfMiss G hy
    have he : (∑ z, weight G x y z) = sz (D.erase y) := by
      unfold weight
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,sz]
      congr 2
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hy,D,Finset.mem_erase,misses]
      rw [ne_comm (a:=y),and_left_comm]
    rw [ite_eq_left hy,ite_eq_left hy,he]
    change sz D = 1 + sz (D.erase y)
    unfold sz
    exact_mod_cast (by have := Finset.card_erase_add_one h₁;omega : D.card = 1 + (D.erase y).card)
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => row y)
  rw [Finset.sum_add_distrib] at h
  simpa only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one,sz] using h

theorem doubleCount (G : SimpleGraph V) :
    ∑ x, ∑ y, ∑ z, weight G x y z ≤ (Fintype.card V:ℝ)^2 * G.cliqueNum := by
  rw [Finset.sum_comm]
  refine le_trans (b:=∑ _y : V, ∑ _z : V, (G.cliqueNum:ℝ)) (Finset.sum_le_sum fun y _ => ?_) (le_of_eq ?_)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun z _ => pairCount G y z)
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    ring

end SixVertexEH.Dom
end
end

-- Source DMean.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

/-- The two degree moments imply the asserted average bound, including r=1. -/
theorem meanBound {M r h : ℝ} (hr : 1 ≤ r) (hh : 0 ≤ h)
    (hm : M^2 ≤ r*(h*(M+r^2*h))) : M/r ≤ 2*h*Real.sqrt r := by
  have hp : 0 < r := by linarith
  have hs : 1 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have h₁ : r*h ≤ r*h*Real.sqrt r := le_mul_of_one_le_right (by positivity) hs
  have h₂ : (2*M-r*h)^2 ≤ (3*r*h*Real.sqrt r)^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le]
    nlinarith only [hm,mul_le_mul_of_nonneg_right hr (sq_nonneg (r*h)),sq_nonneg (r*h)]
  have h₃ := le_of_sq_le_sq h₂ (by positivity)
  rw [div_le_iff₀ hp]
  linarith

variable [Fintype V] [LinearOrder V]

theorem centerBound (G : SimpleGraph V) (x : V) :
    sz (nbr G x)^2 ≤ G.cliqueNum * (sz (nbr G x) + ∑ y, ∑ z, weight G x y z) := by
  obtain ⟨S,_,hc,hs⟩ := randomClique G (nbr G x)
  rw [← atCenter]
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.card_le_cliqueNum)
    (Finset.sum_nonneg fun _ _ => Count.nn _))

theorem moments (G : SimpleGraph V) :
    (unsquared G:ℝ)^2 ≤ (Fintype.card V:ℝ) *
      (G.cliqueNum * (unsquared G + (Fintype.card V:ℝ)^2*G.cliqueNum)) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r:=fun x => sz (nbr G x)) (f:=fun _ => (1:ℝ)) (g:=fun x => sz (nbr G x)^2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  rw [total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Finset.sum_le_sum (fun x _ => centerBound G x)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,total]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (doubleCount G)) (by positivity)

end SixVertexEH.Dom
namespace SixVertexEH

/-- Lemma 12.3. Average degree of the edges lying in no square. -/
theorem lem_12_3 (r : ℕ) (hr : 1 ≤ r) (G : SimpleGraph (Fin r)) :
    (unsquared G : ℝ) / r ≤ 2 * G.cliqueNum * Real.sqrt r := by
  have h := Dom.moments G
  rw [Fintype.card_fin] at h
  exact Dom.meanBound (by exact_mod_cast hr) (by positivity) h

end SixVertexEH
end
end

-- Source DBand.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom

/-- Label each vertex of the blockade by its unique block. The labels
of vertices outside the union play no role. -/
structure Band (I V : Type) where
  block : I → Finset V
  tag : V → I
  ne : ∀ i, (block i).Nonempty
  own : ∀ i, ∀ x ∈ block i, tag x = i

end SixVertexEH.Dom
end

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

def wt (x : V) : ℝ := 1 / sz (F.block (F.tag x))

def mass (A : Finset V) : ℝ := ∑ x ∈ A, F.wt x

theorem pos (x : V) : 0 < F.wt x := one_div_pos.mpr (Count.pos (F.ne _))
theorem nn (A : Finset V) : 0 ≤ F.mass A := Finset.sum_nonneg fun _ _ => (F.pos _).le
theorem mono (h : X ⊆ Y) : F.mass X ≤ F.mass Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (F.pos _).le)
@[simp] theorem empty : F.mass ∅ = 0 := by simp [mass]

theorem nonempty (h : 0 < F.mass X) : X.Nonempty := by
  by_contra! he
  rw [he,F.empty] at h
  exact lt_irrefl _ h

theorem diff (h : X ⊆ Y) : F.mass (Y \ X) = F.mass Y - F.mass X :=
  eq_sub_of_add_eq (Finset.sum_sdiff h)

theorem unionLe (X Y : Finset V) : F.mass (X ∪ Y) ≤ F.mass X + F.mass Y := by
  have he : F.mass (X ∪ Y) + F.mass (X ∩ Y) = F.mass X + F.mass Y :=
    Finset.sum_union_inter ..
  exact (le_add_of_nonneg_right (F.nn _)).trans_eq he

theorem part (h : X ⊆ F.block i) : F.mass X = sz X / sz (F.block i) := by
  have he (x) (hx : x ∈ X) : F.wt x = 1 / sz (F.block i) := by rw [wt,F.own i x (h hx)]
  rw [mass,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,sz,sz]
  ring

@[simp] theorem unit (i : I) : F.mass (F.block i) = 1 := by
  rw [F.part (Finset.Subset.refl _),div_self (Count.pos (F.ne i)).ne']

theorem disjoint (h : i ≠ j) : Disjoint (F.block i) (F.block j) :=
  Finset.disjoint_left.mpr (fun _ hi hj => h ((F.own _ _ hi).symm.trans (F.own _ _ hj)))

theorem relative (h : X ⊆ F.block i) : q ≤ F.mass X ↔ q * sz (F.block i) ≤ sz X := by
  rw [F.part h,le_div_iff₀ (Count.pos (F.ne i))]

theorem weighted (f : V → ℝ) (h : X ⊆ F.block i) :
    ∑ x ∈ X, F.wt x * f x = (∑ x ∈ X, f x) / sz (F.block i) := by
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [wt,F.own _ _ (h hx)]
  ring

variable [Fintype I]
def pool : Finset V := Finset.univ.biUnion F.block

theorem sub (i : I) : F.block i ⊆ F.pool :=
  Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)

theorem home (hx : x ∈ F.pool) : x ∈ F.block (F.tag x) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  rwa [F.own _ _ hi]

theorem gather (g : V → ℝ) (h : X ⊆ F.pool) :
    ∑ x ∈ X, g x = ∑ i, ∑ x ∈ F.block i ∩ X, g x := by
  have hu : Finset.univ.biUnion (fun i => F.block i ∩ X) = X := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_inter]
    exact ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨_,F.home (h hx),hx⟩⟩
  calc
    _ = ∑ x ∈ Finset.univ.biUnion (fun i => F.block i ∩ X), g x := by rw [hu]
    _ = _ := Finset.sum_biUnion (fun _ _ _ _ hn =>
      (F.disjoint hn).mono Finset.inter_subset_left Finset.inter_subset_left)

theorem partition (h : X ⊆ F.pool) : F.mass X = ∑ i, F.mass (F.block i ∩ X) := F.gather _ h

@[simp] theorem size : F.mass F.pool = Fintype.card I := by
  rw [F.partition (Finset.Subset.refl _)]
  simp [Finset.inter_eq_left.mpr (F.sub _)]

end SixVertexEH.Dom.Band
end
end

-- Source DHeavy.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

def Big (X : Finset V) (q : ℝ) (i : I) := q ≤ F.mass (F.block i ∩ X)
variable [Fintype I]
def heavy (X : Finset V) (q : ℝ) := Finset.univ.filter (F.Big X q)
@[simp] theorem memHeavy : i ∈ F.heavy X q ↔ q ≤ F.mass (F.block i ∩ X) := by simp [heavy,Big]

theorem heavyEstimate (hx : X ⊆ F.pool) (hq : 0 ≤ q) :
    F.mass X ≤ sz (F.heavy X q) + Fintype.card I*q := by
  rw [F.partition hx]
  have row (i : I) (_ : i ∈ Finset.univ) :
      F.mass (F.block i ∩ X) ≤ (if i ∈ F.heavy X q then (1:ℝ) else 0) + q := by
    split
    · exact (F.mono Finset.inter_subset_left).trans ((F.unit _).le.trans (le_add_of_nonneg_right hq))
    next hn => rw [zero_add];exact le_of_not_ge (mt (F.memHeavy).mpr hn)
  refine (Finset.sum_le_sum row).trans_eq ?_
  simp [Finset.sum_add_distrib,sz,-memHeavy]

theorem heavyHalf (hx : X ⊆ F.pool) :
    2*F.mass X ≤ sz (F.heavy X (1/2)) + Fintype.card I := by
  rw [F.partition hx,Finset.mul_sum]
  have row (i : I) (_ : i ∈ Finset.univ) :
      2*F.mass (F.block i ∩ X) ≤ (if i ∈ F.heavy X (1/2) then (1:ℝ) else 0) + 1 := by
    split
    · linarith [(F.mono (show F.block i ∩ X ⊆ F.block i from Finset.inter_subset_left)).trans_eq (F.unit _)]
    next hn =>
      have : F.mass (F.block i ∩ X) < 1/2 := lt_of_not_ge (mt F.memHeavy.mpr hn)
      linarith
  refine (Finset.sum_le_sum row).trans_eq ?_
  simp [Finset.sum_add_distrib,sz,-memHeavy]

def N (G : SimpleGraph V) (x : V) := F.pool.filter (fun y => F.tag x ≠ F.tag y ∧ G.Adj x y)
@[simp] theorem memN : y ∈ F.N G x ↔ y ∈ F.pool ∧ F.tag x ≠ F.tag y ∧ G.Adj x y :=
  Finset.mem_filter

theorem nsub (G : SimpleGraph V) (x : V) : F.N G x ⊆ F.pool := Finset.filter_subset ..

theorem subN (hx : x ∈ F.block i) (h : Y ⊆ F.block j) (hn : i ≠ j) :
    Y ∩ F.N G x = trace G x Y := by
  ext y
  simp only [Finset.mem_inter,memN,trace,Finset.mem_filter]
  exact ⟨fun he => ⟨he.1,he.2.2.2⟩,fun he =>
    ⟨he.1,F.sub _ (h he.1),by rw [F.own _ _ hx,F.own _ _ (h he.1)];exact hn,he.2⟩⟩

def Transversal (G : SimpleGraph V) := ∃ (f : cycleGraph 4 ↪g G) (ι : Fin 4 ↪ I),
  ∀ i, f i ∈ F.block (ι i)

def Joined (G : SimpleGraph V) (k : ℕ) (q : ℝ) :=
  ∃ S : Finset I, k ≤ S.card ∧ ∃ U : I → Finset V,
    (∀ i ∈ S, U i ⊆ F.block i ∧ q ≤ F.mass (U i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → CompleteTo G (U i) (U j)

end SixVertexEH.Dom.Band
end
end

-- Source DCommon.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

theorem across (hg : ¬ F.Transversal G) (hx : x ∈ F.block i) (hy : y ∈ F.block j)
    (hij : i ≠ j) (hn : ¬ G.Adj x y) {s t : I} (hst : s ≠ t)
    (ha : a ∈ F.block s) (hb : b ∈ F.block t)
    (his : i ≠ s) (hit : i ≠ t) (hjs : j ≠ s) (hjt : j ≠ t)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b) :
    G.Adj a b := by
  by_contra hn'
  have ne (u v : I) (huv : u ≠ v) (p q : V) (hp : p ∈ F.block u) (hq : q ∈ F.block v) : p ≠ q :=
    fun he => Finset.disjoint_left.mp (F.disjoint huv) hp (he.symm ▸ hq)
  obtain ⟨f,h₀,h₁,h₂,h₃⟩ := square hxa hya.symm hyb hxb hn hn'
    (ne _ _ hij _ _ hx hy) (ne _ _ hst _ _ ha hb)
  have hi : Function.Injective (![i,s,j,t] : Fin 4 → I) := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [hij,hij.symm,hst,hst.symm,his,his.symm,hit,hit.symm,hjs,hjs.symm,hjt,hjt.symm]
  apply hg
  refine ⟨f,⟨_,hi⟩,?_⟩
  intro u
  change f u ∈ F.block (![i,s,j,t] u)
  fin_cases u <;> simp [h₀,h₁,h₂,h₃,hx,hy,ha,hb]

variable [Fintype I]

theorem fewShared (hg : ¬ F.Transversal G) (hc : ¬ F.Joined G k q)
    (hx : x ∈ F.pool) (hy : y ∈ F.pool) (hxy : F.tag x ≠ F.tag y) (hn : ¬G.Adj x y) :
    (F.heavy (F.N G x ∩ F.N G y) q).card < k := by
  by_contra! hs
  apply hc
  refine ⟨_,hs,fun i => F.block i ∩ (F.N G x ∩ F.N G y),
    fun _ hi => ⟨Finset.inter_subset_left,F.memHeavy.mp hi⟩,?_⟩
  intro i _ j _ hij a ha b hb
  simp only [Finset.mem_inter,memN] at ha hb
  obtain ⟨ha,⟨_,hxi,hxa⟩,_,hyi,hya⟩ := ha
  obtain ⟨hb,⟨_,hxj,hxb⟩,_,hyj,hyb⟩ := hb
  rw [F.own _ _ ha] at hxi hyi
  rw [F.own _ _ hb] at hxj hyj
  exact F.across hg (F.home hx) (F.home hy) hxy hn hij ha hb hxi hxj hyi hyj hxa hxb hya hyb

theorem codegree (hg : ¬ F.Transversal G) (hc : ¬ F.Joined G k q)
    (hq : 0 ≤ q) (ht : Fintype.card I*q ≤ (k:ℝ))
    (hx : x ∈ F.pool) (hy : y ∈ F.pool) (hxy : F.tag x ≠ F.tag y) (hn : ¬G.Adj x y) :
    F.mass (F.N G x ∩ F.N G y) ≤ 2*k := by
  have hs := F.fewShared hg hc hx hy hxy hn
  have hh := F.heavyEstimate
    (Finset.inter_subset_left.trans (F.nsub G x) : F.N G x ∩ F.N G y ⊆ F.pool) hq
  unfold sz at hh
  linarith [show ((F.heavy (F.N G x ∩ F.N G y) q).card:ℝ) < k by exact_mod_cast hs]

end SixVertexEH.Dom.Band
end
end

-- Source DTriple.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

def pair (G : SimpleGraph V) (x y : V) :=
  if F.tag x ≠ F.tag y ∧ ¬G.Adj x y then F.wt x * F.wt y else 0

theorem pairNN (G : SimpleGraph V) (x y : V) : 0 ≤ F.pair G x y := by
  unfold pair
  split
  · exact mul_nonneg (F.pos _).le (F.pos _).le
  exact le_rfl

variable [Fintype I]
def bad (G : SimpleGraph V) (z : V) := Average.total (F.pair G) (F.N G z)
def degree (G : SimpleGraph V) (z : V) := F.mass (F.N G z)

theorem badNN (G : SimpleGraph V) (z : V) : 0 ≤ F.bad G z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => F.pairNN _ _ _

theorem reverse (hx : x ∈ F.pool) (hz : z ∈ F.pool) :
    x ∈ F.N G z ↔ z ∈ F.N G x := by
  simp only [memN,hx,hz,true_and,ne_comm (a:=F.tag z),G.adj_comm z x]

theorem expand (G : SimpleGraph V) (hz : z ∈ F.pool) :
    F.wt z * F.bad G z = ∑ x ∈ F.pool, ∑ y ∈ F.pool,
    if z ∈ F.N G x ∩ F.N G y then F.wt z * F.pair G x y else 0 := by
  unfold bad Average.total
  rw [Finset.mul_sum,N,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hc : F.tag z ≠ F.tag x ∧ G.Adj z x
  · rw [ite_eq_left hc,Finset.mul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    have he : z ∈ F.N G x := (F.reverse hx hz).mp (F.memN.mpr ⟨hx,hc⟩)
    have hf : z ∈ F.N G y ↔ F.tag z ≠ F.tag y ∧ G.Adj z y := by
      rw [← F.reverse hy hz,F.memN,and_iff_right hy]
    simp only [Finset.mem_inter,he,true_and,hf]
  rw [ite_eq_right hc]
  symm
  apply Finset.sum_eq_zero
  intro y _
  apply ite_eq_right
  intro h
  exact hc (F.memN.mp ((F.reverse hx hz).mpr (Finset.mem_inter.mp h).1)).2

theorem tripleCount (hg : ¬F.Transversal G) (hc : ¬F.Joined G k q)
    (hq : 0 ≤ q) (ht : Fintype.card I*q ≤ (k:ℝ)) :
    (∑ z ∈ F.pool, F.wt z * F.bad G z) ≤ 2*k*(Fintype.card I:ℝ)^2 := by
  have bound (x) (hx : x ∈ F.pool) (y) (hy : y ∈ F.pool) :
      (∑ z ∈ F.pool, if z ∈ F.N G x ∩ F.N G y then F.wt z * F.pair G x y else 0)
        ≤ 2*k*(F.wt x * F.wt y) := by
    have hsub : F.N G x ∩ F.N G y ⊆ F.pool :=
      Finset.inter_subset_left.trans (F.nsub _ _)
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hsub,
      ← Finset.sum_mul]
    unfold pair
    split
    next h =>
      exact mul_le_mul_of_nonneg_right (F.codegree hg hc hq ht hx hy h.1 h.2)
        (mul_nonneg (F.pos _).le (F.pos _).le)
    next =>
      rw [mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (F.pos _).le (F.pos _).le)
  rw [Finset.sum_congr rfl (fun _ hz => F.expand G hz),Finset.sum_comm]
  refine le_trans (b:=∑ x ∈ F.pool, ∑ y ∈ F.pool, 2*k*(F.wt x * F.wt y)) ?_ ?_
  · refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (bound x hx)
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [show ∑ x ∈ F.pool, F.wt x = Fintype.card I from F.size,sq]

end SixVertexEH.Dom.Band
end
end
