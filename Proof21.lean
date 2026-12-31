import Proof20

-- Source ISave.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


theorem heavyProbes (hv : Law B ν) (hd : Bounded J B ν d)
    (hx : X ⊆ B) (hp : ∀ a ∈ X, 0 < ν a) (hn : 0 < sz X) :
    wt ν (B.filter (fun p => sz X/2 < sz (trace J p X))) ≤ 2*d := by
  apply markov hv (fun p _ => Count.nn _) (by positivity)
  rw [← traceMass]
  exact (Finset.sum_le_sum (fun a ha => hd _ (hx ha) (hp a ha))).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]; change sz X*d = _; ring)

theorem save (hv : Law B ν) (hd : Bounded J B ν d) (hd' : 0 ≤ d)
    (he : q^100 ≤ 1/2) (hl : L ⊆ B) (hp : ∀ a ∈ L, 0 < ν a)
    (hx : X ⊆ L) (hn : 0 < sz X) (hm : wt ν X ≤ q^(1/8:ℝ)) (hc : WeightedClass J B X ν q) :
    ∃ T ⊆ L, wt ν L - wt ν T ≤ 3*q^(1/100:ℝ) + 3*d + q^(1/8:ℝ) ∧
      Disjoint X T ∧ Cut.Bound J T X (q^100) := by
  let H := B.filter (fun p => sz X/2 < sz (trace J p X))
  have hs : H ⊆ B := Finset.filter_subset _ _
  have hb := hx.trans hl
  have hh : wt ν H ≤ 2*d := heavyProbes hv hd hb (fun a ha => hp _ (hx ha)) hn
  obtain ⟨E,he',hw,hc⟩ := hc
  change wt ν E ≤ _ at hw
  have aux : ∃ Z ⊆ B, wt ν Z ≤ d ∧ ∀ p ∈ B \ E, p ∉ Z → p ∉ H →
      sz (trace J p X) ≤ q^100 * sz X := by
    rcases hc with h|⟨y,hy,hy',hf,h⟩
    · exact ⟨∅,Finset.empty_subset _,by simpa [wt] using hd',fun p hp _ _ => h p hp⟩
    refine ⟨trace J y B,Count.traceSub ..,hd y hy hy',?_⟩
    intro p hp hz hn'
    have hl' : sz (trace J p X) ≤ sz X/2 :=
      le_of_not_gt fun h => hn' (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
    have hpy : p ≠ y := by
      intro h
      subst p
      have ht : X ⊆ trace J y X := fun a ha => Finset.mem_filter.mpr ⟨ha,hf _ ha⟩
      linarith only [hn,hl',Count.mono ht]
    have hny : ¬J.Adj p y := fun h =>
      hz (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h.symm⟩)
    rcases h p hp hpy hny with h|h
    · exact h
    have hat : sz (trace J p X) = sz X/2 := by
      linarith only [hl',h,mul_le_mul_of_nonneg_right he hn.le]
    linarith only [hat,h]
  obtain ⟨Z,hz,hz',hZ⟩ := aux
  let D := ((E ∪ H) ∪ Z) ∪ X
  have h₁ := Finset.union_subset he' hs
  have h₂ := Finset.union_subset h₁ hz
  have h₃ : D ⊆ B := Finset.union_subset h₂ hb
  have h₄ : wt ν D ≤ 3*q^(1/100:ℝ) + 3*d + q^(1/8:ℝ) := by
    unfold D
    linarith only [hw,hh,hz',hm,unionWt (T:=H) hv he',unionWt (T:=Z) hv h₁,
      unionWt (T:=X) hv h₂]
  refine ⟨L \ D,Finset.sdiff_subset,(wtLoss hv hl h₃).trans h₄,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun a ha h => (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_right _ ha)
  intro p hp'
  obtain ⟨hp',hn'⟩ := Finset.mem_sdiff.mp hp'
  have hno : p ∉ E ∪ H ∪ Z := fun h => hn' (Finset.mem_union_left _ h)
  have hno' : p ∉ E ∪ H := fun h => hno (Finset.mem_union_left _ h)
  exact hZ p (Finset.mem_sdiff.mpr ⟨hl hp',fun h => hno' (Finset.mem_union_left _ h)⟩)
    (fun h => hno (Finset.mem_union_right _ h)) (fun h => hno' (Finset.mem_union_right _ h))

end SixVertexEH.Inc
end
end

-- Source IRepeat.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


theorem repeatThin (ν : V → ℝ) (J : SimpleGraph V) (B : Finset V) (m x : ℝ)
    (he : 0 ≤ e) (step : ∀ L ⊆ B, (∀ a ∈ L, 0 < ν a) → 3/4 ≤ wt ν L →
      ∃ X ⊆ L, X.Nonempty ∧ m ≤ sz X ∧
        ∃ T ⊆ L, wt ν L - wt ν T ≤ e ∧ Disjoint X T ∧ Cut.Bound J T X x)
    (k : ℕ) (hl : L ⊆ B) (hp : ∀ a ∈ L, 0 < ν a) (hw : 3/4 + k*e ≤ wt ν L) :
    ThinIn J L k m x := by
  induction k generalizing L with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ k ih =>
    have hw' : 3/4 ≤ wt ν L := (le_add_of_nonneg_right (by positivity)).trans hw
    obtain ⟨X,hx,hn,hs,T,ht,hc,hd,hb⟩ := step L hl hp hw'
    rw [Nat.cast_succ] at hw
    obtain ⟨P,hP,hD⟩ := ih (ht.trans hl) (fun _ h => hp _ (ht h)) (by linarith only [hw,hc])
    have hf (i) : density J (P i) X ≤ x := by
      rw [Count.densityIff (Count.pos (hP.1 i).2.1) (Count.pos hn)]
      exact (Count.upperSubset (hP.1 i).1 hb).trans_eq (by ring)
    let Q : Fin (k+1) → Finset V := Fin.cons X P
    have h₀ : Q 0 = X := rfl
    have h₁ (i : Fin k) : Q i.succ = P i := by simp [Q]
    refine ⟨Q,⟨?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hx,hn,hs⟩
      | succ i => rw [h₁]; exact ⟨(hP.1 i).1.trans ht,(hP.1 i).2⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
      · exact (hij rfl).elim
      · exact hd.mono_right (hP.1 _).1
      · exact hd.symm.mono_left (hP.1 _).1
      exact hP.2 (fun h => hij (congrArg Fin.succ h))
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · rw [Count.densitySwap]; exact hf _
    · exact hf _
    exact hD (fun h => hij (congrArg Fin.succ h))

theorem liftThin (h : ThinIn J L k m x) (hl : L ⊆ B) (he : e ≤ m) :
    ThinIn J B k e x := by
  obtain ⟨P,hp,hd⟩ := h
  exact ⟨P,⟨fun i => ⟨(hp.1 i).1.trans hl,(hp.1 i).2.1,he.trans (hp.1 i).2.2⟩,hp.2⟩,hd⟩

def Classes (J : SimpleGraph V) (B R : Finset V) (N : ℕ) (q : ℝ) (ν : V → ℝ) :=
  ∃ E ⊆ R, sz E ≤ q^(1/25:ℝ)*sz R ∧ ∀ a ∈ R \ E, ∀ U ⊆ trace J a B,
    q^3*N ≤ sz U → ∃ X ⊆ U, q^300*N ≤ sz X ∧ WeightedClass J B X ν q

theorem availableMass
    (hy : q^(1/100:ℝ)/2 ≤ wt μ Y) (h : 0 < wt μ Y) (hv : Law B μ)
    (hl : L ⊆ B) (hw : 3/4 ≤ wt (given μ Y) L) :
    3*q^(1/100:ℝ)/8 ≤ wt μ L := by
  rw [givenEq,le_div_iff₀ h] at hw
  linarith only [hy,hw,wtMono hv hl (show L ∩ Y ⊆ L from Finset.inter_subset_left)]

end SixVertexEH.Inc
end
end

-- Source IApply.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


theorem greedyThin (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (he : 0 < e) (hx : X ⊆ B) (hm : q^(1/100:ℝ) ≤ wt (incidence J R B) X)
    (hd : conditionalDensity J (incidence J R B) X ≤ e)
    (hc : ∀ ν, Law B ν → Classes J B R N q ν)
    (hk : (k:ℝ)*(3*q^(1/100:ℝ) + 3*(4*e) + q^(1/8:ℝ)) ≤ 1/4) :
    ThinIn J B k (q^600*N) (q^100) := by
  let μ := incidence J R B
  have hv : Law B μ := incidenceLaw h hq
  have hx' : 0 < wt μ X := lt_of_lt_of_le (by positivity) hm
  obtain ⟨Y,hy,hy',hd'⟩ := condition hv hx hx' he hd
  have hY := (half_pos hx').trans_le hy'
  let ν := given μ Y
  have hv' : Law B ν := givenLaw hv (hy.trans hx) hY
  obtain ⟨E,hs,hs',hclass⟩ := hc ν hv'
  let Z := B.filter (fun a => 0 < ν a)
  have hz : Z ⊆ B := Finset.filter_subset _ _
  have hw : 3/4 + (k:ℝ)*(3*q^(1/100:ℝ) + 3*(4*e) + q^(1/8:ℝ)) ≤ wt ν Z := by
    rw [show wt ν Z = 1 from support hv']
    linarith only [hk]
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
  have h₁ := hu.trans Cut.capSmall
  have h₂ : q ≤ 1 := by linarith
  have h₃ : q^100 ≤ 1/2 := (pow_le_of_le_one hq.le h₂ (by decide)).trans (by linarith)
  apply liftThin (L:=Z) (m:=q^300*N) _ hz
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le h₂ (by decide)) hn.le)
  refine repeatThin ν J B _ _ (by positivity) ?_ k hz
    (fun a ha => (Finset.mem_filter.mp ha).2) hw
  intro L hl hp hl'
  have hlm := availableMass ((div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2)).trans hy')
    hY hv hl hl'
  obtain ⟨a,ha,hw',hL⟩ := available h hv' hq hu hs hs' hlm
  obtain ⟨C,hc,hlc,hC⟩ := hclass a ha _ Finset.inter_subset_left hL
  have hcl := hc.trans Finset.inter_subset_right
  have hc' : 0 < sz C := lt_of_lt_of_le (by positivity) hlc
  have hm' := (wtMono hv' (Count.traceSub ..) (hc.trans Finset.inter_subset_left)).trans hw'
  exact ⟨C,hcl,Count.nonempty hc',hlc,save hv' hd' (by positivity) h₃ hl hp hcl hc' hm' hC⟩

end SixVertexEH.Inc
end
end

-- Source IScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


theorem threshold {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c ≤ Cut.cap ∧ ∀ q, 0 < q → q ≤ c → b ≤ q^(-a) := by
  refine ⟨min Cut.cap (b^(-(1:ℝ)/a)),lt_min Cut.capPos (by positivity),min_le_left _ _,?_⟩
  intro q hq hu
  have hm := Real.rpow_le_rpow_of_nonpos hq (hu.trans (min_le_right _ _)) (neg_nonpos.mpr ha.le)
  rw [← Real.rpow_mul hb.le,show -(1:ℝ)/a * -a = 1 by field_simp,Real.rpow_one] at hm
  exact hm

theorem tRange (hq : 0 < q) (hu : q ≤ Cut.cap)
    (hl : (128:ℝ)^40 ≤ q^(-(1/200000:ℝ))) (ht : t = cutLength q 200000) :
    (128:ℝ)^40 ≤ t ∧ (t:ℝ) ≤ q^(-(1/100000:ℝ)) ∧
    q^(1/100:ℝ) ≤ 1/(t:ℝ)^4 ∧ ⌈(t:ℝ)^(1/40:ℝ)⌉₊ ≤ cutLength q 32 := by
  have ht' : t = ⌈q^(-(1/200000:ℝ))⌉₊ := by rw [ht,cutLength,neg_div]
  have h₁ : (128:ℝ)^40 ≤ t := hl.trans (ht'.symm ▸ Nat.le_ceil _)
  have h₂ : (t:ℝ) ≤ q^(-(1/100000:ℝ)) := by
    rw [ht']
    apply (Marker.cutUpper hq hu (by norm_num : (0:ℝ) ≤ 1/200000)).trans
    have hh : 2 ≤ q^(-(1/200000:ℝ)) := (by norm_num : (2:ℝ) ≤ 128^40).trans hl
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    rw [← Real.rpow_add hq,show -(1/200000:ℝ) + -(1/200000:ℝ) = -(1/100000:ℝ) by norm_num]
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le (by norm_num) h₁
  refine ⟨h₁,h₂,Cut.reciprocal hq hu ht₀ h₂ (by norm_num),?_⟩
  apply Nat.ceil_mono
  apply (Real.rpow_le_rpow ht₀.le h₂ (by norm_num : (0:ℝ) ≤ 1/40)).trans
  rw [← Real.rpow_mul hq.le]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans Cut.capSmall).trans (by norm_num))
    (by norm_num)

theorem stepBudget (hq : 0 < q) (hu : q ≤ Cut.cap) (hl : (128:ℝ)^40 ≤ z)
    (ht : q^(1/100:ℝ) ≤ 1/z^4) :
    (⌈z^(1/40:ℝ)⌉₊:ℝ)*(3*q^(1/100:ℝ) + 3*(4*z^(-(1:ℝ)/10)) + q^(1/8:ℝ)) ≤ 1/4 := by
  have hz : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 128^40).trans hl
  have hz' : 0 < z := by linarith
  have h₁ : q^(1/8:ℝ) ≤ q^(1/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans Cut.capSmall).trans (by norm_num)) (by norm_num)
  have h₂ : 1/z^4 ≤ z^(-(1:ℝ)/10) := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hz'.le]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have h₃ : 128 ≤ z^(1/40:ℝ) := by
    have hm := Real.rpow_le_rpow (by norm_num) hl (by norm_num : (0:ℝ) ≤ 1/40)
    rwa [← Real.rpow_natCast_mul (by norm_num),show (↑(40:ℕ):ℝ)*(1/40) = 1 by norm_num,
      Real.rpow_one] at hm
  have h₄ : (⌈z^(1/40:ℝ)⌉₊:ℝ) ≤ 2*z^(1/40:ℝ) := by
    linarith only [h₃,Nat.ceil_lt_add_one (by positivity : 0 ≤ z^(1/40:ℝ))]
  apply le_trans (mul_le_mul h₄
    (show 3*q^(1/100:ℝ) + 3*(4*z^(-(1:ℝ)/10)) + q^(1/8:ℝ) ≤ 16*z^(-(1:ℝ)/10) by
      linarith only [h₁,ht,h₂]) (by positivity) (by positivity))
  rw [mul_mul_mul_comm,← Real.rpow_add hz']
  have h₅ : z^(1/40:ℝ) * z^(1/40 + -(1:ℝ)/10) ≤ 1 := by
    rw [← Real.rpow_add hz']
    simpa using Real.rpow_le_rpow_of_exponent_le hz (by norm_num :
      (1/40:ℝ)+(1/40 + -1/10) ≤ 0)
  linarith only [h₅,mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hz'.le (1/40 + -(1:ℝ)/10))]

end SixVertexEH.Inc
end
end

-- Source IEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH
open Inc

/-- Corollary 14.6. A conditionally sparse set of sufficient incidence mass. -/
theorem cor_14_6 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    let t := cutLength q 200000
    let μ := incidence J R B
    (∃ X ⊆ B, 1 / (t : ℝ) ^ 4 ≤ ∑ x ∈ X, μ x ∧
      conditionalDensity J μ X ≤ (t : ℝ) ^ (-(1 : ℝ) / 10)) →
    AntiIn J A (cutLength q 32) (q ^ 4803 * sz A) ∨
    ∃ k : ℕ, ⌈(t : ℝ) ^ ((1 : ℝ) / 40)⌉₊ ≤ k ∧ ThinIn J B k (q ^ 600 * N) (q ^ 100) := by
  obtain ⟨c,hc,hw⟩ := thm_14_5
  obtain ⟨d,hd,hd',ht⟩ := threshold (by norm_num : (0:ℝ) < 1/200000)
    (by norm_num : (0:ℝ) < 128^40)
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q hq hu n J A B R N h t μ hx
  obtain ⟨hc',hdq⟩ := le_min_iff.mp hu
  have hcap := hdq.trans hd'
  obtain ⟨hl,_,hm,hk⟩ := tRange (t:=t) hq hcap (ht q hq hdq) rfl
  by_cases ha : AntiIn J A (cutLength q 32) (q^4803 * sz A)
  · exact Or.inl ha
  right
  by_cases hb : ThinIn J B (cutLength q 32) (q^600*N) (q^100)
  · exact ⟨_,hk,hb⟩
  have hh (ν) (hv : Probe.Law B ν) : Classes J B R N q ν := by
    obtain ⟨E,he,hl,he'⟩ := hw q hq hc' n J A B R N h ha hb ν hv.nn hv.one
    refine ⟨E,he,hl,fun a ha => he' a ?_⟩
    simp only [Finset.mem_sdiff] at ha ⊢
    exact ha
  obtain ⟨X,hX,hm',hd''⟩ := hx
  have ht' : 0 < (t:ℝ) := lt_of_lt_of_le (by norm_num) hl
  exact ⟨_,le_rfl,greedyThin h hq hcap (by positivity) hX (hm.trans hm') hd'' hh
    (stepBudget hq hcap hl hm)⟩

end SixVertexEH
end
end

-- Source PBits.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH
variable {V : Type}

/-- The two local exclusions before Lemma 14.7. -/
def ProfileExclusions (J : SimpleGraph V) (A B : Finset V) (N : ℕ) (q : ℝ) : Prop :=
  ¬ AntiIn J A (cutLength q 1000) (q ^ 5000 * sz A) ∧
  ¬ ThinIn J B (cutLength q 1000) (q ^ 50 * N) (q ^ 100)

/-- A retained column set satisfying all three conclusions of Lemma 14.7. -/
def GoodRow (J : SimpleGraph V) (B P W : Finset V) (a : V) (N : ℕ) (q : ℝ) : Prop :=
  W ⊆ trace J a B ∧ Disjoint P (trace J a B) ∧
  sz (trace J a B \ W) ≤ q ^ 1999 * N ∧
  ∀ p ∈ P, ∀ r ∈ P, p ≠ r →
    let X := trace J p W ∩ trace J r W
    let Y := trace J p W \ trace J r W
    let Z := trace J r W \ trace J p W
    let O := W \ (trace J p W ∪ trace J r W)
    let bound := q ^ 2000 * (N : ℝ) ^ 2
    (¬ J.Adj p r → (cross J X Y : ℝ) ≤ bound ∨ (cross J X Z : ℝ) ≤ bound) ∧
    (J.Adj p r → X.Nonempty → (cross J Y Z : ℝ) ≤ bound) ∧
    (J.Adj p r → ∀ z ∈ X, ∀ x ∈ Y, ∀ y ∈ O, J.Adj x y → J.Adj z x ∨ J.Adj z y)

namespace Profile
open Marker
variable {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

def bothSet (J : SimpleGraph V) (p r : V) (W : Finset V) :=
  trace J p W ∩ trace J r W

def onlySet (J : SimpleGraph V) (p r : V) (W : Finset V) :=
  trace J p W \ trace J r W

theorem common (hz : z ∈ bothSet J p r W) :
    z ∈ W ∧ J.Adj p z ∧ J.Adj r z := by
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
  exact ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩

theorem sole (hx : x ∈ onlySet J p r W) : x ∈ W ∧ J.Adj p x ∧ ¬J.Adj r x := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
  exact ⟨ha,he,fun h => hb (Finset.mem_filter.mpr ⟨ha,h⟩)⟩

theorem bothMono (J : SimpleGraph V) (p r : V) (h : W ⊆ U) :
    bothSet J p r W ⊆ bothSet J p r U :=
  Finset.inter_subset_inter (Count.traceMono J p h) (Count.traceMono J r h)

theorem onlyMono (J : SimpleGraph V) (p r : V) (h : W ⊆ U) :
    onlySet J p r W ⊆ onlySet J p r U := by
  intro x hx
  obtain ⟨hx,hp,hr⟩ := sole hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨h hx,hp⟩,
    fun e => hr (Finset.mem_filter.mp e).2⟩

theorem third (hg : Avoids Jᶜ domino) (ha : ¬J.Adj a p) (hb : ¬J.Adj a r)
    (hw : W ⊆ trace J a B) (hpr : J.Adj p r) (hz : z ∈ bothSet J p r W)
    (hx : x ∈ onlySet J p r W) (hy : y ∈ W \ (trace J p W ∪ trace J r W))
    (he : J.Adj x y) : J.Adj z x ∨ J.Adj z y := by
  obtain ⟨hz,hpz,hrz⟩ := common hz
  obtain ⟨hx,hpx,hrx⟩ := sole hx
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
  have hpy : ¬J.Adj p y := fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,h⟩))
  have hry : ¬J.Adj r y := fun h => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,h⟩))
  have hh (b) (h : b ∈ W) := (Finset.mem_filter.mp (hw h)).2
  by_contra! hf
  exact Low.triangles hg hpz hpr hrz.symm (hh x hx).symm he (hh y hy) hpx (hh z hz).symm
    (fun h => ha h.symm) hpy hf.1 hf.2 hrx (fun h => hb h.symm) hry

end Profile
end SixVertexEH
end
end

-- Source PMarks.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

variable {f g : Quad V}

def rich (J : SimpleGraph V) (N : ℕ) (q : ℝ) (p r : V) (W : Finset V) :=
  q^2000*N ≤ sz (bothSet J p r W) ∧
    q^2000*(N:ℝ)^2 ≤ (cross J (onlySet J p r W) (onlySet J r p W):ℝ)

def tuples (J : SimpleGraph V) (p r : V) (W : Finset V) :=
  ((bothSet J p r W ×ˢ W) ×ˢ edges J (onlySet J p r W) (onlySet J r p W)).map pack

theorem sizeTuples (hq : 0 < q) (hh : rich J N q p r W) (hw : q^2*N ≤ sz W) :
    q^(4002:ℝ)*(N:ℝ)^4 ≤ sz (tuples J p r W) := by
  have h₁ : q^2000*(N:ℝ)^2 ≤ sz (edges J (onlySet J p r W) (onlySet J r p W)) := hh.2
  have he : sz (tuples J p r W) = sz (bothSet J p r W)*sz W*
      sz (edges J (onlySet J p r W) (onlySet J r p W)) := by
    simp only [tuples,sz,Finset.card_map,Finset.card_product,Nat.cast_mul]
  rw [he,show (4002:ℝ) = ↑(4002:ℕ) by norm_num,Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul (mul_le_mul hh.1 hw (by positivity) (Count.nn _))
    h₁ (by positivity) (mul_nonneg (Count.nn _) (Count.nn _)))
  exact le_of_eq (by ring)

theorem decode (hf : f ∈ tuples J p r W) :
    f 0 ∈ bothSet J p r W ∧ f 1 ∈ W ∧ f 2 ∈ onlySet J p r W ∧
      f 3 ∈ onlySet J r p W ∧ J.Adj (f 2) (f 3) := by
  obtain ⟨⟨⟨z,t⟩,⟨x,y⟩⟩,h,rfl⟩ := Finset.mem_map.mp hf
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
  obtain ⟨hz,ht⟩ := Finset.mem_product.mp h₁
  obtain ⟨h₂,he⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h₂
  exact ⟨hz,ht,hx,hy,he⟩

theorem inRow (hf : f ∈ tuples J p r W) (i) : f i ∈ W := by
  obtain ⟨hz,ht,hx,hy,_⟩ := decode hf
  fin_cases i
  · exact (common hz).1
  · exact ht
  · exact (sole hx).1
  exact (sole hy).1

theorem incompatiblePair (h : ColumnSetting J A B R N q) (ha : a ∈ R) (hb : b ∈ R)
    (hpr : J.Adj p r) (hp : ¬J.Adj b p) (hr : ¬J.Adj b r)
    (hf : f ∈ tuples J p r (trace J a B)) (hg : g ∈ tuples J p r (trace J b B))
    (hf' : ∀ i, f i ∉ trace J b B) (hg' : ∀ i, g i ∉ trace J a B) : ¬J.Adj a b := by
  intro he
  obtain ⟨hz,hpz,hrz⟩ := common (decode hf).1
  obtain ⟨_,_,hx,hy,hxy⟩ := decode hg
  obtain ⟨hx,hpx,hrx⟩ := sole hx
  obtain ⟨hy,hry,hpy⟩ := sole hy
  have h₀ (i j) : ¬J.Adj (f i) (g j) := h.separated a ha b hb he _
    (Finset.mem_sdiff.mpr ⟨inRow hf i,hf' i⟩) _ (Finset.mem_sdiff.mpr ⟨inRow hg j,hg' j⟩)
  have hn : ¬J.Adj (f 0) b := fun e => hf' 0
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,e.symm⟩)
  exact Low.triangles h.excluded hpr hpz hrz hxy (Finset.mem_filter.mp hx).2.symm
    (Finset.mem_filter.mp hy).2.symm hpx hry hpy (fun h => hp h.symm)
    hrx (fun h => hr h.symm) (h₀ 0 2) (h₀ 0 3) hn

end SixVertexEH.Profile
end
end

-- Source PExceptional.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}


theorem forbidAnti (hq : 0 < q) (hu : q ≤ Cut.cap) (h : ProfileExclusions J A B N q)
    (hk : k ≤ 5000) : ¬ AntiIn J A (cutLength q 32) (q^k*sz A) := by
  rintro ⟨P,hp,he⟩
  have h₁ := (hu.trans Cut.capSmall).trans (by norm_num : (1:ℝ)/16 ≤ 1)
  have h₂ : cutLength q 1000 ≤ cutLength q 32 :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num))
  let ι := Fin.castLEEmb h₂
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le h₁ hk) (Count.nn A)
  exact h.1 ⟨P ∘ ι,⟨fun i => ⟨(hp.1 _).1,(hp.1 _).2.1,hw.trans (hp.1 _).2.2⟩,
    fun _ _ hij => hp.2 (ι.injective.ne hij)⟩,fun _ _ hij => he (ι.injective.ne hij)⟩

def flag (J : SimpleGraph V) (B : Finset V) (N : ℕ) (q : ℝ) (p r a : V) :=
  p ≠ r ∧ ¬J.Adj a p ∧ ¬J.Adj a r ∧
    (J.Adj p r → rich J N q p r (trace J a B)) ∧
    (¬J.Adj p r → ExceptionalRow J B N r p a (q^2000))

theorem pairBound :
    ∃ c : ℝ, 0 < c ∧ c ≤ Cut.cap ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ p ∈ B, ∀ r ∈ B, ∀ T ⊆ R, (∀ a ∈ T, flag J B N q p r a) →
      sz T ≤ q^(1/10:ℝ)*sz R := by
  obtain ⟨c,hc,h₁⟩ := lem_14_3 4002 (by norm_num)
  obtain ⟨d,hd,h₂⟩ := prop_14_4 2000 (by norm_num)
  refine ⟨min Cut.cap (min c d),lt_min Cut.capPos (lt_min hc hd),min_le_left _ _,?_⟩
  intro q hq hu n J A B R N hj he p hp r hr T ht hf
  obtain ⟨hcap,hcd⟩ := le_min_iff.mp hu
  obtain ⟨hc',hd'⟩ := le_min_iff.mp hcd
  by_contra! hl
  by_cases hpr : J.Adj p r
  · have ha := h₁ q hq hc' n J A B R N hj T ht hl.le
      (fun a => tuples J p r (trace J a B))
    rw [show (4002+3:ℝ) = ↑(4005:ℕ) by norm_num,Real.rpow_natCast] at ha
    apply forbidAnti hq hcap he (by decide : 4005 ≤ 5000)
    apply ha
    · intro a ha
      exact ⟨sizeTuples hq ((hf a ha).2.2.2.1 hpr) (hj.row_degree _ (ht ha)),
        fun _ hf => inRow hf⟩
    rintro a ha b hb ⟨f,hf',hf''⟩ ⟨g,hg,hg'⟩
    exact incompatiblePair hj (ht ha) (ht hb) hpr (hf b hb).2.1 (hf b hb).2.2.1 hf' hg hf'' hg'
  have ha := h₂ q hq hd' n J A B R N hj
  rw [show (2*2000+3:ℝ) = ↑(4003:ℕ) by norm_num,Real.rpow_natCast,
    show (2000:ℝ) = ↑(2000:ℕ) by norm_num,Real.rpow_natCast] at ha
  have hn := ha.resolve_left (forbidAnti hq hcap he (by decide))
  have ht' := Count.nonempty (lt_trans (mul_pos (by positivity) (rowsPos hj hq)) hl)
  obtain ⟨a,ha⟩ := ht'
  have h₃ := hn r hr p hp (hf a ha).1.symm (fun he => hpr he.symm)
  exact hl.not_ge ((Count.mono (fun a h => Finset.mem_filter.mpr
    ⟨ht h,(hf a h).2.2.2.2 hpr⟩)).trans h₃.le)

end SixVertexEH.Profile
end
end

-- Source PUnion.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}


theorem pairUnion {I : Type} (F : I → I → Finset V) (L : Finset I)
    (hm : ∀ p ∈ L, ∀ r ∈ L, sz (F p r) ≤ m) :
    sz ((L ×ˢ L).biUnion (fun e => F e.1 e.2)) ≤ sz L^2 * m := by
  apply (Count.biBound ..).trans
  apply (Finset.sum_le_sum (fun e he => hm _ (Finset.mem_product.mp he).1 _
    (Finset.mem_product.mp he).2)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
  simp [sz,sq]

theorem losses (hq : 0 < q) (hu : q ≤ Cut.cap) (hp : sz P ≤ q^(-(1:ℝ)/100)) :
    sz P * q^(1/4:ℝ) + sz P^2 * q^(1/10:ℝ) ≤ q^(1/20:ℝ) ∧
    sz P^2 * q^2000 ≤ q^1999 := by
  have hp' := pow_le_pow_left₀ (Count.nn P) hp 2
  rw [← Real.rpow_mul_natCast hq.le,show -(1:ℝ)/100 * ↑(2:ℕ) = -(1:ℝ)/50 by norm_num] at hp'
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hq.le (1/4:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hq.le (1/10:ℝ))
    rw [← Real.rpow_add hq] at h₁ h₂
    have h₃ := Cut.decay hq hu (by norm_num : (1:ℝ)/20 + 1/160 ≤ -1/100 + 1/4)
    have h₄ := Cut.decay hq hu (by norm_num : (1:ℝ)/20 + 1/160 ≤ -1/50 + 1/10)
    linarith only [h₁,h₂,h₃,h₄,Real.rpow_nonneg hq.le (1/20:ℝ)]
  apply (mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ q^2000)).trans
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans Cut.capSmall).trans (by norm_num))
    (by norm_num)

theorem clearRows (hq : 0 < q) (hu : q ≤ Cut.cap)
    (h : ColumnSetting J A B R N q) (hp : P ⊆ B) (hl : sz P ≤ q^(-(1:ℝ)/100))
    (hf : ∀ p ∈ B, ∀ r ∈ B, ∀ T ⊆ R, (∀ a ∈ T, flag J B N q p r a) →
      sz T ≤ q^(1/10:ℝ)*sz R) :
    ∃ E ⊆ R, sz E ≤ q^(1/20:ℝ)*sz R ∧
    ∀ a ∈ R \ E, (∀ p ∈ P, ¬J.Adj a p) ∧ ∀ p ∈ P, ∀ r ∈ P, ¬ flag J B N q p r a := by
  let F := fun p r => R.filter (flag J B N q p r)
  let D := P.biUnion (fun p => trace J p R)
  let H := (P ×ˢ P).biUnion (fun e => F e.1 e.2)
  have hD : D ⊆ R := Finset.biUnion_subset.mpr (fun _ _ => Count.traceSub ..)
  have hH : H ⊆ R := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
  have hd : sz D ≤ sz P*(q^(1/4:ℝ)*sz R) := by
    apply (Count.biBound ..).trans
    exact (Finset.sum_le_sum (fun p hp' => h.col_degree _ (hp hp'))).trans_eq (by simp [sz])
  have hh : sz H ≤ sz P^2*(q^(1/10:ℝ)*sz R) := pairUnion F P
    (fun p hp' r hr => hf _ (hp hp') _ (hp hr) _ (Finset.filter_subset _ _)
      (fun _ ha => (Finset.mem_filter.mp ha).2))
  refine ⟨D ∪ H,Finset.union_subset hD hH,?_,?_⟩
  · apply (Count.unionBound _ _).trans
    linarith only [hd,hh,mul_le_mul_of_nonneg_right (losses hq hu hl).1 (Count.nn R)]
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  constructor
  · intro p hp he
    exact hn (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨p,hp,Finset.mem_filter.mpr ⟨ha,he.symm⟩⟩))
  intro p hp r hr he
  exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,Finset.mem_filter.mpr ⟨ha,he⟩⟩))

end SixVertexEH.Profile
end
end

-- Source PTrim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}


theorem clearColumns (hq : 0 < q) (hu : q ≤ Cut.cap)
    (hl : sz P ≤ q^(-(1:ℝ)/100)) (J : SimpleGraph V) (U : Finset V) (N : ℕ) :
    ∃ W ⊆ U, sz (U \ W) ≤ q^1999*N ∧
      ∀ p ∈ P, ∀ r ∈ P, (bothSet J p r W).Nonempty → q^2000*N ≤ sz (bothSet J p r U) := by
  let F := fun p r => if sz (bothSet J p r U) < q^2000*N then bothSet J p r U else ∅
  let D := (P ×ˢ P).biUnion (fun e => F e.1 e.2)
  have hf (p) (_ : p ∈ P) (r) (_ : r ∈ P) : sz (F p r) ≤ q^2000*N := by
    unfold F
    split
    · exact le_of_lt (by assumption)
    rw [show sz (∅ : Finset V) = 0 by simp [sz]]
    positivity
  refine ⟨U \ D,Finset.sdiff_subset,?_,?_⟩
  · have h : U \ (U \ D) ⊆ D := by
      intro a ha
      obtain ⟨ha,h⟩ := Finset.mem_sdiff.mp ha
      exact Classical.byContradiction fun hn => h (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
    apply ((Count.mono h).trans (pairUnion F P hf)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (losses hq hu hl).2 (Nat.cast_nonneg N)
  rintro p hp r hr ⟨z,hz⟩
  by_contra! ht
  have h : z ∈ F p r := by
    rw [show F p r = bothSet J p r U from ite_eq_left ht]
    exact bothMono J p r Finset.sdiff_subset hz
  exact (Finset.mem_sdiff.mp (common hz).1).2 (Finset.mem_biUnion.mpr
    ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,h⟩)

theorem good (hq : 0 < q) (hu : q ≤ Cut.cap)
    (h : ColumnSetting J A B R N q) (hl : sz P ≤ q^(-(1:ℝ)/100))
    (hn : ∀ p ∈ P, ¬J.Adj a p)
    (hf : ∀ p ∈ P, ∀ r ∈ P, ¬ flag J B N q p r a) :
    ∃ W, GoodRow J B P W a N q := by
  obtain ⟨W,hw,hc,hh⟩ := clearColumns hq hu hl J (trace J a B) N
  refine ⟨W,hw,Finset.disjoint_left.mpr (fun p hp he => hn p hp (Finset.mem_filter.mp he).2),
    hc,?_⟩
  intro p hp r hr hpr
  dsimp only
  refine ⟨?_,?_,fun he _ hz _ hx _ hy => third h.excluded (hn _ hp) (hn _ hr) hw he hz hx hy⟩
  · intro he
    by_contra! hc
    apply hf p hp r hr
    refine ⟨hpr,hn _ hp,hn _ hr,fun he' => (he he').elim,fun _ => ?_⟩
    exact ⟨hc.1.le.trans (Count.shrink J (bothMono J p r hw) (onlyMono J p r hw)),
      hc.2.le.trans (Count.shrink J (bothMono J p r hw) (onlyMono J r p hw))⟩
  intro he hz
  by_contra! hc
  apply hf p hp r hr
  exact ⟨hpr,hn _ hp,hn _ hr,fun _ => ⟨hh p hp r hr hz,
    hc.le.trans (Count.shrink J (onlyMono J p r hw) (onlyMono J r p hw))⟩,
    fun he' => (he' he).elim⟩

end SixVertexEH.Profile
namespace SixVertexEH
open Profile

/-- Lemma 14.7. Remove a small exceptional set of rows and a few columns per row. -/
theorem lem_14_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ P ⊆ B, sz P ≤ q ^ (-(1 : ℝ) / 100) →
    ∃ E ⊆ R, sz E ≤ q ^ ((1 : ℝ) / 20) * sz R ∧
      ∀ a ∈ R \ E, ∃ W, GoodRow J B P W a N q := by
  obtain ⟨c,hc,hc',hh⟩ := pairBound
  refine ⟨c,hc,?_⟩
  intro q hq hu n J A B R N h he P hp hl
  have hu' := hu.trans hc'
  obtain ⟨E,hs,hw,hf⟩ := clearRows hq hu' h hp hl (hh q hq hu n J A B R N h he)
  refine ⟨E,hs,hw,?_⟩
  intro a ha
  obtain ⟨hn,hg⟩ := hf a (by simp only [Finset.mem_sdiff] at ha ⊢; exact ha)
  exact good hq hu' h hl hn hg

end SixVertexEH
end
end

-- Source ZClean.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}


theorem dry (hp : P ⊆ B) (hu : U ⊆ B) (hd : 0 < δ) (ht : 0 < τ)
    (hh : h ≤ q^100*δ*δ) (hn : ¬ThinIn J B k δ (q^100)) :
    ∃ L ⊆ U, sz (U \ L) ≤ sz P * (k*τ) ∧
      ∀ p ∈ P, ∀ S ⊆ trace J p L, bd J L p S ≤ h → sz S < δ ∨ τ < sz S := by
  let ν := fun a => if a ∈ P then (1:ℝ) else 0
  have hv (a) (_ : a ∈ B) : 0 ≤ ν a := by unfold ν; split <;> norm_num
  obtain ⟨L,hl,D,hc,hf,hd',hl'⟩ := terminal hu hv hd τ h 1 J
  have he (p) : sz (D p) ≤ k*τ :=
    markSize (hc p).choose_spec hd ht (by positivity) hh hn
  have hs : U \ L ⊆ P.biUnion D := by
    intro a ha
    by_contra hn
    have hz : flags B ν D a = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      by_cases hd : a ∈ D p
      · have h : p ∉ P := fun hp => hn (Finset.mem_biUnion.mpr ⟨p,hp,hd⟩)
        simp [ν,h]
      simp [hd]
    linarith only [hd' _ ha,hz]
  have hz (a) (ha : a ∈ L) (p) (hp' : p ∈ P) : a ∉ D p := by
    intro hd
    have hh (b) (hb : b ∈ B) : 0 ≤ if a ∈ D b then ν b else 0 := by
      split
      · exact hv _ hb
      exact le_rfl
    have he := Finset.single_le_sum (f:=fun b => if a ∈ D b then ν b else 0) hh (hp hp')
    rw [ite_eq_left hd,show ν p = 1 by simp [ν,hp']] at he
    exact (hl' _ ha).not_ge he
  refine ⟨L,hl,?_,?_⟩
  · exact ((Count.mono hs).trans (Count.biBound ..)).trans
      ((Finset.sum_le_sum (fun p _ => he p)).trans_eq (by simp [sz]))
  intro p hp S hs hb
  have h : S \ D p = S := by
    apply Finset.Subset.antisymm Finset.sdiff_subset
    exact fun a ha => Finset.mem_sdiff.mpr ⟨ha,hz a (Count.traceSub _ _ _ (hs ha)) p hp⟩
  simpa only [h] using hf p S hs hb

theorem minimize (hl : sz L ≤ m) (hs : 0 < s)
    (hf : ∀ p ∈ P, ∀ S ⊆ trace J p L, bd J L p S ≤ s*m → sz S < δ ∨ τ < sz S) :
    (∀ p ∈ P, sz (trace J p L) < δ) ∨
    ∃ p ∈ P, ∃ C ⊆ trace J p L, τ < sz C ∧
      ∀ r ∈ P, ∀ S ⊆ trace J r L, δ ≤ sz S → score J L p s C ≤ score J L r s S := by
  rcases bestOrSmall J L P (fun _ => ∅) τ s with h|⟨p,C,h⟩
  · left
    have hn := (Count.nn L).trans hl
    intro p hp
    have h₁ := hf p hp _ (Finset.Subset.refl _) ((bdAll ..).le.trans (by positivity))
    exact h₁.resolve_right (show sz (trace J p L) ≤ τ by simpa using h p hp).not_gt
  refine Or.inr ⟨p,h.1,C,h.2.1,by simpa using h.2.2.1,?_⟩
  intro r hr S ht hd
  by_contra! hn
  have hf' : Stable J L r δ τ (s*m) ∅ := by
    intro X hx hh
    simpa using hf r hr X hx hh
  exact strictDrop h hl hs hr ht hf' (by simpa using hd) hn

end SixVertexEH.Profile
end
end

-- Source ZBorder.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}


theorem charge (hs : S ⊆ trace J r C)
    (h : score J L p s C ≤ score J L r s S) :
    s * sz (C \ S) ≤ (cross J S (trace J r L \ trace J p L):ℝ) +
      cross J S (trace J r C \ S) := by
  let X := trace J r L \ trace J p L
  let Y := trace J r C \ S
  let Z := trace J p L \ C
  have hs' := hs.trans (Count.traceSub ..)
  have h₁ : trace J r L \ S ⊆ (X ∪ Y) ∪ Z := by
    intro a ha
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
    by_cases h' : a ∈ trace J p L
    · by_cases ha' : a ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨ha',(Finset.mem_filter.mp ha).2⟩,hn⟩))
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h',ha'⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h'⟩))
  have h₂ : bd J L r S ≤ (cross J S (X ∪ Y):ℝ) + cross J C Z :=
    splitCross (Finset.Subset.refl _) hs' h₁
  have h₃ : (cross J S (X ∪ Y):ℝ) ≤ (cross J S X:ℝ) + cross J S Y :=
    splitCross (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.Subset.refl _)
  rw [Count.sub hs']
  change s * sz C + (cross J C Z:ℝ) ≤ s * sz S + bd J L r S at h
  change _ ≤ (cross J S X:ℝ) + cross J S Y
  linarith only [h,h₂,h₃]

def Boundary (J : SimpleGraph V) (L P C : Finset V) (p : V) (δ s : ℝ) :=
  ∀ r ∈ P, ∀ S ⊆ trace J r C, δ ≤ sz S →
    s * sz (C \ S) ≤ (cross J S (trace J r L \ trace J p L):ℝ) +
      cross J S (trace J r C \ S)

theorem localMin (hj : ColumnSetting J A B R N q) (he : ProfileExclusions J A B N q)
    (hq : 0 < q) (hp : P ⊆ B) (hu : U ⊆ B) (hd : 0 < δ) (ht : δ < τ)
    (hh : 0 < h) (hh' : h ≤ q^100 * δ^2) (hd' : q^50 ≤ δ) :
    ∃ L ⊆ U, sz (U \ L) < 2*cutLength q 1000*(sz P + 1)*τ*N ∧
      ((∀ p ∈ P, sz (trace J p L) < δ*N) ∨
       ∃ p ∈ P, ∃ C ⊆ trace J p L, τ*N < sz C ∧ Boundary J L P C p (δ*N) (h*N)) := by
  let k := cutLength q 1000
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hj.positive
  have ht' := hd.trans ht
  have h₁ : h*N*N ≤ q^100 * (δ*N) * (δ*N) := by
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (N:ℝ))]
  have h₂ : ¬ThinIn J B k (δ*N) (q^100) :=
    fun hw => he.2 (Inc.liftThin hw (Finset.Subset.refl _) (mul_le_mul_of_nonneg_right hd' hn.le))
  obtain ⟨L,hl,hw,hf⟩ := dry hp hu (mul_pos hd hn) (mul_pos ht' hn) h₁ h₂
  have hl' : sz L ≤ (N:ℝ) := (Count.mono (hl.trans hu)).trans (Nat.cast_le.mpr hj.bound)
  have hk : 0 < (k:ℝ) := by
    exact lt_of_lt_of_le (by positivity : 0 < q^(-(1:ℝ)/1000)) (Nat.le_ceil _)
  refine ⟨L,hl,hw.trans_lt ?_,?_⟩
  · have hp' := Count.nn P
    change _ < 2*(k:ℝ)*(sz P + 1)*τ*N
    linarith only [show 0 < (k:ℝ)*τ*N by positivity,show 0 ≤ sz P*(k:ℝ)*τ*N by positivity]
  rcases minimize hl' (mul_pos hh hn) hf with h|⟨p,hp,C,hc,hw,hm⟩
  · exact Or.inl h
  refine Or.inr ⟨p,hp,C,hc,hw,?_⟩
  intro r hr S hs hd
  exact charge hs (hm r hr S (hs.trans (Count.traceMono J r (hc.trans (Count.traceSub ..)))) hd)

end SixVertexEH.Profile
end
end

-- Source ZEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Profile

/-- Lemma 14.8. Joint boundary minimization over a probe and its retained support.
The special case r = p has empty first summand. -/
theorem lem_14_8 :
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
          cross J S (trace J r C \ S)) := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro q hq _ n J A B R N hj he P hp _ a _ W hw U hu P' hp' δ τ h hd ht hh hb hl
  have hU := hu.trans (hw.1.trans (Count.traceSub ..))
  obtain ⟨L,hL,hs,hm⟩ := localMin hj he hq (hp'.trans hp) hU hd ht hh hb hl
  have diff (X Y : Finset (Fin n)) :
      @SDiff.sdiff (Finset (Fin n)) (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) X Y =
      X \ Y := by ext; simp only [Finset.mem_sdiff]
  rw [diff] at hs
  refine ⟨L,hL,hs,hm.imp_right ?_⟩
  rintro ⟨p,hp,C,hc,ht,hb⟩
  refine ⟨p,hp,C,hc,ht,?_⟩
  intro r hr S hs hw
  have hg := hb r hr S hs hw
  simp only [diff] at hg
  exact hg

end SixVertexEH
end
end

-- Source ARules.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


structure Rules (J : SimpleGraph V) (P W : Finset V) (m ε : ℝ) : Prop where
  size : sz W ≤ m
  absent : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → ¬J.Adj p r →
    (cross J (bothSet J p r W) (onlySet J p r W):ℝ) ≤ ε ∨
    (cross J (bothSet J p r W) (onlySet J r p W):ℝ) ≤ ε
  edge : ∀ p ∈ P, ∀ r ∈ P, J.Adj p r → (bothSet J p r W).Nonempty →
    (cross J (onlySet J p r W) (onlySet J r p W):ℝ) ≤ ε
  force : ∀ p ∈ P, ∀ r ∈ P, J.Adj p r →
    ∀ z ∈ bothSet J p r W, ∀ x ∈ onlySet J p r W, ∀ y ∈ W, ¬J.Adj p y → ¬J.Adj r y →
      J.Adj x y → J.Adj z x ∨ J.Adj z y

theorem rules (h : ColumnSetting J A B R N q) (hw : GoodRow J B P W a N q) :
    Rules J P W N (q^2000*(N:ℝ)^2) := by
  refine ⟨(Count.mono (hw.1.trans (Count.traceSub ..))).trans (Nat.cast_le.mpr h.bound),
    fun p hp r hr hn => (hw.2.2.2 p hp r hr hn).1,
    fun p hp r hr he => (hw.2.2.2 p hp r hr he.ne).2.1 he,?_⟩
  intro p hp r hr he z hz x hx y hy hpy hry
  apply (hw.2.2.2 p hp r hr he.ne).2.2 he z hz x hx y
  refine Finset.mem_sdiff.mpr ⟨hy,?_⟩
  intro hn
  rcases Finset.mem_union.mp hn with hn|hn
  · exact hpy (Finset.mem_filter.mp hn).2
  exact hry (Finset.mem_filter.mp hn).2

theorem inBoth (hz : z ∈ W) (hp : J.Adj p z) (hr : J.Adj r z) : z ∈ bothSet J p r W :=
  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hz,hp⟩,Finset.mem_filter.mpr ⟨hz,hr⟩⟩

theorem inOnly (hz : z ∈ W) (hp : J.Adj p z) (hr : ¬J.Adj r z) : z ∈ onlySet J p r W :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hz,hp⟩,fun h => hr (Finset.mem_filter.mp h).2⟩

theorem absentBit (hz : z ∈ X \ trace J p X) : ¬ J.Adj p z := by
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
  exact fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)

theorem fullTrace (h : C ⊆ trace J p L) : trace J p C = C := by
  exact Finset.Subset.antisymm (Count.traceSub ..) fun a ha =>
    Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp (h ha)).2⟩

theorem emptyCross (J : SimpleGraph V) (X : Finset V) : cross J X ∅ = 0 := by simp [cross]

theorem volume (J : SimpleGraph V) (X Y : Finset V) : (cross J X Y:ℝ) ≤ sz X * sz Y :=
  Count.upper (fun _ _ => Count.mono (Count.traceSub ..))

def splits (J : SimpleGraph V) (C : Finset V) (θ : ℝ) (r : V) :=
  θ ≤ sz (trace J r C) ∧ θ ≤ sz (C \ trace J r C)

theorem notSelf (hc : C ⊆ trace J p L) (ht : 0 < θ) : ¬ splits J C θ p := by
  intro h
  have he := h.2
  rw [fullTrace hc,Finset.sdiff_self,show sz (∅ : Finset V) = 0 by simp [sz]] at he
  exact ht.not_ge he

end SixVertexEH.Profile
end
end

-- Source AForce.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem comparisons (hp : p ∈ P) (hc : C ⊆ trace J p L)
    (hb : Boundary J L P C p δ s) (hs : 0 < s) (hd : δ ≤ θ)
    (hr : r ∈ P) (ht : splits J C θ r) :
    s*θ ≤ (cross J (trace J r C) (C \ trace J r C):ℝ) ∧
    s*θ ≤ (cross J (trace J r C) (onlySet J r p L):ℝ) := by
  have hm := mul_le_mul_of_nonneg_left ht.2 hs.le
  have h₁ := hb p hp (trace J r C) (by rw [fullTrace hc]; exact Count.traceSub ..) (hd.trans ht.1)
  have h₂ := hb r hr (trace J r C) (by rfl) (hd.trans ht.1)
  rw [Finset.sdiff_self,emptyCross,Nat.cast_zero,zero_add,fullTrace hc] at h₁
  rw [Finset.sdiff_self,emptyCross,Nat.cast_zero,add_zero] at h₂
  exact ⟨hm.trans h₁,hm.trans h₂⟩

theorem splitEdge (h : Rules J P W m ε) (hl : L ⊆ W) (hc : C ⊆ trace J p L)
    (hp : p ∈ P) (hr : r ∈ P) (hpr : p ≠ r)
    (h₁ : ε < (cross J (trace J r C) (C \ trace J r C):ℝ))
    (h₂ : ε < (cross J (trace J r C) (onlySet J r p L):ℝ)) : J.Adj p r := by
  by_contra hn
  have hx : trace J r C ⊆ bothSet J p r W := by
    intro a ha
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha,he'⟩ := Finset.mem_filter.mp (hc ha)
    exact inBoth (hl ha) he' he
  have hy : C \ trace J r C ⊆ onlySet J p r W := by
    intro a ha
    obtain ⟨ha',he⟩ := Finset.mem_filter.mp (hc (Finset.mem_sdiff.mp ha).1)
    exact inOnly (hl ha') he (absentBit ha)
  rcases h.absent p hp r hr hpr hn with h'|h'
  · exact h₁.not_ge ((Count.shrink J hx hy).trans h')
  exact h₂.not_ge ((Count.shrink J hx (onlyMono J r p hl)).trans h')

theorem splitConsequences (h : Rules J P W m ε) (hl : L ⊆ W) (hc : C ⊆ trace J p L)
    (he : E ⊆ P) (hp : p ∈ E) (hb : Boundary J L E C p δ s)
    (hs : 0 < s) (hd : δ ≤ θ) (ht : 0 < θ) (hh : ε < s*θ)
    (hr : r ∈ E) (hm : splits J C θ r) :
    J.Adj p r ∧ s*θ ≤ (cross J (trace J r C) (onlySet J r p L):ℝ) := by
  have hpr : p ≠ r := fun e => notSelf hc ht (e.symm ▸ hm)
  obtain ⟨h₁,h₂⟩ := comparisons hp hc hb hs hd hr hm
  exact ⟨splitEdge h hl hc (he hp) (he hr) hpr (hh.trans_le h₁) (hh.trans_le h₂),h₂⟩

theorem exitWidth (hm : 0 < m) (hx : sz X ≤ m) (he : α*m ≤ (cross J X Y:ℝ)) :
    α ≤ sz Y := by
  apply le_of_mul_le_mul_right _ hm
  exact (he.trans (volume ..)).trans
    ((mul_le_mul_of_nonneg_right hx (Count.nn Y)).trans_eq (mul_comm _ _))

end SixVertexEH.Profile
end
end

-- Source ATriples.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


/-- Fix an endpoint. Every pair from its neighbors in Y and the set Z
is covered either at the fixed endpoint or by an edge from Y to Z. -/
theorem triplesAt (ha : ∀ y ∈ Y, J.Adj a y → ∀ z ∈ Z, J.Adj a z ∨ J.Adj y z) :
    (degIn J a Y:ℝ) * sz Z ≤ (degIn J a Z:ℝ) * sz Y + cross J Y Z := by
  have h₁ (y) (hy : y ∈ trace J a Y) :
      sz Z - (degIn J a Z:ℝ) ≤ (degIn J y Z:ℝ) := by
    have h : Z ⊆ trace J a Z ∪ trace J y Z := by
      intro z hz
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      rcases ha y hy he z hz with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩)
    change sz Z - sz (trace J a Z) ≤ sz (trace J y Z)
    linarith only [(Count.mono h).trans (Count.unionBound ..)]
  have h₂ := (Count.lower h₁).trans (Count.crossMono J (Count.traceSub ..) Z)
  have h₃ := mul_le_mul_of_nonneg_right (Count.mono (Count.traceSub J a Y)) (Count.nn (trace J a Z))
  change sz (trace J a Y) * sz Z ≤ sz (trace J a Z) * sz Y + cross J Y Z
  change sz (trace J a Y) * (sz Z - sz (trace J a Z)) ≤ _ at h₂
  linarith only [h₂,h₃]

theorem triples (h : ∀ x ∈ X, ∀ y ∈ Y, J.Adj x y → ∀ z ∈ Z, J.Adj x z ∨ J.Adj y z) :
    (cross J X Y:ℝ)*sz Z ≤ (cross J X Z:ℝ)*sz Y + sz X*cross J Y Z := by
  have hh := Finset.sum_le_sum (fun x hx => triplesAt (h x hx))
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,
    ← Count.sumDegree,← Count.sumDegree] at hh
  exact hh

theorem tripleCap (h : ∀ x ∈ X, ∀ y ∈ Y, J.Adj x y → ∀ z ∈ Z, J.Adj x z ∨ J.Adj y z)
    (hx : sz X ≤ m) (hy : sz Y ≤ m) (hz : α ≤ sz Z)
    (h₁ : (cross J X Z:ℝ) ≤ ε) (h₂ : (cross J Y Z:ℝ) ≤ ε) :
    (cross J X Y:ℝ)*α ≤ 2*ε*m := by
  have he := le_trans (Nat.cast_nonneg _) h₁
  refine ((mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans (triples h)).trans ?_
  exact (add_le_add (mul_le_mul h₁ hy (Count.nn _) he)
    (mul_le_mul hx h₂ (Nat.cast_nonneg _) ((Count.nn _).trans hx))).trans_eq (by ring)

theorem coverUnion {I : Type} (F : I → Finset V) (K : Finset I)
    (h : X ⊆ S ∪ K.biUnion F) (hf : ∀ i ∈ K, (cross J (F i) Y:ℝ) ≤ ε) :
    (cross J X Y:ℝ) ≤ (cross J S Y:ℝ) + sz K * ε := by
  have h' : edges J X Y ⊆ edges J S Y ∪ K.biUnion (fun i => edges J (F i) Y) := by
    intro e he
    obtain ⟨he,ha⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    rcases Finset.mem_union.mp (h hx) with he|he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hy⟩,ha⟩)
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hy⟩,ha⟩⟩)
  have h₁ := (Finset.card_le_card h').trans (Finset.card_union_le _ _)
  have h₂ : (cross J X Y:ℝ) ≤ (cross J S Y:ℝ) + sz (K.biUnion (fun i => edges J (F i) Y)) := by
    change (↑(edges J X Y).card:ℝ) ≤ ↑(edges J S Y).card + ↑(K.biUnion (fun i => edges J (F i) Y)).card
    exact_mod_cast h₁
  have hu := Finset.card_biUnion_le (s:=K) (t:=fun i => edges J (F i) Y)
  have hw : sz (K.biUnion (fun i => edges J (F i) Y)) ≤ ∑ i ∈ K, (cross J (F i) Y:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hu
  apply h₂.trans
  exact add_le_add le_rfl (hw.trans ((Finset.sum_le_sum hf).trans_eq (by simp [sz])))

end SixVertexEH.Profile
end
end

-- Source AWitness.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem missingEdges (h : Rules J P W m ε)
    (hp : p ∈ P) (hb : b ∈ P) (hr : r ∈ P)
    (hpb : J.Adj p b) (hpr : J.Adj p r) (hbr : J.Adj b r)
    (h₁ : (bothSet J p b W).Nonempty) (h₂ : (bothSet J p r W).Nonempty)
    (h₃ : (bothSet J b r W).Nonempty)
    (hx : X ⊆ bothSet J p b W) (hy : Y ⊆ onlySet J b p W)
    (hz : Z ⊆ bothSet J p r W) (hz' : Z ⊆ onlySet J r b W)
    (ha : 0 < α) (hl : α ≤ sz Z) :
    (cross J (X \ trace J r X) Y:ℝ) ≤ ε + 2*ε*m/α := by
  let U := X \ trace J r X
  let V' := Y \ trace J r Y
  have hu (x) (hx' : x ∈ U) := common (hx (Finset.mem_sdiff.mp hx').1)
  have hv (y) (hy' : y ∈ V') := sole (hy (Finset.mem_sdiff.mp hy').1)
  have hu₁ : U ⊆ onlySet J p r W :=
    fun x h => inOnly (hu x h).1 (hu x h).2.1 (absentBit h)
  have hu₂ : U ⊆ onlySet J b r W :=
    fun x h => inOnly (hu x h).1 (hu x h).2.2 (absentBit h)
  have hv₁ : trace J r Y ⊆ onlySet J r p W := by
    intro y hy'
    obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy'
    obtain ⟨hw,_,hn⟩ := sole (hy hy')
    exact inOnly hw he hn
  have hz₁ : Z ⊆ onlySet J p b W :=
    fun z h => inOnly (common (hz h)).1 (common (hz h)).2.1 (sole (hz' h)).2.2
  have ha₁ := (Count.shrink J hu₁ hv₁).trans (h.edge _ hp _ hr hpr h₂)
  have ha₂ := (Count.shrink J hu₂ hz').trans (h.edge _ hb _ hr hbr h₃)
  have ha₃ : (cross J V' Z:ℝ) ≤ ε := by
    rw [Count.swap]
    exact (Count.shrink J hz₁ (Finset.sdiff_subset.trans hy)).trans (h.edge _ hp _ hb hpb h₁)
  have hb' : (cross J U V':ℝ) ≤ 2*ε*m/α := by
    rw [le_div_iff₀ ha]
    have hs : U ⊆ W := fun x h => (hu x h).1
    have ht : V' ⊆ W := fun y h => (hv y h).1
    refine tripleCap ?_ ((Count.mono hs).trans h.size) ((Count.mono ht).trans h.size) hl ha₂ ha₃
    intro x hx' y hy' he z hz'
    exact (h.force _ hp _ hr hpr _ (hz hz') _ (hu₁ hx') _ (hv y hy').1
      (hv y hy').2.2 (absentBit hy') he).imp (fun h => h.symm) (fun h => h.symm)
  have hs : Y ⊆ trace J r Y ∪ V' := by
    intro y hy
    by_cases he : y ∈ trace J r Y
    · exact Finset.mem_union_left _ he
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,he⟩)
  exact (splitCross (Finset.Subset.refl U) (Finset.Subset.refl U) hs).trans (add_le_add ha₁ hb')

end SixVertexEH.Profile
end
end

-- Source AShare.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


/-- The witness set is taken in the first minimizing set, before the
second minimization. The exits are taken in the second surviving set G. -/
theorem shared (h : Rules J P W m ε) (hm : 0 < m)
    (hp : p ∈ P) (hb : b ∈ P) (he : E ⊆ P)
    (hpb : J.Adj p b) (hadj : ∀ r ∈ E, J.Adj p r ∧ J.Adj b r)
    (hl : L ⊆ W) (hc : C ⊆ trace J p L) (hg : G ⊆ C) (hd : D ⊆ trace J b G)
    (hn : D.Nonempty) (hr : ∀ r ∈ E, (trace J r D).Nonempty)
    (hstart : β ≤ (cross J (trace J b C) (onlySet J b p L):ℝ))
    (hexit : ∀ r ∈ E, α ≤ sz (onlySet J r b G)) (ha : 0 < α)
    (hw : γ*m + sz E*(ε + 2*ε*m/α) ≤ β) :
    ∃ T ⊆ trace J b C, γ ≤ sz T ∧ ∀ r ∈ E, Full J r T := by
  let X := trace J b C
  let Y := onlySet J b p L
  let T := X.filter (fun t => ∀ r ∈ E, J.Adj r t)
  have hs : T ⊆ X := Finset.filter_subset _ _
  have hx : X ⊆ bothSet J p b W := by
    intro t ht
    obtain ⟨ht,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp (hc ht)
    exact inBoth (hl ht) hp hb
  have hy : Y ⊆ onlySet J b p W := onlyMono J b p hl
  have hd' : D ⊆ X := hd.trans (Count.traceMono J b hg)
  have hh : (bothSet J p b W).Nonempty := hn.mono (hd'.trans hx)
  let F := fun r => X \ trace J r X
  have hf (r) (hr' : r ∈ E) : (cross J (F r) Y:ℝ) ≤ ε + 2*ε*m/α := by
    obtain ⟨a,ha'⟩ := hr r hr'
    obtain ⟨ha',hra⟩ := Finset.mem_filter.mp ha'
    obtain ⟨ha'',hpa,hba⟩ := common (hx (hd' ha'))
    have h₁ : onlySet J r b G ⊆ bothSet J p r W := by
      intro z hz
      obtain ⟨hz,hrz,_⟩ := sole hz
      obtain ⟨hz,hpz⟩ := Finset.mem_filter.mp (hc (hg hz))
      exact inBoth (hl hz) hpz hrz
    have h₂ := onlyMono J r b (hg.trans (hc.trans ((Count.traceSub ..).trans hl)))
    exact missingEdges h hp hb (he hr') hpb (hadj r hr').1 (hadj r hr').2 hh
      ⟨a,inBoth ha'' hpa hra⟩ ⟨a,inBoth ha'' hba hra⟩ hx hy h₁ h₂ ha (hexit r hr')
  have hcov : X ⊆ T ∪ E.biUnion F := by
    intro t ht
    by_cases h : ∀ r ∈ E, J.Adj r t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h⟩)
    push Not at h
    obtain ⟨r,hr,hn⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,hr,
      Finset.mem_sdiff.mpr ⟨ht,fun e => hn (Finset.mem_filter.mp e).2⟩⟩)
  have hY : Y ⊆ W := fun _ h => (sole (hy h)).1
  have he' := hstart.trans (coverUnion F E hcov hf)
  have hc' : γ*m ≤ (cross J T Y:ℝ) := by linarith only [he',hw]
  refine ⟨T,hs,?_,fun r hr a ht => (Finset.mem_filter.mp ht).2 r hr⟩
  rw [Count.swap] at hc'
  exact exitWidth hm ((Count.mono hY).trans h.size) hc'

end SixVertexEH.Profile
end
end

-- Source ADirection.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


set_option maxHeartbeats 650000 in
theorem direction (h : Rules J P W m ε) (hb : b ∈ P) (hu : u ∈ P) (hbu : J.Adj b u)
    (hg : G ⊆ W) (hd : D ⊆ trace J b G) (hf : Boundary J G K D b δ s)
    (hr : r ∈ K) (hs : 0 < s) (hδ : δ ≤ θ) (hu' : θ ≤ sz (trace J u D))
    (ht : T ⊆ W) (htb : Full J b T) (htr : Full J r T) (htu : Full J u T)
    (hγ : γ ≤ sz T) (hγ' : 0 < γ)
    (he : (cross J (bothSet J r u W) (onlySet J r u W):ℝ) ≤ ε)
    (hgap : 2*ε*m < (s*θ-2*ε)*γ) :
    sz (onlySet J r u D) < θ := by
  let S := onlySet J r u D
  let V' := onlySet J r b G
  let Y := V' \ trace J u V'
  have hd' := hd.trans (Count.traceSub ..)
  have hs₁ : S ⊆ onlySet J r u W := onlyMono J r u (hd'.trans hg)
  have hs₂ : S ⊆ onlySet J b u W := by
    intro x hx
    obtain ⟨hx,_,hu⟩ := sole hx
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp (hd hx)
    exact inOnly (hg hx) hb hu
  have hy (y) (hy : y ∈ Y) := sole (Finset.mem_sdiff.mp hy).1
  have hy₁ : Y ⊆ onlySet J r u W :=
    fun y he => inOnly (hg (hy y he).1) (hy y he).2.1 (absentBit he)
  have ht' : T ⊆ bothSet J r u W := fun t h => inBoth (ht h) (htr t h) (htu t h)
  have hs₃ : trace J r D \ S ⊆ bothSet J r u W := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    have hu : x ∈ trace J u D := Classical.byContradiction fun h =>
      hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    exact bothMono J r u (hd'.trans hg) (Finset.mem_inter.mpr ⟨hx,hu⟩)
  have hv : trace J u V' ⊆ bothSet J r u W := by
    intro x hx
    obtain ⟨hx,hu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,hr,_⟩ := sole hx
    exact inBoth (hg hx) hr hu
  have bound {I O : Finset V} (hi : I ⊆ onlySet J r u W) (ho : O ⊆ bothSet J r u W) :
      (cross J I O:ℝ) ≤ ε := by
    rw [Count.swap]
    exact (Count.shrink J ho hi).trans he
  by_contra! hw
  have h₁ : θ ≤ sz (D \ S) := by
    apply hu'.trans
    apply Count.mono
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Count.traceSub _ _ _ hx,fun hn => (Finset.mem_sdiff.mp hn).2 hx⟩
  have hm := (mul_le_mul_of_nonneg_left h₁ hs.le).trans
    (hf r hr S Finset.sdiff_subset (hδ.trans hw))
  have h₂ : V' ⊆ trace J u V' ∪ Y := by
    intro x hx
    by_cases hh : x ∈ trace J u V'
    · exact Finset.mem_union_left _ hh
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hh⟩)
  have h₃ : (cross J S V':ℝ) ≤ ε + cross J S Y :=
    (splitCross (Finset.Subset.refl _) (Finset.Subset.refl _) h₂).trans
      (add_le_add (bound hs₁ hv) le_rfl)
  have h₄ : s*θ-2*ε ≤ (cross J S Y:ℝ) := by
    change s*θ ≤ (cross J S V':ℝ) + cross J S (trace J r D \ S) at hm
    linarith only [hm,h₃,bound hs₁ hs₃]
  apply hgap.not_ge
  have sx : S ⊆ W := fun _ h => (sole (hs₁ h)).1
  have sy : Y ⊆ W := fun _ h => (sole (hy₁ h)).1
  refine (mul_le_mul_of_nonneg_right h₄ hγ'.le).trans (tripleCap ?_
    ((Count.mono sx).trans h.size) ((Count.mono sy).trans h.size) hγ
    (bound hs₁ ht') (bound hy₁ ht'))
  intro x hx y hy' hxy t ht'
  exact (h.force _ hb _ hu hbu t (inBoth (ht ht') (htb t ht') (htu t ht')) _
    (hs₂ hx) _ (sy hy') (hy y hy').2.2 (absentBit hy') hxy).imp (fun h => h.symm) (fun h => h.symm)

end SixVertexEH.Profile
end
end
