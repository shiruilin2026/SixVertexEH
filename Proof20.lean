import Proof19

-- Source QScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {M : V → Finset (Quad V)} {f g : Quad V}


theorem cutUpper (hq : 0 < q) (hu : q ≤ Cut.cap) {r : ℝ} (hr : 0 ≤ r) :
    (⌈q^(-r)⌉₊:ℝ) ≤ 2*q^(-r) := by
  have h₁ := (hu.trans Cut.capSmall).trans (by norm_num : (1:ℝ)/16 ≤ 1)
  have h₂ : 1 ≤ q^(-r) := by
    simpa using (Real.rpow_le_rpow_of_exponent_ge hq h₁ (neg_nonpos.mpr hr))
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ q^(-r) by positivity),h₂]

theorem budget (hq : 0 < q) (hu : q ≤ Cut.cap) (hk : k = cutLength q 32) :
    (k:ℝ)*q + (k:ℝ)^2*(8*q^(3/20:ℝ)) < 1 := by
  have ht : (k:ℝ) ≤ 2*q^(-(1:ℝ)/32) := Cut.kBound hq hu hk
  have hl := Low.rootSmall hq hu
  have h₁ : (k:ℝ)*q ≤ 2*q^(1/16:ℝ) := by
    refine (mul_le_mul_of_nonneg_right ht hq.le).trans ?_
    rw [mul_assoc,← Real.rpow_add_one (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq
      ((hu.trans Cut.capSmall).trans (by norm_num)) (by norm_num)) (by norm_num)
  have h₂ : (k:ℝ)^2*(8*q^(3/20:ℝ)) ≤ 32*q^(1/16:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
      (by positivity : 0 ≤ 8*q^(3/20:ℝ))).trans
    rw [mul_pow,← Real.rpow_mul_natCast hq.le,mul_mul_mul_comm,← Real.rpow_add hq,
      show (2:ℝ)^2*8 = 32 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq
      ((hu.trans Cut.capSmall).trans (by norm_num)) (by norm_num)) (by norm_num)
  linarith only [h₁,h₂,hl]

theorem width (hq : 0 < q) (hu : q ≤ Cut.cap) (h : ColumnSetting J A B R N q)
    (ht : q^(1/10:ℝ)*sz R ≤ sz T) :
    q^(C+3)*sz A ≤ q^(C+1)*sz T / 2 := by
  have hl := (mul_le_mul_of_nonneg_left h.many (Real.rpow_nonneg hq.le (1/10:ℝ))).trans ht
  have hx := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hq.le (C+1))
  rw [← mul_assoc,← mul_assoc,← Real.rpow_add hq,← Real.rpow_add hq] at hx
  have hm : q^(C+3) ≤ 1/16*q^(C+1+1/10+1/4) := Cut.decay hq hu (by linarith)
  linarith only [hx,mul_le_mul_of_nonneg_right hm (Count.nn A),
    mul_nonneg (Real.rpow_nonneg hq.le (C+1)) (Count.nn T)]

end SixVertexEH.Marker
end
end

-- Source QChoose.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {M : V → Finset (Quad V)} {f g : Quad V}


theorem rowsPos (h : ColumnSetting J A B R N q) (hq : 0 < q) : 0 < sz R :=
  lt_of_lt_of_le (mul_pos (by positivity) (Count.pos h.nonempty)) h.many

theorem pick (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : T ⊆ R) (hl : q^(1/10:ℝ)*sz R ≤ sz T)
    (hm : ∀ a ∈ T, q^C*(N:ℝ)^4 ≤ sz (M a) ∧ ∀ f ∈ M a, ∀ i, f i ∈ trace J a B) :
    ∃ F : Fin (cutLength q 32) → Quad V, ∀ i,
      q^(C+3)*sz A ≤ sz (keep J B T M F i) := by
  have ht' : 0 < sz T := lt_of_lt_of_le (mul_pos (by positivity) (rowsPos h hq)) hl
  have hn := h.positive
  have hm' (a) (ha : a ∈ T) : 0 < sz (M a) := lt_of_lt_of_le (by positivity) (hm a ha).1
  have hb (a) (ha : a ∈ T) (f) (hf : f ∈ M a) (i) : f i ∈ B :=
    Count.traceSub J a B ((hm a ha).2 f hf i)
  have hb' (f) (hf : f ∈ T.biUnion M) (i) : f i ∈ B := by
    obtain ⟨a,ha,hf⟩ := Finset.mem_biUnion.mp hf
    exact hb a ha f hf i
  have hu' := rareMean hq hn (quadCount h.bound hb)
  have he := conflicts h hq ht hl ht' hm' hb'
  let k := cutLength q 32
  have hp := lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) k))
    (mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ)))) (budget hq hu rfl)
  obtain ⟨F,hF,hF'⟩ := cheap (fun _ _ => probNN M T _) (law ht' hm') _ _
    (fun a _ => by unfold rare; split <;> norm_num)
    (fun a _ b _ => div_nonneg (mul_nonneg (by norm_num) (massNN ..)) (massNN ..)) hp
  exact ⟨F,fun i => (width hq hu h hl).trans
    (keepSize ht' hn hq (fun a ha => (hm a ha).1) (hF i) (hF' i).1 (hF' i).2)⟩

theorem avoid {F : Fin k → Quad V} {i j : Fin k} (hij : i ≠ j)
    (ha : a ∈ keep J B T M F i) : ∀ t, F j t ∉ trace J a B := by
  obtain ⟨ha,_,hh⟩ := Finset.mem_filter.mp ha
  exact fun t he => hh _ hij (Finset.mem_filter.mpr ⟨ha,t,he⟩)

theorem memKeep {F : Fin k → Quad V} {i : Fin k} (ha : a ∈ keep J B T M F i) :
    a ∈ T ∧ F i ∈ M a := ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.1⟩

end SixVertexEH.Marker
namespace SixVertexEH
open Marker

/-- Lemma 14.3. Quadruples are functions on four positions. Repeated entries are allowed. -/
theorem lem_14_3 (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    ∀ R₀ ⊆ R, q ^ ((1 : ℝ) / 10) * sz R ≤ sz R₀ →
    ∀ M : Fin n → Finset (Fin 4 → Fin n),
    (∀ r ∈ R₀, q ^ C * (N : ℝ) ^ 4 ≤ sz (M r) ∧
      ∀ f ∈ M r, ∀ i, f i ∈ trace J r B) →
    (∀ r ∈ R₀, ∀ s ∈ R₀, (∃ f ∈ M r, ∀ i, f i ∉ trace J s B) →
      (∃ g ∈ M s, ∀ i, g i ∉ trace J r B) → ¬ J.Adj r s) →
    AntiIn J A (cutLength q 32) (q ^ (C + 3) * sz A) := by
  refine ⟨min C Cut.cap,lt_min hC Cut.capPos,?_⟩
  intro q hq hsmall n J A B R N h T ht hl M hm he
  have hu : q ≤ Cut.cap := hsmall.trans (min_le_right _ _)
  obtain ⟨F,hF⟩ := pick h hq hu ht hl hm
  let P := keep J B T M F
  have hs (i) : P i ⊆ T := fun _ ha => (memKeep ha).1
  have hw : 0 < q^(C+3)*sz A := mul_pos (by positivity) (Count.pos h.nonempty)
  refine ⟨P,⟨fun i => ⟨((hs i).trans ht).trans h.rows,Count.nonempty (hw.trans_le (hF i)),hF i⟩,
    ?_⟩,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact avoid hij ha 0 ((hm _ (hs j ha')).2 _ (memKeep ha').2 0)
  intro i j hij a ha b hb
  exact he a (hs i ha) b (hs j hb) ⟨F i,(memKeep ha).2,avoid hij.symm hb⟩
    ⟨F j,(memKeep hb).2,avoid hij ha⟩

end SixVertexEH
end
end

-- Source QPack.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- A row sees many edges of both indicated types for two probes. -/
def ExceptionalRow (J : SimpleGraph V) (B : Finset V) (N : ℕ) (p y r : V) (η : ℝ) : Prop :=
  let U := trace J r B
  let S := trace J y U
  let T := trace J p U
  η * (N : ℝ) ^ 2 ≤ (cross J (S ∩ T) (S \ T) : ℝ) ∧
  η * (N : ℝ) ^ 2 ≤ (cross J (S ∩ T) (T \ S) : ℝ)

namespace Marker
variable {J : SimpleGraph V} {B U : Finset V} {p y r : V} {f : Quad V} {N : ℕ} {D q : ℝ}

def pack : ((V × V) × (V × V)) ↪ Quad V where
  toFun a := ![a.1.1,a.1.2,a.2.1,a.2.2]
  inj' := by
    intro a b h
    exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (Prod.ext (congrFun h 2) (congrFun h 3))

def edges (J : SimpleGraph V) (X Y : Finset V) :=
  (X ×ˢ Y).filter (fun e => J.Adj e.1 e.2)

def side (J : SimpleGraph V) (p y : V) (U : Finset V) :=
  edges J (trace J y U ∩ trace J p U) (trace J y U \ trace J p U)

def marks (J : SimpleGraph V) (p y : V) (U : Finset V) :=
  (side J p y U ×ˢ side J y p U).map pack

theorem markCount (hq : 0 < q) (h : ExceptionalRow J B N p y r (q^D)) :
    q^(2*D)*(N:ℝ)^4 ≤ sz (marks J p y (trace J r B)) := by
  let U := trace J r B
  obtain ⟨h₁,h₂⟩ := h
  rw [Finset.inter_comm] at h₂
  have hl : q^D*(N:ℝ)^2 ≤ sz (side J p y U) := h₁
  have hr : q^D*(N:ℝ)^2 ≤ sz (side J y p U) := h₂
  have ht := mul_le_mul hl hr (by positivity) (Count.nn _)
  have he : sz (marks J p y U) = sz (side J p y U) * sz (side J y p U) := by
    simp only [marks,sz,Finset.card_map,Finset.card_product,Nat.cast_mul]
  change _ ≤ sz (marks J p y U)
  rw [he,show 2*D = D+D by ring,Real.rpow_add hq]
  exact le_trans (by apply le_of_eq; ring) ht

theorem bits {a b : V} (h : (a,b) ∈ side J p y U) :
    a ∈ U ∧ b ∈ U ∧ J.Adj y a ∧ J.Adj y b ∧ J.Adj p a ∧ ¬J.Adj p b ∧ J.Adj a b := by
  obtain ⟨h,he⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  obtain ⟨hay,hap⟩ := Finset.mem_inter.mp ha
  obtain ⟨hby,hbp⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨ha,hy⟩ := Finset.mem_filter.mp hay
  obtain ⟨hb,hy'⟩ := Finset.mem_filter.mp hby
  exact ⟨ha,hb,hy,hy',(Finset.mem_filter.mp hap).2,
    fun e => hbp (Finset.mem_filter.mpr ⟨hb,e⟩),he⟩

theorem splitMark (hf : f ∈ marks J p y U) :
    (f 0,f 1) ∈ side J p y U ∧ (f 2,f 3) ∈ side J y p U := by
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hh,rfl⟩ := Finset.mem_map.mp hf
  exact Finset.mem_product.mp hh

theorem markIn (hf : f ∈ marks J p y U) (i : Fin 4) : f i ∈ U := by
  obtain ⟨h₁,h₂⟩ := splitMark hf
  fin_cases i
  · exact (bits h₁).1
  · exact (bits h₁).2.1
  · exact (bits h₂).1
  exact (bits h₂).2.1

end Marker
end SixVertexEH
end
end

-- Source QRecip.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {M : V → Finset (Quad V)} {f g : Quad V}


theorem incompatible (h : ColumnSetting J A B R N q) (ha : a ∈ R) (hb : b ∈ R)
    (hn : ¬J.Adj p y) (hf : f ∈ marks J p y (trace J a B))
    (hg : g ∈ marks J p y (trace J b B))
    (hf' : ∀ i, f i ∉ trace J b B) (hg' : ∀ i, g i ∉ trace J a B) : ¬J.Adj a b := by
  intro he
  have h₀ (i j) : ¬J.Adj (f i) (g j) := h.separated a ha b hb he _
    (Finset.mem_sdiff.mpr ⟨markIn hf i,hf' i⟩) _ (Finset.mem_sdiff.mpr ⟨markIn hg j,hg' j⟩)
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := bits (splitMark hf).1
  obtain ⟨_,_,h₆,h₇,h₈,h₉,h₁₀⟩ := bits (splitMark hg).2
  exact Low.triangles h.excluded h₁ h₂ h₅ h₆.symm h₁₀ h₇ h₈ h₃.symm
    (fun e => hn e.symm) h₉ (h₀ 0 2) (h₀ 0 3) (h₀ 1 2) (fun e => h₄ e.symm) (h₀ 1 3)

end SixVertexEH.Marker
namespace SixVertexEH
open Marker

/-- Proposition 14.4. Reciprocal exceptional edges for a nonadjacent pair of probes. -/
theorem prop_14_4 (D : ℝ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    AntiIn J A (cutLength q 32) (q ^ (2 * D + 3) * sz A) ∨
    ∀ p ∈ B, ∀ y ∈ B, p ≠ y → ¬ J.Adj p y →
      sz (R.filter (fun r => ExceptionalRow J B N p y r (q ^ D))) <
        q ^ ((1 : ℝ) / 10) * sz R := by
  obtain ⟨c,hc,h⟩ := lem_14_3 (2*D) (by positivity)
  refine ⟨c,hc,?_⟩
  intro q hq hu n J A B R N hj
  by_cases ha : AntiIn J A (cutLength q 32) (q ^ (2 * D + 3) * sz A)
  · exact Or.inl ha
  right
  intro p _ y _ _ hn
  let T := R.filter (fun r => ExceptionalRow J B N p y r (q ^ D))
  have ht : T ⊆ R := Finset.filter_subset _ _
  apply lt_of_not_ge
  intro hl
  apply ha
  apply h q hq hu n J A B R N hj T ht hl (fun r => marks J p y (trace J r B))
  · intro a ha
    exact ⟨markCount hq (Finset.mem_filter.mp ha).2,fun _ hf => markIn hf⟩
  rintro a ha b hb ⟨f,hf,hf'⟩ ⟨g,hg,hg'⟩
  exact incompatible hj (ht ha) (ht hb) hn hf hg hf' hg'

end SixVertexEH
end
end

-- Source WList.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- Probe alternatives in Theorem 14.5. Only the restriction of ν to B is used. -/
def WeightedClass (J : SimpleGraph V) (B X : Finset V) (ν : V → ℝ) (q : ℝ) : Prop :=
  ∃ E ⊆ B, (∑ p ∈ E, ν p) ≤ 3 * q ^ ((1 : ℝ) / 100) ∧
    ((∀ p ∈ B \ E, sz (trace J p X) ≤ q ^ 100 * sz X) ∨
     (∃ y ∈ B, 0 < ν y ∧ Full J y X ∧ ∀ p ∈ B \ E, p ≠ y → ¬ J.Adj p y →
        sz (trace J p X) ≤ q ^ 100 * sz X ∨ (1 - q ^ 100) * sz X ≤ sz (trace J p X)))

namespace Probe
variable {J : SimpleGraph V} {B X Y S T U D : Finset V} {p : V} {n k : ℕ}
  {δ τ h η : ℝ}

/-- Unnormalized boundary inside the current probe neighborhood. -/
def bd (J : SimpleGraph V) (U : Finset V) (p : V) (S : Finset V) : ℝ :=
  cross J S (trace J p U \ S)

/-- Certificates of successive additions to a probe's marked set.
The residual crossing bound is maintained into the unmarked part. -/
def Cert (J : SimpleGraph V) (B U : Finset V) (p : V) (δ τ h : ℝ)
    (D : Finset V) (n : ℕ) :=
  D ⊆ B ∧ sz D ≤ n*τ ∧ ∃ P : Fin n → Finset V,
    Blocks D P δ ∧
    Pairwise (fun i j => (cross J (P i) (P j):ℝ) ≤ h) ∧
    ∀ i, (cross J (P i) (trace J p U \ D):ℝ) ≤ h

theorem start (J : SimpleGraph V) (B U : Finset V) (p : V) (δ τ h : ℝ) :
    Cert J B U p δ τ h ∅ 0 :=
  ⟨Finset.empty_subset _,by simp [sz],Fin.elim0,
    ⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩

theorem persist (hc : Cert J B U p δ τ h D n) (hx : X ⊆ U) :
    Cert J B X p δ τ h D n := by
  obtain ⟨hd,hl,P,hp,he,hf⟩ := hc
  refine ⟨hd,hl,P,hp,he,?_⟩
  intro i
  exact (Count.shrink J (Finset.Subset.refl _) (Finset.sdiff_subset_sdiff
    (Count.traceMono J p hx) (Finset.Subset.refl D))).trans (hf i)

theorem appendMark (hc : Cert J B U p δ τ h D n) (hu : U ⊆ B)
    (hs : S ⊆ trace J p U) (hh : bd J U p S ≤ h)
    (hd : 0 < δ) (hl : δ ≤ sz (S \ D)) (ht : sz (S \ D) ≤ τ) :
    Cert J B U p δ τ h (D ∪ (S \ D)) (n+1) := by
  obtain ⟨hd',hl',P,hp,he,hf⟩ := hc
  let L := S \ D
  let Q : Fin (n+1) → Finset V := Fin.cons L P
  have h₀ : Q 0 = L := rfl
  have h₁ (i : Fin n) : Q i.succ = P i := by simp [Q]
  have hL : L ⊆ trace J p U \ D :=
    Finset.sdiff_subset_sdiff hs (Finset.Subset.refl D)
  have hU : L ⊆ B := Finset.sdiff_subset.trans (hs.trans ((Count.traceSub ..).trans hu))
  have hdis : Disjoint D L := Finset.disjoint_left.mpr fun _ hd h => (Finset.mem_sdiff.mp h).2 hd
  have hb (i) : (cross J (P i) L:ℝ) ≤ h :=
    (Count.shrink J (Finset.Subset.refl _) hL).trans (hf i)
  refine ⟨Finset.union_subset hd' hU,?_,Q,⟨?_,?_⟩,?_,?_⟩
  · rw [Count.union hdis,Nat.cast_succ]
    change sz D + sz (S \ D) ≤ _
    linarith only [hl',ht]
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨Finset.subset_union_right,Count.nonempty (hd.trans_le hl),hl⟩
    | succ i => rw [h₁]; exact ⟨(hp.1 i).1.trans Finset.subset_union_left,(hp.1 i).2⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact hdis.symm.mono_right (hp.1 _).1
    · exact hdis.mono_left (hp.1 _).1
    exact hp.2 (fun h => hij (congrArg Fin.succ h))
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · rw [Count.swap]; exact hb _
    · exact hb _
    exact he (fun h => hij (congrArg Fin.succ h))
  intro i
  cases i using Fin.cases with
  | zero =>
    have hs' : S ⊆ D ∪ (S \ D) := by
      intro a ha
      by_cases hd : a ∈ D
      · exact Finset.mem_union_left _ hd
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hd⟩)
    exact (Count.shrink J Finset.sdiff_subset
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hs')).trans hh
  | succ i =>
    rw [h₁]
    exact (Count.shrink J (Finset.Subset.refl _) (Finset.sdiff_subset_sdiff
      (Finset.Subset.refl _) Finset.subset_union_left)).trans (hf i)

end Probe
end SixVertexEH
end
end

-- Source WStable.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}


theorem markSize (hc : Cert J B U p δ τ h D n) (hd : 0 < δ) (ht : 0 < τ)
    (he : 0 ≤ η) (hh : h ≤ η*δ*δ) (hn : ¬ ThinIn J B k δ η) :
    sz D ≤ k*τ := by
  obtain ⟨hD,hl,P,hp,hf,_⟩ := hc
  suffices h : n ≤ k from hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  by_contra! hk
  let ι := Fin.castLEEmb hk.le
  apply hn
  refine ⟨P ∘ ι,⟨fun i => ⟨(hp.1 _).1.trans hD,(hp.1 _).2⟩,
    fun i j hij => hp.2 (ι.injective.ne hij)⟩,?_⟩
  intro i j hij
  change density J (P (ι i)) (P (ι j)) ≤ η
  rw [Count.densityIff (Count.pos (hp.1 (ι i)).2.1) (Count.pos (hp.1 (ι j)).2.1)]
  refine ((hf (ι.injective.ne hij)).trans hh).trans ?_
  have ha := (hp.1 (ι i)).2.2
  have hb := (hp.1 (ι j)).2.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha he) hb hd.le (mul_nonneg he (Count.nn _))

def Stable (J : SimpleGraph V) (U : Finset V) (p : V) (δ τ h : ℝ) (D : Finset V) :=
  ∀ S ⊆ trace J p U, bd J U p S ≤ h → sz (S \ D) < δ ∨ τ < sz (S \ D)

theorem extend (hu : U ⊆ B) (hd : 0 < δ) (hc : ∃ n, Cert J B U p δ τ h D n) :
    ∃ E, D ⊆ E ∧ (∃ n, Cert J B U p δ τ h E n) ∧ Stable J U p δ τ h E := by
  let L := B.powerset.filter (fun E => D ⊆ E ∧ ∃ n, Cert J B U p δ τ h E n)
  have hd' : D ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc.choose_spec.1,
    Finset.Subset.refl _,hc⟩
  obtain ⟨E,he,hm⟩ := Finset.exists_max_image L sz ⟨D,hd'⟩
  obtain ⟨_,hs,n,hc⟩ := Finset.mem_filter.mp he
  refine ⟨E,hs,⟨n,hc⟩,?_⟩
  intro S hS hh
  by_contra! ht
  have h₁ := appendMark hc hu hS hh hd ht.1 ht.2
  have h₂ : E ∪ (S \ E) ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr h₁.1,hs.trans Finset.subset_union_left,_,h₁⟩
  have h₃ := hm _ h₂
  have hd' : Disjoint E (S \ E) := Finset.disjoint_left.mpr
    fun _ hh h => (Finset.mem_sdiff.mp h).2 hh
  rw [Count.union hd'] at h₃
  linarith only [hd,ht.1,h₃]

def flags (B : Finset V) (ν : V → ℝ) (D : V → Finset V) (a : V) :=
  ∑ p ∈ B, if a ∈ D p then ν p else 0

theorem flagsMono {D E : V → Finset V} (hv : ∀ p ∈ B, 0 ≤ ν p) (he : ∀ p, D p ⊆ E p)
    (a : V) : flags B ν D a ≤ flags B ν E a := by
  apply Finset.sum_le_sum
  intro p hp
  by_cases h : a ∈ D p
  · simp only [ite_eq_left h,ite_eq_left (he p h),le_refl]
  rw [ite_eq_right h]
  split
  · exact hv p hp
  exact le_rfl

theorem terminal (hx : X ⊆ B) (hv : ∀ p ∈ B, 0 ≤ ν p) (hd : 0 < δ) (τ h γ : ℝ)
    (J : SimpleGraph V) :
    ∃ U ⊆ X, ∃ D : V → Finset V, (∀ p, ∃ n, Cert J B U p δ τ h (D p) n) ∧
      (∀ p, Stable J U p δ τ h (D p)) ∧ (∀ a ∈ X \ U, γ ≤ flags B ν D a) ∧
      ∀ a ∈ U, flags B ν D a < γ := by
  let L := X.powerset.filter (fun U => ∃ D : V → Finset V,
    (∀ p, ∃ n, Cert J B U p δ τ h (D p) n) ∧ ∀ a ∈ X \ U, γ ≤ flags B ν D a)
  have hX : X ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),fun _ => ∅,
      fun p => ⟨0,start ..⟩,?_⟩
    simp
  obtain ⟨U,hU,hm⟩ := Finset.exists_min_image L Finset.card ⟨X,hX⟩
  obtain ⟨hu,D,hc,hl⟩ := Finset.mem_filter.mp hU
  have hs := Finset.mem_powerset.mp hu
  choose E he hf hg using fun p => extend (hs.trans hx) hd (hc p)
  have hh (a) (ha : a ∈ X \ U) := (hl a ha).trans (flagsMono hv he a)
  refine ⟨U,hs,E,hf,hg,hh,?_⟩
  intro a ha
  by_contra! hn
  have ha' : U.erase a ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans hs),E,
      fun p => ⟨_,persist (hf p).choose_spec (Finset.erase_subset ..)⟩,?_⟩
    intro b hb
    obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
    by_cases he : b = a
    · exact he.symm ▸ hn
    exact hh b (Finset.mem_sdiff.mpr ⟨hb,fun h => hb' (Finset.mem_erase.mpr ⟨he,h⟩)⟩)
  exact (Finset.card_erase_lt_of_mem ha).not_ge (hm _ ha')

end SixVertexEH.Probe
end
end

-- Source WWeight.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}


structure Law (B : Finset V) (ν : V → ℝ) : Prop where
  nn : ∀ p ∈ B, 0 ≤ ν p
  one : ∑ p ∈ B, ν p = 1

def wt (ν : V → ℝ) (S : Finset V) := ∑ p ∈ S, ν p

theorem unionWt (hv : Law B ν) (hs : S ⊆ B) :
    wt ν (S ∪ T) ≤ wt ν S + wt ν T := by
  unfold wt
  have hn : 0 ≤ ∑ p ∈ S ∩ T, ν p := Finset.sum_nonneg fun _ hp =>
    hv.nn _ (hs (Finset.mem_inter.mp hp).1)
  exact (le_add_of_nonneg_right hn).trans_eq Finset.sum_union_inter

theorem upperMean (hv : Law B ν) {f : V → ℝ} (hf : ∀ p ∈ B, f p ≤ m) :
    (∑ p ∈ B, ν p * f p) ≤ m := by
  refine (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
    (hf p hp) (hv.nn _ hp))).trans_eq ?_
  rw [← Finset.sum_mul,hv.one,one_mul]

theorem swapMean (ν : V → ℝ) (B X : Finset V) (f : V → V → ℝ) :
    (∑ p ∈ B, ν p * ∑ a ∈ X, f p a) = ∑ a ∈ X, ∑ p ∈ B, ν p * f p a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem markov (hv : Law B ν) {f : V → ℝ} (hf : ∀ p ∈ B, 0 ≤ f p) (hm : 0 < m)
    (h : (∑ p ∈ B, ν p * f p) ≤ β*m) :
    wt ν (B.filter (fun p => m < f p)) ≤ β := by
  let E := B.filter (fun p => m < f p)
  apply le_of_mul_le_mul_right _ hm
  unfold wt
  rw [Finset.sum_mul]
  have hs : E ⊆ B := Finset.filter_subset _ _
  exact (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
    (Finset.mem_filter.mp hp).2.le (hv.nn _ (hs hp)))).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
        mul_nonneg (hv.nn _ hp) (hf _ hp))).trans h)

theorem flagsSum (B X : Finset V) (ν : V → ℝ) (D : V → Finset V) :
    (∑ a ∈ X, flags B ν D a) = ∑ p ∈ B, ν p * sz (X ∩ D p) := by
  unfold flags
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter,show X.filter (fun a => a ∈ D p) = X ∩ D p by ext; simp,
    Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem flagged {D : V → Finset V} (hv : Law B ν) (hd : ∀ p, sz (D p) ≤ m)
    (hh : ∀ a ∈ X, γ ≤ flags B ν D a) : sz X * γ ≤ m := by
  have h : sz X * γ ≤ ∑ a ∈ X, flags B ν D a :=
    le_trans (by simp [sz] : sz X*γ ≤ ∑ _a ∈ X, γ) (Finset.sum_le_sum hh)
  rw [flagsSum] at h
  exact h.trans (upperMean hv (fun p _ => (Count.mono Finset.inter_subset_right).trans (hd p)))

theorem loss {D : V → Finset V} (hv : Law B ν) (hx : 0 < sz X) (he : 0 < η)
    (hg : γ ≤ β*(η/2)) (hh : ∀ a ∈ X, flags B ν D a < γ) :
    wt ν (B.filter (fun p => η/2*sz X < sz (X ∩ D p))) ≤ β := by
  apply markov hv (fun _ _ => Count.nn _) (by positivity)
  rw [← flagsSum]
  apply (Finset.sum_le_sum (fun a ha => (hh a ha).le)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  change sz X * γ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hg hx.le]

end SixVertexEH.Probe
end
end

-- Source WBad.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}


/-- The order of the arguments is probe, second probe, row. -/
def bad (J : SimpleGraph V) (B : Finset V) (N : ℕ) (e : ℝ) (p y a : V) :=
  p ≠ y ∧ ¬ J.Adj p y ∧ ExceptionalRow J B N p y a e

def partners (B : Finset V) (H : V → V → V → Prop) (a y : V) :=
  B.filter (fun p => H p y a)

def risk (B : Finset V) (ν : V → ℝ) (H : V → V → V → Prop) (a : V) :=
  ∑ y ∈ B, ν y * wt ν (partners B H a y)

theorem riskMean (hv : Law B ν) {H : V → V → V → Prop}
    (hc : ∀ p ∈ B, ∀ y ∈ B, sz (R.filter (H p y)) ≤ m) :
    (∑ a ∈ R, risk B ν H a) ≤ m := by
  unfold risk
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply upperMean hv
  intro y hy
  unfold wt partners
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have ht (p : V) :
      (∑ a ∈ R, if H p y a then ν p else 0) = ν p * sz (R.filter (H p y)) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [ht]
  exact upperMean hv (fun p hp => hc p hp y hy)

theorem discard (hv : Law B ν) {H : V → V → V → Prop} (hq : 0 < q)
    (hc : ∀ p ∈ B, ∀ y ∈ B, sz (R.filter (H p y)) ≤ q^(1/10:ℝ)*sz R) :
    ∃ E ⊆ R, sz E ≤ q^(1/25:ℝ)*sz R ∧
      ∀ a ∈ R \ E, risk B ν H a ≤ q^(3/50:ℝ) := by
  let E := R.filter (fun a => q^(3/50:ℝ) < risk B ν H a)
  have hs : E ⊆ R := Finset.filter_subset _ _
  have hn (a) : 0 ≤ risk B ν H a :=
    Finset.sum_nonneg fun y hy => mul_nonneg (hv.nn _ hy)
      (Finset.sum_nonneg fun p hp => hv.nn _ (Finset.mem_filter.mp hp).1)
  refine ⟨E,hs,?_,?_⟩
  · have he : sz E * q^(3/50:ℝ) ≤ ∑ a ∈ R, risk B ν H a := by
      refine le_trans (by simp [sz] : sz E * q^(3/50:ℝ) ≤ ∑ _a ∈ E, q^(3/50:ℝ)) ?_
      exact (Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2.le)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hn a))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < q^(3/50:ℝ))
    exact (he.trans (riskMean hv hc)).trans_eq (by
      rw [mul_right_comm (q^(1/25:ℝ)) _ _,← Real.rpow_add hq,
        show (1/25:ℝ)+3/50 = 1/10 by norm_num])
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩)

theorem badBound (hq : 0 < q)
    (hc : ∀ p ∈ B, ∀ y ∈ B, p ≠ y → ¬ J.Adj p y →
      sz (R.filter (fun r => ExceptionalRow J B N p y r e)) < q^(1/10:ℝ)*sz R) :
    ∀ p ∈ B, ∀ y ∈ B, sz (R.filter (bad J B N e p y)) ≤ q^(1/10:ℝ)*sz R := by
  intro p hp y hy
  by_cases he : p ≠ y ∧ ¬J.Adj p y
  · refine le_trans ?_ (hc _ hp _ hy he.1 he.2).le
    exact Count.mono fun a ha => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.2.2⟩
  have h : R.filter (bad J B N e p y) = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
    he ⟨(Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp ha).2.2.1⟩
  rw [h,show sz (∅ : Finset V) = 0 by simp [sz]]
  exact mul_nonneg (by positivity) (Count.nn _)

end SixVertexEH.Probe
end
end

-- Source WTrust.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}

variable {H : V → V → V → Prop} {F : V → Finset V}

/-- Discard probes of zero weight along with probes having too many bad partners. -/
theorem trusted (hv : Law B ν) (hb : 0 < β) (hh : risk B ν H a ≤ β*β) :
    ∃ E ⊆ B, wt ν E ≤ β ∧ ∀ y ∈ B \ E, 0 < ν y ∧ wt ν (partners B H a y) ≤ β := by
  let L := fun y => wt ν (partners B H a y)
  let E := B.filter (fun y => ν y = 0 ∨ β < L y)
  have hs : E ⊆ B := Finset.filter_subset _ _
  have hn (y) : 0 ≤ L y := Finset.sum_nonneg fun _ h => hv.nn _ (Finset.mem_filter.mp h).1
  refine ⟨E,hs,?_,?_⟩
  · have hm (y) (hy : y ∈ E) : ν y * β ≤ ν y * L y := by
      rcases (Finset.mem_filter.mp hy).2 with h|h
      · simp only [h,zero_mul,le_refl]
      exact mul_le_mul_of_nonneg_left h.le (hv.nn _ (hs hy))
    apply le_of_mul_le_mul_right _ hb
    unfold wt
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum hm).trans ((Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun y hy _ => mul_nonneg (hv.nn _ hy) (hn y))).trans hh)
  intro y hy
  obtain ⟨hy,he⟩ := Finset.mem_sdiff.mp hy
  exact ⟨lt_of_le_of_ne (hv.nn _ hy)
    (fun h => he (Finset.mem_filter.mpr ⟨hy,Or.inl h.symm⟩)),
    le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨hy,Or.inr h⟩)⟩

/-- Work with the manuscript's objective multiplied by hN².
Here s is hN, and the count of boundary edges is unnormalized. -/
def score (J : SimpleGraph V) (U : Finset V) (p : V) (s : ℝ) (S : Finset V) :=
  s * sz S + bd J U p S

theorem bdAll (J : SimpleGraph V) (U : Finset V) (p : V) :
    bd J U p (trace J p U) = 0 := by simp [bd,cross]

def Best (J : SimpleGraph V) (U L : Finset V) (F : V → Finset V) (τ s : ℝ)
    (y : V) (C : Finset V) :=
  y ∈ L ∧ C ⊆ trace J y U ∧ τ < sz (C \ F y) ∧
    ∀ p ∈ L, ∀ S ⊆ trace J p U, τ < sz (S \ F p) → score J U y s C ≤ score J U p s S

theorem bestOrSmall (J : SimpleGraph V) (U L : Finset V) (F : V → Finset V) (τ s : ℝ) :
    (∀ p ∈ L, sz (trace J p U \ F p) ≤ τ) ∨ ∃ y C, Best J U L F τ s y C := by
  let K := (L ×ˢ U.powerset).filter (fun P =>
    P.2 ⊆ trace J P.1 U ∧ τ < sz (P.2 \ F P.1))
  by_cases hm : ∀ p ∈ L, sz (trace J p U \ F p) ≤ τ
  · exact Or.inl hm
  push Not at hm
  obtain ⟨p,hp,hp'⟩ := hm
  have ht : (p,trace J p U) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hp,Finset.mem_powerset.mpr (Count.traceSub ..)⟩,Finset.Subset.refl _,hp'⟩
  obtain ⟨⟨y,C⟩,hc,hmin⟩ := Finset.exists_min_image K
    (fun P => score J U P.1 s P.2) ⟨_,ht⟩
  obtain ⟨h,hc,hl⟩ := Finset.mem_filter.mp hc
  refine Or.inr ⟨y,C,(Finset.mem_product.mp h).1,hc,hl,?_⟩
  intro p hp S hs hw
  exact hmin (p,S) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,
    Finset.mem_powerset.mpr (hs.trans (Count.traceSub ..))⟩,hs,hw⟩)

theorem objective {L C : Finset V} (h : Best J U L F τ s y C) (hs : 0 < s)
    (hu : sz U ≤ m) : score J U y s C ≤ s*m := by
  have he : τ < sz (trace J y U \ F y) := h.2.2.1.trans_le
    (Count.mono (Finset.sdiff_subset_sdiff h.2.1 (Finset.Subset.refl _)))
  apply (h.2.2.2 y h.1 _ (Finset.Subset.refl _) he).trans
  rw [score,bdAll,add_zero]
  exact mul_le_mul_of_nonneg_left ((Count.mono (Count.traceSub ..)).trans hu) hs.le

end SixVertexEH.Probe
end
end

-- Source WBoundary.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}

variable {C L W : Finset V}

theorem splitCross (hs : S ⊆ X) (ht : S ⊆ Y) (hz : Z ⊆ A ∪ B) :
    (cross J S Z:ℝ) ≤ (cross J X A:ℝ) + cross J Y B := by
  change sz (Marker.edges J S Z) ≤ sz (Marker.edges J X A) + sz (Marker.edges J Y B)
  have h : Marker.edges J S Z ⊆ Marker.edges J X A ∪ Marker.edges J Y B := by
    intro e he
    obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
    rcases Finset.mem_union.mp (hz hb) with h'|h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hs ha,h'⟩,hh⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ht ha,h'⟩,hh⟩)
  unfold sz
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem scarcity (hu : U ⊆ trace J a B) (hc : C ⊆ trace J y U)
    (hn : ¬ExceptionalRow J B N p y a e) :
    bd J U y (trace J p C) ≤ bd J U y C + e * (N:ℝ)^2 ∨
    bd J U p (trace J p C) ≤ bd J U y C + e * (N:ℝ)^2 := by
  let W := trace J a B
  let S := trace J p C
  have hs : S ⊆ C := Count.traceSub ..
  have hU := hc.trans (Count.traceSub J y U)
  have ht : S ⊆ trace J y W ∩ trace J p W := Finset.subset_inter
    ((hs.trans hc).trans (Count.traceMono J y hu)) (Count.traceMono J p (hU.trans hu))
  unfold ExceptionalRow at hn
  dsimp only at hn
  rcases not_and_or.mp hn with h|h
  · left
    refine le_trans (splitCross (J:=J) (A:=trace J y U \ C)
      (B:=trace J y W \ trace J p W) hs ht ?_)
      (add_le_add le_rfl (le_of_not_ge h))
    intro b hb
    obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
    by_cases hbc : b ∈ C
    · apply Finset.mem_union_right _
      refine Finset.mem_sdiff.mpr ⟨Count.traceMono J y hu hb,?_⟩
      exact fun he => hb' (Finset.mem_filter.mpr ⟨hbc,(Finset.mem_filter.mp he).2⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,hbc⟩)
  right
  refine le_trans (splitCross (J:=J) (A:=trace J y U \ C)
    (B:=trace J p W \ trace J y W) hs ht ?_)
    (add_le_add le_rfl (le_of_not_ge h))
  intro b hb
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  by_cases hby : b ∈ trace J y W
  · obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
    apply Finset.mem_union_left _
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,(Finset.mem_filter.mp hby).2⟩,
      fun h => hb' (Finset.mem_filter.mpr ⟨h,he⟩)⟩
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Count.traceMono J p hu hb,hby⟩)

theorem strictDrop {F : V → Finset V} (h : Best J U L F τ s y C)
    (hu : sz U ≤ m) (hs : 0 < s) (hp : p ∈ L) (ht : S ⊆ trace J p U)
    (hf : Stable J U p δ τ (s*m) (F p)) (hd : δ ≤ sz (S \ F p))
    (he : score J U p s S < score J U y s C) : False := by
  have hh : bd J U p S ≤ s*m := by
    have hm := he.trans_le (objective h hs hu)
    unfold score at hm
    linarith only [hm,mul_nonneg hs.le (Count.nn S)]
  have h₁ := (hf _ ht hh).resolve_left hd.not_gt
  exact he.not_ge (h.2.2.2 _ hp _ ht h₁)

end SixVertexEH.Probe
end
end

-- Source WMixed.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}

variable {C L : Finset V} {F : V → Finset V}

theorem traceDiff (hx : X ⊆ C) : X \ trace J p X ⊆ C \ trace J p C := by
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨hx ha,fun h => hn
    (Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp h).2⟩)⟩

theorem markedCost (hx : X ⊆ C) (he : η*sz X < sz (trace J p X))
    (hd : sz (X ∩ D) ≤ η/2*sz X) :
    η/2*sz X ≤ sz (trace J p C \ D) := by
  have h : trace J p X ⊆ (trace J p C \ D) ∪ (X ∩ D) := by
    intro a ha
    by_cases hh : a ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Count.traceSub _ _ _ ha,hh⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Count.traceMono J p hx ha,hh⟩)
  linarith only [he,hd,(Count.mono h).trans (Count.unionBound ..)]

set_option maxHeartbeats 500000 in
theorem mixed (h : Best J U L F τ s y C) (hu : U ⊆ trace J a B) (hn : sz U ≤ (N:ℝ))
    (hs : 0 < s) (he : 0 < η) (hm : δ ≤ η/2*τ) (ht : e*(N:ℝ)^2 < s*(η*τ))
    (hf : ∀ b, Stable J U b δ τ (s*N) (F b)) (hp : p ∈ L)
    (hc : ¬ExceptionalRow J B N p y a e)
    (hd : sz ((C \ F y) ∩ F p) ≤ η/2*sz (C \ F y)) :
    sz (trace J p (C \ F y)) ≤ η*sz (C \ F y) ∨
      (1-η)*sz (C \ F y) ≤ sz (trace J p (C \ F y)) := by
  let X := C \ F y
  have hx : X ⊆ C := Finset.sdiff_subset
  have hl : τ < sz X := h.2.2.1
  have h₁ : δ ≤ η/2*sz X := hm.trans
    (mul_le_mul_of_nonneg_left hl.le (by positivity))
  by_contra! hh
  obtain ⟨hh,hh'⟩ := hh
  have h₂ := Count.mono (traceDiff (J:=J) (p:=p) hx)
  rw [Count.sub (Count.traceSub ..),Count.sub (Count.traceSub ..)] at h₂
  have hg : η*τ < sz C - sz (trace J p C) := by
    change (1-η)*sz X > sz (trace J p X) at hh'
    linarith only [hh',h₂,mul_lt_mul_of_pos_left hl he]
  have drop (b) (hb : bd J U b (trace J p C) ≤ bd J U y C + e*(N:ℝ)^2) :
      score J U b s (trace J p C) < score J U y s C := by
    unfold score
    linarith only [ht,hb,mul_lt_mul_of_pos_left hg hs]
  rcases scarcity hu h.2.1 hc with hb|hb
  · have hd' : sz (X ∩ F y) ≤ η/2*sz X := by
      have hz : X ∩ F y = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2 (Finset.mem_inter.mp ha).2
      rw [hz,show sz (∅ : Finset V) = 0 by simp [sz]]
      exact mul_nonneg (by positivity) (Count.nn X)
    exact strictDrop h hn hs h.1 ((Count.traceSub ..).trans h.2.1) (hf y)
      (h₁.trans (markedCost hx hh hd')) (drop y hb)
  exact strictDrop h hn hs hp (Count.traceMono J p (h.2.1.trans (Count.traceSub ..))) (hf p)
    (h₁.trans (markedCost hx hh hd)) (drop p hb)

end SixVertexEH.Probe
end
end

-- Source WClass.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}

variable {C L E : Finset V} {F : V → Finset V}

theorem few (h : Stable J U p δ τ l D) (hl : 0 ≤ l)
    (hs : sz (trace J p U \ D) ≤ τ) (hd : sz (U ∩ D) ≤ η/2*sz U)
    (hw : δ ≤ η/2*sz U) : sz (trace J p U) ≤ η*sz U := by
  have he := (h _ (Finset.Subset.refl _) ((bdAll ..).le.trans hl)).resolve_right hs.not_gt
  have ha : trace J p U ⊆ (trace J p U \ D) ∪ (U ∩ D) := by
    intro a ha
    by_cases hm : a ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Count.traceSub _ _ _ ha,hm⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hm⟩)
  linarith only [he,hd,hw,(Count.mono ha).trans (Count.unionBound ..)]

theorem sparseChoice (hv : Law B ν) (hq : 0 < q) (ht : 0 < τ) (hu : τ ≤ sz U)
    (hf : ∀ b, Stable J U b δ τ l (F b)) (hl : 0 ≤ l)
    (hd : δ ≤ q^100/2*τ) (hg : γ ≤ q^(1/100:ℝ)*(q^100/2))
    (hh : ∀ a ∈ U, flags B ν F a < γ)
    (hs : E ⊆ B) (hw : wt ν E ≤ q^(1/100:ℝ))
    (hm : ∀ p ∈ B \ E, sz (trace J p U \ F p) ≤ τ) :
    WeightedClass J B U ν q := by
  let K := B.filter (fun p => q^100/2 * sz U < sz (U ∩ F p))
  have hk : K ⊆ B := Finset.filter_subset _ _
  have he : wt ν K ≤ q^(1/100:ℝ) := loss hv (ht.trans_le hu) (by positivity) hg hh
  refine ⟨E ∪ K,Finset.union_subset hs hk,?_,Or.inl ?_⟩
  · change wt ν (E ∪ K) ≤ _
    linarith only [hw,he,unionWt (T:=K) hv hs,Real.rpow_nonneg hq.le (1/100:ℝ)]
  intro p hp
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
  have hp' : p ∈ B \ E := Finset.mem_sdiff.mpr ⟨hp,fun h => hn (Finset.mem_union_left _ h)⟩
  refine few (hf p) hl (hm p hp') (le_of_not_gt ?_)
    (hd.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  exact fun h => hn (Finset.mem_union_right _ (show p ∈ K from Finset.mem_filter.mpr ⟨hp,h⟩))

set_option maxHeartbeats 500000 in
theorem denseChoice (hv : Law B ν) (hq : 0 < q) (ht : 0 < τ)
    (h : Best J U (B \ E) F τ s y C) (hu : U ⊆ trace J a B) (hn : sz U ≤ (N:ℝ))
    (hs : 0 < s) (hd : δ ≤ q^100/2*τ) (ht' : e*(N:ℝ)^2 < s*(q^100*τ))
    (hf : ∀ b, Stable J U b δ τ (s*N) (F b)) (hg : γ ≤ q^(1/100:ℝ)*(q^100/2))
    (hh : ∀ a ∈ U, flags B ν F a < γ)
    (he : E ⊆ B) (hw : wt ν E ≤ q^(1/100:ℝ))
    (hy : 0 < ν y) (hb : wt ν (partners B (bad J B N e) a y) ≤ q^(1/100:ℝ)) :
    WeightedClass J B (C \ F y) ν q := by
  let X := C \ F y
  let K := B.filter (fun p => q^100/2 * sz X < sz (X ∩ F p))
  let P := partners B (bad J B N e) a y
  have hx : X ⊆ C := Finset.sdiff_subset
  have hx' := hx.trans (h.2.1.trans (Count.traceSub ..))
  have hk : K ⊆ B := Finset.filter_subset _ _
  have hp : P ⊆ B := Finset.filter_subset _ _
  have hl : wt ν K ≤ q^(1/100:ℝ) := loss hv (ht.trans h.2.2.1) (by positivity)
    hg (fun _ ha => hh _ (hx' ha))
  refine ⟨E ∪ K ∪ P,Finset.union_subset (Finset.union_subset he hk) hp,?_,Or.inr
    ⟨y,(Finset.mem_sdiff.mp h.1).1,hy,fun b hb => (Finset.mem_filter.mp (h.2.1 (hx hb))).2,?_⟩⟩
  · change wt ν (E ∪ K ∪ P) ≤ _
    change wt ν P ≤ _ at hb
    linarith only [hw,hb,hl,unionWt (T:=K) hv he,unionWt (T:=P) hv (Finset.union_subset he hk)]
  intro p ht hpy hny
  obtain ⟨ht,hout⟩ := Finset.mem_sdiff.mp ht
  have h₁ : p ∉ E ∪ K := fun h => hout (Finset.mem_union_left _ h)
  have h₂ : p ∉ P := fun h => hout (Finset.mem_union_right _ h)
  have h₃ : p ∈ B \ E := Finset.mem_sdiff.mpr ⟨ht,fun h => h₁ (Finset.mem_union_left _ h)⟩
  refine mixed h hu hn hs (by positivity) hd ht' hf h₃ ?_ (le_of_not_gt ?_)
  · exact fun he => h₂ (Finset.mem_filter.mpr ⟨ht,hpy,hny,he⟩)
  exact fun h => h₁ (Finset.mem_union_right _ (show p ∈ K from Finset.mem_filter.mpr ⟨ht,h⟩))

end SixVertexEH.Probe
end
end

-- Source WScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}


theorem smaller (hq : 0 < q) (hu : q ≤ Cut.cap) (h : n < k) :
    q^k ≤ 1/16*q^n := by
  have h₁ := hu.trans Cut.capSmall
  have ht : q^k ≤ q^(n+1) := pow_le_pow_of_le_one hq.le (by linarith) h
  rw [pow_succ,mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem scale (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m) :
    q^1600*m*m ≤ q^100*(q^600*m)*(q^600*m) ∧
    q^600*m ≤ q^100/2*(q^300*m) ∧
    q^2400*m^2 < q^1600*m*(q^100*(q^300*m)) ∧
    q^110 ≤ q^(1/100:ℝ)*(q^100/2) ∧
    q^(3/50:ℝ) ≤ q^(1/100:ℝ)*q^(1/100:ℝ) := by
  have h₁ : q ≤ 1 := (hu.trans Cut.capSmall).trans (by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq.le h₁ (by decide : 1300 ≤ 1600)) (sq_nonneg m)
    linarith only [ht]
  · have ht := smaller hq hu (by decide : 400 < 600)
    linarith only [mul_le_mul_of_nonneg_right ht hm.le,show 0 ≤ q^400*m by positivity]
  · have ht := smaller hq hu (by decide : 2000 < 2400)
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg m),show 0 < q^2000*m^2 by positivity]
  · have ht := smaller hq hu (by decide : 101 < 110)
    have h : q ≤ q^(1/100:ℝ) := by
      simpa using (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num : (1:ℝ)/100 ≤ 1))
    linarith only [ht,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q^100),
      show 0 ≤ q^101 by positivity]
  rw [← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num)

theorem leftOver (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hx : q^3*m ≤ sz X) (hs : U ⊆ X)
    (hd : sz (X \ U) * q^110 ≤ cutLength q 32 * (q^300*m)) :
    q^300*m ≤ sz U := by
  have h₁ := hu.trans Cut.capSmall
  have ht : (cutLength q 32:ℝ) ≤ 2*q^(-(1:ℝ)/32) := Cut.kBound hq hu rfl
  have h₂ : (cutLength q 32:ℝ)*q ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right ht hq.le).trans
    rw [mul_assoc,← Real.rpow_add_one (by positivity)]
    exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one hq.le (by linarith) (by norm_num))
  have h₃ := smaller hq hu (by decide : 113 < 299)
  have h₄ := smaller hq hu (by decide : 3 < 300)
  rw [Count.sub hs] at hd
  have h₅ : sz X - sz U ≤ q^3*m/2 := by
    apply le_of_mul_le_mul_right _ (show 0 < q^110 by positivity)
    linarith only [hd,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ q^299*m),
      mul_le_mul_of_nonneg_right h₃ hm.le,show 0 < q^113*m by positivity]
  linarith only [h₅,hx,mul_le_mul_of_nonneg_right h₄ hm.le,show 0 < q^3*m by positivity]

end SixVertexEH.Probe
end
end

-- Source WEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Probe
variable {V I : Type} {J : SimpleGraph V} {A B R S T U X Y Z D : Finset V}
  {p y a b u v : V} {q r s m l w h τ δ η γ β e : ℝ} {k n N : ℕ} {ν : V → ℝ}


set_option maxHeartbeats 700000 in
theorem solveRow (hv : Law B ν) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (h : ColumnSetting J A B R N q)
    (hn : ¬ ThinIn J B (cutLength q 32) (q^600*N) (q^100))
    (hr : risk B ν (bad J B N (q^2400)) a ≤ q^(3/50:ℝ))
    (hx : X ⊆ trace J a B) (hx' : q^3*N ≤ sz X) :
    ∃ Y ⊆ X, q^300*N ≤ sz Y ∧ WeightedClass J B Y ν q := by
  have hm : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
  obtain ⟨hh,hd,ht,hg,he⟩ := scale hq hu hm
  have hxB := hx.trans (Count.traceSub ..)
  obtain ⟨U,hU,F,hc,hf,hl,hl'⟩ := terminal hxB hv.nn
    (by positivity : 0 < q^600*N) (q^300*N) (q^1600*N*N) (q^110) J
  have hdel := flagged hv (fun p => markSize (hc p).choose_spec (by positivity)
    (by positivity) (by positivity) hh hn) hl
  have hw := leftOver hq hu hm hx' hU hdel
  obtain ⟨E,hE,hE',hgood⟩ := trusted hv (by positivity) (hr.trans he)
  have hn' : sz U ≤ (N:ℝ) := (Count.mono (hU.trans hxB)).trans (Nat.cast_le.mpr h.bound)
  rcases bestOrSmall J U (B \ E) F (q^300*N) (q^1600*N) with hs|⟨y,C,hy⟩
  · exact ⟨U,hU,hw,sparseChoice hv hq (by positivity) hw hf (by positivity)
      hd hg hl' hE hE' hs⟩
  obtain ⟨hy',hb⟩ := hgood y hy.1
  exact ⟨C \ F y,Finset.sdiff_subset.trans (hy.2.1.trans ((Count.traceSub ..).trans hU)),
    hy.2.2.1.le,denseChoice hv hq (by positivity) hy (hU.trans hx) hn' (by positivity)
      hd ht hf hg hl' hE hE' hy' hb⟩

end SixVertexEH.Probe
namespace SixVertexEH
open Probe

/-- Theorem 14.5. The exceptional rows can depend on the chosen probability law,
but they are chosen before the subset U of a row. -/
theorem thm_14_5 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q →
    ¬ AntiIn J A (cutLength q 32) (q ^ 4803 * sz A) →
    ¬ ThinIn J B (cutLength q 32) (q ^ 600 * N) (q ^ 100) →
    ∀ ν : Fin n → ℝ, (∀ p ∈ B, 0 ≤ ν p) → (∑ p ∈ B, ν p) = 1 →
    ∃ E ⊆ R, sz E ≤ q ^ ((1 : ℝ) / 25) * sz R ∧
      ∀ r ∈ R \ E, ∀ U ⊆ trace J r B, q ^ 3 * N ≤ sz U →
      ∃ X ⊆ U, q ^ 300 * N ≤ sz X ∧ WeightedClass J B X ν q := by
  obtain ⟨c,hc,hh⟩ := prop_14_4 2400 (by norm_num)
  refine ⟨min c Cut.cap,lt_min hc Cut.capPos,?_⟩
  intro q hq hu n J A B R N h ha hn ν hv hv'
  obtain ⟨hc',hcap⟩ := le_min_iff.mp hu
  have hd := hh q hq hc' n J A B R N h
  rw [show (2*2400+3:ℝ) = ↑(4803:ℕ) by norm_num,Real.rpow_natCast,
    show (2400:ℝ) = ↑(2400:ℕ) by norm_num,Real.rpow_natCast] at hd
  have hν : Law B ν := ⟨hv,hv'⟩
  obtain ⟨E,hE,hl,hgood⟩ := discard hν hq (badBound hq (hd.resolve_left ha))
  exact ⟨E,hE,hl,fun a ha _ => solveRow hν hq hcap h hn (hgood a (by simp only [Finset.mem_sdiff] at ha ⊢; exact ha))⟩

end SixVertexEH
end
end

-- Source IBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH
variable {V : Type}

/-- Incidence law obtained by taking a uniform row and a uniform neighbor in B. -/
def incidence (J : SimpleGraph V) (R B : Finset V) (b : V) : ℝ :=
  (∑ r ∈ R, if b ∈ trace J r B then 1 / sz (trace J r B) else 0) / sz R

/-- Independent ordered draws conditioned to lie in X. -/
def conditionalDensity (J : SimpleGraph V) (μ : V → ℝ) (X : Finset V) : ℝ :=
  (∑ x ∈ X, ∑ z ∈ X, if J.Adj x z then μ x * μ z else 0) / (∑ x ∈ X, μ x) ^ 2

namespace Inc
open Probe
variable {J : SimpleGraph V} {A B R X Y S T U : Finset V}
  {q : ℝ} {N : ℕ} {μ ν : V → ℝ}

theorem wtNN (hv : Law B ν) (hx : X ⊆ B) : 0 ≤ wt ν X :=
  Finset.sum_nonneg fun _ h => hv.nn _ (hx h)

theorem wtMono (hv : Law B ν) (hy : Y ⊆ B) (hx : X ⊆ Y) : wt ν X ≤ wt ν Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hx fun _ h _ => hv.nn _ (hy h)

theorem wtDiff (hy : Y ⊆ X) (ν : V → ℝ) : wt ν (X \ Y) + wt ν Y = wt ν X :=
  Finset.sum_sdiff hy

theorem wtLoss (hv : Law B ν) (hx : X ⊆ B) (hy : Y ⊆ B) :
    wt ν X - wt ν (X \ Y) ≤ wt ν Y := by
  have h : X ⊆ (X \ Y) ∪ Y := by
    intro a ha
    by_cases he : a ∈ Y
    · exact Finset.mem_union_right _ he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,he⟩)
  have hs := (show X \ Y ⊆ X from Finset.sdiff_subset).trans hx
  linarith only [(wtMono hv (Finset.union_subset hs hy) h).trans (unionWt hv hs)]

theorem rowPos (h : ColumnSetting J A B R N q) (hq : 0 < q) {a : V} (ha : a ∈ R) :
    0 < sz (trace J a B) := lt_of_lt_of_le (mul_pos (by positivity)
      (Nat.cast_pos.mpr h.positive)) (h.row_degree _ ha)

theorem incidenceEq (J : SimpleGraph V) (R B X : Finset V) :
    wt (incidence J R B) X =
      (∑ a ∈ R, sz (trace J a B ∩ X) / sz (trace J a B)) / sz R := by
  unfold wt incidence
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    show X.filter (fun b => b ∈ trace J a B) = trace J a B ∩ X by
      ext; simp [and_comm]]
  simp [sz]

theorem incidenceLaw (h : ColumnSetting J A B R N q) (hq : 0 < q) :
    Law B (incidence J R B) := by
  constructor
  · intro b _
    apply div_nonneg _ (Count.nn _)
    exact Finset.sum_nonneg fun a _ => by
      split
      · exact div_nonneg (by norm_num) (Count.nn _)
      exact le_rfl
  change wt (incidence J R B) B = 1
  rw [incidenceEq]
  have he (a) (ha : a ∈ R) : sz (trace J a B ∩ B) / sz (trace J a B) = 1 := by
    rw [Finset.inter_eq_left.mpr (Count.traceSub ..),div_self (rowPos h hq ha).ne']
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_self (Marker.rowsPos h hq).ne'

/-- Condition a law on a set, extending by zero. -/
def given (μ : V → ℝ) (Y : Finset V) (a : V) :=
  if a ∈ Y then μ a / wt μ Y else 0

theorem givenEq (μ : V → ℝ) (X Y : Finset V) :
    wt (given μ Y) X = wt μ (X ∩ Y) / wt μ Y := by
  simp only [wt,given]
  rw [← Finset.sum_filter,show X.filter (fun a => a ∈ Y) = X ∩ Y by ext; simp]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem givenLaw (hv : Law B μ) (hy : Y ⊆ B) (hp : 0 < wt μ Y) :
    Law B (given μ Y) := by
  constructor
  · intro a ha
    unfold given
    split
    · exact div_nonneg (hv.nn _ ha) hp.le
    exact le_rfl
  change wt (given μ Y) B = 1
  rw [givenEq,Finset.inter_eq_right.mpr hy, div_self hp.ne']

end Inc
end SixVertexEH
end
end

-- Source ICondition.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


def Bounded (J : SimpleGraph V) (B : Finset V) (ν : V → ℝ) (d : ℝ) :=
  ∀ a ∈ B, 0 < ν a → wt ν (trace J a B) ≤ d

theorem numerator (J : SimpleGraph V) (μ : V → ℝ) (X : Finset V) :
    conditionalDensity J μ X = (∑ a ∈ X, μ a * wt μ (trace J a X)) / (wt μ X)^2 := by
  unfold conditionalDensity wt trace
  simp only [Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]

theorem condition (hv : Law B μ) (hx : X ⊆ B) (hp : 0 < wt μ X) (he : 0 < e)
    (hd : conditionalDensity J μ X ≤ e) :
    ∃ Y ⊆ X, wt μ X / 2 ≤ wt μ Y ∧ Bounded J B (given μ Y) (4*e) := by
  let H := X.filter (fun a => 2*e*wt μ X < wt μ (trace J a X))
  have hs : H ⊆ X := Finset.filter_subset _ _
  have hb : wt μ H ≤ wt μ X/2 := by
    rw [numerator,div_le_iff₀ (by positivity)] at hd
    apply le_of_mul_le_mul_right _ (show 0 < 2*e*wt μ X by positivity)
    have hh : wt μ H * (2*e*wt μ X) ≤ e*(wt μ X)^2 := by
      apply le_trans _ hd
      rw [wt,Finset.sum_mul]
      refine (Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
        (Finset.mem_filter.mp ha).2.le (hv.nn _ (hx (hs ha))))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun a ha _ =>
        mul_nonneg (hv.nn _ (hx ha)) (wtNN hv ((Count.traceSub ..).trans hx))
    exact hh.trans_eq (by ring)
  let Y := X \ H
  have hy : Y ⊆ X := Finset.sdiff_subset
  have hw : wt μ X/2 ≤ wt μ Y := by
    unfold Y
    linarith only [hb,wtDiff hs μ]
  have hy' := (half_pos hp).trans_le hw
  refine ⟨Y,hy,hw,?_⟩
  intro a _ ha
  have ha' : a ∈ Y := by
    by_contra hn
    simp [given,hn] at ha
  have hn := (Finset.mem_sdiff.mp ha').2
  have hl : wt μ (trace J a X) ≤ 2*e*wt μ X :=
    le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hy ha',h⟩)
  have ht : trace J a B ∩ Y ⊆ trace J a X := by
    intro b hb
    obtain ⟨hb,hy'⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_filter.mpr ⟨hy hy',(Finset.mem_filter.mp hb).2⟩
  rw [givenEq,div_le_iff₀ hy']
  apply ((wtMono hv ((Count.traceSub ..).trans hx) ht).trans hl).trans
  linarith only [mul_le_mul_of_nonneg_left hw he.le]

theorem support (hv : Law B ν) : wt ν (B.filter (fun a => 0 < ν a)) = 1 := by
  rw [← hv.one,wt,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  split
  · rfl
  next h => exact le_antisymm (hv.nn a ha) (le_of_not_gt h)

end SixVertexEH.Inc
end
end

-- Source IRows.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Inc
open Probe
variable {V : Type} {J : SimpleGraph V} {A B R X Y S T U L E : Finset V}
  {p y a b : V} {q x z m d e : ℝ} {t k n N : ℕ} {μ ν : V → ℝ}


theorem traceMass (J : SimpleGraph V) (X Y : Finset V) (ν : V → ℝ) :
    (∑ a ∈ X, wt ν (trace J a Y)) = ∑ b ∈ Y, ν b * sz (trace J b X) := by
  unfold wt trace
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have he : X.filter (fun a => J.Adj a b) = X.filter (J.Adj b) := by
    ext a
    simp [adj_comm]
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem rowMass (h : ColumnSetting J A B R N q) (hv : Law B ν) :
    (∑ a ∈ R, wt ν (trace J a B)) ≤ q^(1/4:ℝ)*sz R := by
  rw [traceMass]
  exact upperMean hv h.col_degree

theorem heavyRows (h : ColumnSetting J A B R N q) (hv : Law B ν) (hq : 0 < q)
    (hs : S ⊆ R) (he : ∀ a ∈ S, q^(1/8:ℝ) < wt ν (trace J a B)) :
    sz S ≤ q^(1/8:ℝ) * sz R := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < q^(1/8:ℝ))
  have ht : sz S * q^(1/8:ℝ) ≤ ∑ a ∈ R, wt ν (trace J a B) := by
    refine le_trans (by simp [sz] : sz S * q^(1/8:ℝ) ≤ ∑ _a ∈ S, q^(1/8:ℝ)) ?_
    exact (Finset.sum_le_sum (fun a ha => (he a ha).le)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => wtNN hv (Count.traceSub ..)))
  apply (ht.trans (rowMass h hv)).trans_eq
  rw [mul_right_comm (q^(1/8:ℝ)) _ _,← Real.rpow_add hq,show (1/8:ℝ)+1/8 = 1/4 by norm_num]

theorem available (h : ColumnSetting J A B R N q) (hv : Law B ν)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (he : E ⊆ R)
    (he' : sz E ≤ q^(1/25:ℝ)*sz R)
    (hl : 3*q^(1/100:ℝ)/8 ≤ wt (incidence J R B) L) :
    ∃ a ∈ R \ E, wt ν (trace J a B) ≤ q^(1/8:ℝ) ∧ q^3*N ≤ sz (trace J a B ∩ L) := by
  let H := R.filter (fun a => q^(1/8:ℝ) < wt ν (trace J a B))
  let K := E ∪ H
  have hh : H ⊆ R := Finset.filter_subset _ _
  have hk : K ⊆ R := Finset.union_subset he hh
  have hc := heavyRows h hv hq hh (fun _ h => (Finset.mem_filter.mp h).2)
  have hr := Marker.rowsPos h hq
  by_contra hn
  have hstep (a) (ha : a ∈ R) :
      sz (trace J a B ∩ L) / sz (trace J a B) ≤ (if a ∈ K then (1:ℝ) else 0) + q := by
    have hp := rowPos h hq ha
    split
    · exact (div_le_one_of_le₀ (Count.mono Finset.inter_subset_left) hp.le).trans
        (le_add_of_nonneg_right hq.le)
    next ht =>
      have ha' : a ∈ R \ E := Finset.mem_sdiff.mpr ⟨ha,fun h => ht (Finset.mem_union_left _ h)⟩
      have hv' : wt ν (trace J a B) ≤ q^(1/8:ℝ) :=
        le_of_not_gt fun h => ht (Finset.mem_union_right _ (show a ∈ H from Finset.mem_filter.mpr ⟨ha,h⟩))
      rw [zero_add,div_le_iff₀ hp]
      apply le_of_not_gt
      intro hg
      exact hn ⟨a,ha',hv',by linarith only [hg,mul_le_mul_of_nonneg_left (h.row_degree a ha) hq.le]⟩
  have hv' := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib,← Finset.sum_filter,
    show R.filter (fun a => a ∈ K) = K by ext; simp only [Finset.mem_filter]; exact
      ⟨And.right,fun ha => ⟨hk ha,ha⟩⟩] at hv'
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hv'
  change _ ≤ sz K + sz R * q at hv'
  rw [incidenceEq,le_div_iff₀ hr] at hl
  have h₁ : q^(1/25:ℝ) ≤ 1/16 * q^(1/100:ℝ) := Cut.decay hq hu (by norm_num)
  have h₂ : q^(1/8:ℝ) ≤ 1/16 * q^(1/100:ℝ) := Cut.decay hq hu (by norm_num)
  have h₃ : q ≤ 1/16 * q^(1/100:ℝ) := by
    simpa using (Cut.decay hq hu (by norm_num : (1:ℝ)/100+1/160 ≤ 1))
  have h₄ : sz K ≤ sz E + sz H := Count.unionBound _ _
  linarith only [hv',hl,h₄,he',hc,mul_le_mul_of_nonneg_right h₁ hr.le,
    mul_le_mul_of_nonneg_right h₂ hr.le,mul_le_mul_of_nonneg_right h₃ hr.le,
    show 0 < q^(1/100:ℝ)*sz R by positivity]

end SixVertexEH.Inc
end
end
