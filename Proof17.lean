import Proof16

-- Source OWeight.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}


omit [Fintype I] in
theorem weightedMarkov (f : V → ℝ) (hx : 0 < m) (hf : ∀ x ∈ X, 0 ≤ f x)
    (hs : ∑ x ∈ X, F.wt x*f x ≤ p*m) :
    F.mass (X.filter (fun x => m ≤ f x)) ≤ p := by
  let D := X.filter fun x => m ≤ f x
  apply le_of_mul_le_mul_right _ hx
  rw [mass,Finset.sum_mul]
  refine le_trans (b:=∑ x ∈ D, F.wt x*f x) ?_ ?_
  · exact Finset.sum_le_sum fun x hu =>
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hu).2 (F.pos _).le
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun x hh _ => mul_nonneg (F.pos x).le (hf _ hh))).trans hs

omit [Fintype I] in
theorem swapWeights (P : V → V → Prop) (X Y : Finset V) :
    ∑ x ∈ X, F.wt x * F.mass (Y.filter (P x)) =
    ∑ y ∈ Y, F.wt y * F.mass (X.filter fun x => P x y) := by
  simp only [mass,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : P x y <;> simp [hp,mul_comm]

omit [Fintype I] in
theorem markRows (P : V → V → Prop) (hx : 0 < m)
    (hs : ∀ y ∈ Y, F.mass (X.filter fun x => P x y) ≤ q)
    (hh : F.mass Y * q ≤ p*m) :
    F.mass (X.filter fun x => m ≤ F.mass (Y.filter (P x))) ≤ p := by
  apply F.weightedMarkov _ hx (fun _ _ => F.nn _)
  rw [F.swapWeights P X Y]
  refine le_trans ?_ hh
  rw [mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hs y hy) (F.pos _).le

omit [Fintype I] in
theorem retainMass (hu : X ⊆ Y ∪ Z) (hh : m ≤ F.mass X) (hs : F.mass Z ≤ p) :
    m-p ≤ F.mass Y := by
  linarith only [hh,hs,(F.mono hu).trans (F.unionLe _ _)]

end SixVertexEH.Dom.Band
end
end

-- Source OArc.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

def color (i j : Fin k) (b : Bool) := (R.W j).filter fun x => R.bit i x = b

def arc (i j : Fin k) := i < j ∧
  θ^200 * F.mass (R.W j) ≤ F.mass (R.color i j false) ∧
  θ^200 * F.mass (R.W j) ≤ F.mass (R.color i j true)

def error (i : Fin k) (p x : V) := ¬ (G.Adj x p ↔ R.bit i x = true)

def disagree (i j : Fin k) (p : V) := (R.W j).filter (R.error i p)
def bad (i j : Fin k) := (R.T i).filter fun p =>
  θ^200/2 * F.mass (R.W j) ≤ F.mass (R.disagree i j p)

theorem rowError (hij : i < j) (hx : x ∈ R.W j) :
    F.mass ((R.T i).filter fun p => R.error i p x) ≤ θ^900 := by
  cases hb : R.bit i x with
  | false =>
    refine (F.mono ?_).trans (R.zeroBit i j hij x hx hb).le
    intro p hp
    simp only [Finset.mem_filter,error,hb,trace] at hp ⊢
    exact ⟨hp.1,by simpa using hp.2⟩
  | true =>
    refine (F.mono ?_).trans (R.oneBit i j hij x hx hb).le
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hp,fun he => hn (iff_of_true
      (Finset.mem_filter.mp he).2 hb)⟩

theorem positive (he : 0 < θ) (i : Fin k) : 0 < F.mass (R.W i) :=
  (half_pos (lt_of_lt_of_le (by positivity) (R.large i))).trans_le (R.half i)

theorem fewBad (he : 0 < θ) (hij : i < j) : F.mass (R.bad i j) ≤ 2*θ^700 := by
  have := R.positive he j
  exact F.markRows (R.error i) (by positivity) (fun _ h => R.rowError hij h) (by exact le_of_eq (by ring))

theorem mixed (he : 0 < θ) (he' : θ ≤ 1/32)
    (ha : R.arc i j) (hx : x ∈ R.T i) (hn : x ∉ R.bad i j) :
    F.MixedAt G (R.T j) x (θ^800) := by
  have hs : F.mass (R.disagree i j x) ≤ θ^200/2 * F.mass (R.W j) :=
    le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
  have hl : θ^800 ≤ θ^200 * F.mass (R.W j) - θ^200/2 * F.mass (R.W j) := by
    have hh := (pow_le_pow_of_le_one he.le (show θ ≤ 1 by linarith) (by decide : 502 ≤ 800))
    have hu : θ^502 ≤ θ^501*(1/32) := by
      rw [show θ^502 = θ^501*θ by ring]
      exact mul_le_mul_of_nonneg_left he' (by positivity)
    have hw : θ^301/2 ≤ F.mass (R.W j) := by linarith [R.half j,R.large j]
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ θ^200 by positivity),
      show 0 < θ^501 by positivity]
  constructor
  · refine hl.trans (F.retainMass ?_ ha.2.2 hs)
    intro v hv
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hv
    by_cases h : G.Adj v x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨R.part _ hv,h.symm⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,fun hh => h (hh.mpr hb)⟩)
  · refine hl.trans (F.retainMass ?_ ha.2.1 hs)
    intro v hv
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hv
    by_cases h : G.Adj v x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hv,fun hh => by have := hh.mp h; simp [hb] at this⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨R.part _ hv,
      fun hu => h (Finset.mem_filter.mp hu).2.symm⟩)

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OCount.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

variable [Fintype I] {H : SimpleGraph I} {e : I → V}

omit [Fintype I] in
theorem witness (he : 0 < θ) (hcost : θ^900 + k*(2*θ^700) < θ^301)
    (hit : i < t) (hy : y ∈ R.W t) (hy' : R.bit i y = false)
    (hs : ∀ j ∈ S, i < j) :
    ∃ x ∈ R.T i, ¬ G.Adj x y ∧ ∀ j ∈ S, x ∉ R.bad i j := by
  have hb := (F.massUnion S (R.bad i)).trans (Finset.sum_le_sum (fun j hj =>
    R.fewBad he (hs j hj)))
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  have hk : (S.card:ℝ) ≤ k := Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq
    (Fintype.card_fin _))
  have hu := (F.unionLe (trace G y (R.T i)) (S.biUnion (R.bad i))).trans
    (add_le_add (R.zeroBit i t hit y hy hy').le
      (hb.trans (mul_le_mul_of_nonneg_right hk (by positivity))))
  obtain ⟨x,hx,hn⟩ := F.escape ((hu.trans_lt hcost).trans_le (R.large i))
  exact ⟨x,hx,fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h.symm⟩)),
    fun j hj hh => hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hh⟩))⟩

/-- The bound labelled dm:cnt in the manuscript. -/
theorem countArcs (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/32)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ a b, H.Adj a b → LowDegreePair G (F.block a) (F.block b) (θ^2000))
    (hcost : θ^900 + k*(2*θ^700) < θ^301)
    (hit : i < t) (hy : y ∈ R.W t) (hy' : R.bit i y = false)
    (hs : ∀ j ∈ S, R.arc i j ∧ j < t ∧ R.bit j y = true) :
    sz S < r := by
  obtain ⟨x,hx,hn,hu⟩ := R.witness he hcost hit hy hy' (fun j hj => (hs j hj).1.1)
  let U := Function.extend R.idx R.T (fun _ => ∅)
  have hU (a : Fin k) : U (R.idx a) = R.T a := R.idx.injective.extend_apply _ _ _
  have hx' := R.sub i hx
  have hy₁ := R.sub t (R.part t hy)
  have him : sz (S.image R.idx) = sz S := by rw [sz,Finset.card_image_of_injective _ R.idx.injective];rfl
  rw [← him]
  apply F.secondObservation (T:=U) hg hh he he' hα hd (F.sub _ hx') (F.sub _ hy₁) hn
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ha,hjt,hb⟩ := hs j hj
  rw [hU,F.own _ _ hx',F.own _ _ hy₁]
  exact ⟨R.idx.injective.ne ha.1.ne',R.idx.injective.ne hjt.ne,R.sub j,R.robust j,
    (R.oneBit j t hjt y hy hb).le,R.mixed he he' ha hx (hu j hj)⟩

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OTriple.lean
section
noncomputable section
open scoped Classical
namespace SixVertexEH.Average
variable {V : Type} {X : Finset V} {w : V → V → V → ℝ} {d : ℝ} {k : ℕ}

/-- Ordered triple cost with no charge on a repeated position. -/
def triples (w : V → V → V → ℝ) (X : Finset V) :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, w a b c

theorem eraseTriples (w : V → V → V → ℝ) (X : Finset V)
    (hd : ∀ a b c, w a b c ≠ 0 → a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∑ x ∈ X, triples w (X.erase x) = (sz X - 3)*triples w X := by
  let f (a b c x : V) := if a ≠ x ∧ b ≠ x ∧ c ≠ x then w a b c else 0
  have he (x : V) : triples w (X.erase x) = ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, f a b c x := by
    have hx : X.erase x = X.filter fun a => a ≠ x := by
      ext a
      simp [and_comm]
    rw [triples,hx]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = x
    · simp [f,ha]
    rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = x
    · simp [f,hb]
    simp [f,ha,hb]
  have hs (a b c) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
      ∑ x ∈ X, f a b c x = (sz X - 3)*w a b c := by
    by_cases hn : w a b c = 0
    · simp [f,hn]
    obtain ⟨hab,hac,hbc⟩ := hd a b c hn
    have hu : X.filter (fun x => a ≠ x ∧ b ≠ x ∧ c ≠ x) = X \ {a,b,c} := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_insert,
        Finset.mem_singleton,ne_eq,not_or]
      grind
    have ht : ({a,b,c} : Finset V) ⊆ X := by simp [Finset.insert_subset,ha,hb,hc]
    have hv := Count.sub ht
    rw [show sz ({a,b,c} : Finset V) = 3 by simp [sz,hab,hac,hbc]] at hv
    unfold f
    rw [← Finset.sum_filter,hu,Finset.sum_const,nsmul_eq_mul,← hv]
    rfl
  rw [Finset.sum_congr rfl (fun x _ => he x),Finset.sum_comm,triples,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c hc => hs _ _ _ ha hb hc)

end SixVertexEH.Average
end
end

-- Source OTrim.lean
section
noncomputable section
open scoped Classical
namespace SixVertexEH.Average
variable {V : Type} {X : Finset V} {w : V → V → V → ℝ} {d : ℝ} {k : ℕ}

theorem trimTriples (hd : ∀ a b c, w a b c ≠ 0 → a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hp : 0 ≤ d) (ht : triples w X ≤ d * sz X^3) (hk : 2 ≤ k) (hk' : k ≤ X.card) :
    ∃ Y ⊆ X, Y.card = k ∧ triples w Y ≤ d * sz Y^3 := by
  induction X using Finset.eraseInduction with
  | _ X ih =>
    rcases hk'.eq_or_lt with he|hl
    · exact ⟨X,Finset.Subset.refl _,he.symm,ht⟩
    have hx : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x,hx',hu⟩ := atMost (fun x => triples w (X.erase x)) hx
    rw [eraseTriples w X hd] at hu
    have he : sz (X.erase x) = sz X - 1 := by
      have hh : sz (X.erase x) + 1 = sz X := by
        unfold sz
        exact_mod_cast Finset.card_erase_add_one hx'
      linarith
    have h₃ : 3 ≤ sz X := by
      unfold sz
      exact_mod_cast (by omega : 3 ≤ X.card)
    have hc : triples w (X.erase x) ≤ d * sz (X.erase x)^3 := by
      apply le_of_mul_le_mul_left _ (Count.pos hx)
      refine (hu.trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₃))).trans ?_
      rw [he]
      linarith only [mul_nonneg (mul_nonneg hp (Count.nn X))
        (show 0 ≤ 3*sz X-1 by linarith)]
    obtain ⟨Y,hs,hk,hh⟩ := ih x hx' hc (by rw [Finset.card_erase_of_mem hx'];omega)
    exact ⟨Y,hs.trans (Finset.erase_subset ..),hk,hh⟩

end SixVertexEH.Average
end
end

-- Source OCharge.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)


def violates (t i : Fin k) (y : V) : Finset (Fin k) :=
  Finset.univ.filter fun j => R.arc i j ∧ j < t ∧ R.bit i y = false ∧ R.bit j y = true

theorem memV : j ∈ R.violates t i y ↔
    R.arc i j ∧ j < t ∧ R.bit i y = false ∧ R.bit j y = true := by
  simp [violates]

def offenders (t i j : Fin k) := (R.W t).filter fun y => j ∈ R.violates t i y

def charge (t i j : Fin k) := F.mass (R.offenders t i j) / F.mass (R.W t)

theorem chargeNN (t i j : Fin k) : 0 ≤ R.charge t i j := div_nonneg (F.nn _) (F.nn _)

theorem chargeDiag (t i j : Fin k) (h : R.charge t i j ≠ 0) :
    t ≠ i ∧ t ≠ j ∧ i ≠ j := by
  have hm : 0 < F.mass (R.offenders t i j) :=
    lt_of_le_of_ne (F.nn _) (fun he => h (by rw [charge,← he,zero_div]))
  obtain ⟨x,hx⟩ := F.nonempty hm
  obtain ⟨ha,hj,_⟩ := R.memV.mp (Finset.mem_filter.mp hx).2
  exact ⟨(ha.1.trans hj).ne',hj.ne',ha.1.ne⟩

theorem chargeBound (he : 0 < θ) (hc : ∀ t i, ∀ y ∈ R.W t, sz (R.violates t i y) ≤ r) :
    Average.triples R.charge Finset.univ ≤ (k:ℝ)^2*r := by
  have step (t i) : ∑ j, R.charge t i j ≤ r := by
    unfold charge
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (R.positive he t)]
    have sum (x : V) (hx : x ∈ R.W t) :
        ∑ j : Fin k, (if j ∈ R.violates t i x then F.wt x else 0) ≤ r * F.wt x := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Count.mono
        (show Finset.univ.filter (fun j => j ∈ R.violates t i x) ⊆ R.violates t i x from
          fun _ hj => (Finset.mem_filter.mp hj).2)).trans (hc t i x hx)) (F.pos _).le
    unfold offenders Band.mass
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum sum
  refine le_trans (b:=∑ _t : Fin k, ∑ _i : Fin k, r)
    (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => step t i) ?_
  simp [sq,mul_assoc]

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OClean.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)


theorem cleanOne (he : 0 < θ) (hS : Average.triples R.charge S ≤ 1/2) (ht : t ∈ S) :
    ∃ D ⊆ R.W t, F.mass (R.W t)/2 ≤ F.mass D ∧
      ∀ y ∈ D, ∀ i ∈ S, ∀ j ∈ S, R.arc i j → j < t → R.bit j y = true → R.bit i y = true := by
  have hb : ∑ i ∈ S, ∑ j ∈ S, R.charge t i j ≤ 1/2 :=
    (Finset.single_le_sum (f:=fun t => ∑ i ∈ S, ∑ j ∈ S, R.charge t i j)
      (fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        R.chargeNN u i j) ht).trans hS
  unfold charge at hb
  simp only [div_eq_mul_inv,← Finset.sum_mul] at hb
  rw [← div_eq_mul_inv,div_le_iff₀ (R.positive he t)] at hb
  let U := fun i => S.biUnion (R.offenders t i)
  have hu : ∑ i ∈ S, F.mass (U i) ≤ F.mass (R.W t)/2 :=
    (Finset.sum_le_sum (fun i _ => F.massUnion S (R.offenders t i))).trans
      (hb.trans_eq (by ring))
  obtain ⟨D,hd,hw,hn⟩ := F.massAvoid S U hu
  refine ⟨D,hd,hw,?_⟩
  intro y hy i hi j hj ha hlt hbit
  cases hh : R.bit i y with
  | true => rfl
  | false =>
    exact (hn y hy i hi (Finset.mem_biUnion.mpr ⟨j,hj,
      Finset.mem_filter.mpr ⟨hd hy,R.memV.mpr ⟨ha,hlt,hh,hbit⟩⟩⟩)).elim

structure Clean (R : F.Rows G k θ) (S : Finset (Fin k)) (D : Fin k → Finset V) : Prop where
  sub : ∀ i ∈ S, D i ⊆ R.W i
  half : ∀ i ∈ S, F.mass (R.W i)/2 ≤ F.mass (D i)
  monotone : ∀ t ∈ S, ∀ y ∈ D t, ∀ i ∈ S, ∀ j ∈ S, R.arc i j → j < t →
    R.bit j y = true → R.bit i y = true

theorem clean (he : 0 < θ) (hc : ∀ t i, ∀ y ∈ R.W t, sz (R.violates t i y) ≤ r)
    (hl : 2 ≤ l) (hl' : l ≤ k) (hq : 0 ≤ q) (ht : (k:ℝ)^2*r ≤ q*k^3)
    (hu : q*(l:ℝ)^3 ≤ 1/2) :
    ∃ S : Finset (Fin k), S.card = l ∧ ∃ D, R.Clean S D := by
  have hs : Average.triples R.charge Finset.univ ≤ q * sz (Finset.univ : Finset (Fin k))^3 := by
    rw [Count.univ,Fintype.card_fin]
    exact (R.chargeBound he hc).trans ht
  obtain ⟨S,_,hsize,hh⟩ := Average.trimTriples R.chargeDiag hq hs hl (by simpa using hl')
  have hS : Average.triples R.charge S ≤ 1/2 := hh.trans (by simpa [sz,hsize] using hu)
  choose! D hd hw hn using fun t (ht : t ∈ S) => R.cleanOne he hS ht
  exact ⟨S,hsize,D,hd,hw,hn⟩

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OLevels.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

variable {D : Fin k → Finset V}

/-- Transitive order containing the retained arcs. A chain has exactly
the monotonicity of earlier bits used along a path. -/
def precedes (S : Finset (Fin k)) (D : Fin k → Finset V) (i j : Fin k) :=
  i < j ∧ ∀ t ∈ S, j < t → ∀ y ∈ D t, R.bit j y = true → R.bit i y = true

theorem levels (hc : R.Clean S D) (hr : 1 ≤ r) (hs : r^2 ≤ sz S) :
    ∃ E ⊆ S, r ≤ sz E ∧
      ((∀ i ∈ E, ∀ j ∈ E, i < j → R.precedes S D i j) ∨
       (∀ i ∈ E, ∀ j ∈ E, ¬R.arc i j)) := by
  by_contra hn
  let n := ⌈r⌉₊-1
  have bound (A : Finset (Fin k)) (ha : A ⊆ S)
      (hh : (∀ i ∈ A, ∀ j ∈ A, i < j → R.precedes S D i j) ∨
       (∀ i ∈ A, ∀ j ∈ A, ¬R.arc i j)) : A.card ≤ n := by
    have hl : sz A < r := lt_of_not_ge (fun hu => hn ⟨A,ha,hu,hh⟩)
    have ht : (A.card:ℝ) < (⌈r⌉₊:ℝ) := hl.trans_le (Nat.le_ceil _)
    have : A.card < ⌈r⌉₊ := by exact_mod_cast ht
    unfold n;omega
  have hcard : S.card ≤ n*n := by
    apply Tiers.orderBound S (R.precedes S D) (fun _ _ hi => lt_irrefl _ hi.1)
    · intro i _ j _ k _ hij hjk
      exact ⟨hij.1.trans hjk.1,fun t ht h y hy hb =>
        hij.2 t ht (hjk.1.trans h) y hy (hjk.2 t ht h y hy hb)⟩
    · intro A ha h
      apply bound A ha
      left
      intro i hi j hj hij
      exact (h i hi j hj hij.ne).resolve_right (fun hu => hij.not_ge hu.1.le)
    intro A ha h
    apply bound A ha
    right
    intro i hi j hj harc
    exact h i hi j hj ⟨harc.1,fun t ht hlt y hy =>
      hc.monotone t ht y hy i (ha hi) j (ha hj) harc hlt⟩
  have hp : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hl : (n:ℝ) < r := by
    unfold n
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r)]
  have hh : sz S ≤ (n:ℝ)*n := by unfold sz;exact_mod_cast hcard
  rw [sq] at hs
  exact (mul_self_lt_mul_self (Nat.cast_nonneg _) hl).not_ge (hs.trans hh)

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OString.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

variable {D : Fin k → Finset V}

def initialBits (E : Finset (Fin k)) (t : Fin k) (x : V) :=
  E.filter fun i => i < t ∧ R.bit i x = true

theorem nested (hs : E ⊆ S)
    (h : ∀ i ∈ E, ∀ j ∈ E, i < j → R.precedes S D i j)
    (ht : t ∈ E) (hx : x ∈ D t) (hy : y ∈ D t) :
    R.initialBits E t x ⊆ R.initialBits E t y ∨ R.initialBits E t y ⊆ R.initialBits E t x := by
  by_contra! hn
  obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp hn.1
  obtain ⟨j,hj,hb⟩ := Finset.not_subset.mp hn.2
  have hij : i ≠ j := fun e => ha (e.symm ▸ hj)
  obtain ⟨hi,hit,hix⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hjt,hjy⟩ := Finset.mem_filter.mp hj
  rcases lt_or_gt_of_ne hij with h₁|h₁
  · exact ha (Finset.mem_filter.mpr ⟨hi,hit,(h _ hi _ hj h₁).2 _ (hs ht) hjt y hy hjy⟩)
  exact hb (Finset.mem_filter.mpr ⟨hj,hjt,(h _ hj _ hi h₁).2 _ (hs ht) hit x hx hix⟩)

theorem prefixClass (he : 0 < θ) (hc : R.Clean S D) (hs : E ⊆ S)
    (h : ∀ i ∈ E, ∀ j ∈ E, i < j → R.precedes S D i j)
    (ht : t ∈ E) :
    ∃ U ⊆ D t, F.mass (D t) ≤ sz S * F.mass U ∧
      ∀ i ∈ E, i < t → ∀ x ∈ U, ∀ y ∈ U, R.bit i x = R.bit i y := by
  have hg (x) (_ : x ∈ D t) : (R.initialBits E t x).card ∈ Finset.range S.card := by
    apply Finset.mem_range.mpr
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Finset.card_le_card hs)
    exact ⟨Finset.filter_subset ..,fun hu => lt_irrefl t (Finset.mem_filter.mp (hu ht)).2.1⟩
  have hn := F.nonempty ((half_pos (R.positive he t)).trans_le (hc.half t (hs ht)))
  obtain ⟨U,hu,hw,hv⟩ := FHouse.largest (fun x => (R.initialBits E t x).card)
    _ hn hg (Finset.card_range _).le
  refine ⟨U,hu,?_,?_⟩
  · have sub := (hc.sub t (hs ht)).trans ((R.part t).trans (R.sub t))
    rw [F.part sub,F.part (hu.trans sub),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold sz;exact_mod_cast hw) (Count.nn _)
  intro i hi hit x hx y hy
  have eq : R.initialBits E t x = R.initialBits E t y := by
    rcases R.nested hs h ht (hu hx) (hu hy) with hh|hh
    · exact Finset.eq_of_subset_of_card_le hh (hv x hx y hy).ge
    exact (Finset.eq_of_subset_of_card_le hh (hv x hx y hy).le).symm
  have iff : R.bit i x = true ↔ R.bit i y = true := by
    have := Finset.ext_iff.mp eq i
    simpa [initialBits,hi,hit] using this
  exact Bool.eq_iff_iff.mpr iff

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OPair.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)


theorem fractionLe (hx : X ⊆ F.block i) (hy : Y ⊆ F.block i)
    (h : F.mass X ≤ p * F.mass Y) : sz X ≤ p * sz Y := by
  rw [F.part hx,F.part hy,← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (Count.pos (F.ne i))).mp h

/-- A small exceptional fraction of rows and a uniform bound on all
other rows suffice for the pair density estimate. -/
theorem pairError (hx : X ⊆ F.block i) (hy : Y ⊆ F.block j)
    (hX : 0 < F.mass X) (hY : 0 < F.mass Y)
    (hb : F.mass B ≤ p*F.mass X) (hq : 0 ≤ q)
    (h : ∀ x ∈ X, x ∉ B → F.mass (trace G x Y) ≤ q*F.mass Y) :
    density G X Y ≤ p+q := by
  rw [Count.densityIff (Count.pos (F.nonempty hX)) (Count.pos (F.nonempty hY)),Count.sumDegree]
  have h₁ : sz (X.filter fun x => x ∈ B) ≤ p*sz X := by
    apply F.fractionLe ((Finset.filter_subset ..).trans hx) hx
    exact (F.mono (fun _ hh => (Finset.mem_filter.mp hh).2)).trans hb
  have h₂ (x) (hh : x ∈ X) :
      (degIn G x Y:ℝ) ≤ (if x ∈ B then sz Y else 0) + q*sz Y := by
    split
    · exact (Count.mono (Count.traceSub G x Y)).trans
        (le_add_of_nonneg_right (mul_nonneg hq (Count.nn _)))
    next hn =>
      rw [zero_add]
      exact F.fractionLe ((Count.traceSub ..).trans hy) hy (h _ hh hn)
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  unfold sz at *
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) Y.card)]

end SixVertexEH.Dom.Band
end
end

-- Source OError.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

variable {X Y : Finset V}

/-- A bit shared by most of the later rows. -/
def alike (i : Fin k) (Y : Finset V) :=
  ∃ (b : Bool) (B : Finset V), F.mass B ≤ 2*θ^200*F.mass Y ∧
    ∀ y ∈ Y, y ∉ B → R.bit i y = b

theorem mostly (hij : i < j) (hn : ¬R.arc i j)
    (hy : Y ⊆ R.W j) (hw : F.mass (R.W j)/2 ≤ F.mass Y) : R.alike i Y := by
  have hu : θ^200*F.mass (R.W j) ≤ 2*θ^200*F.mass Y := by
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ θ^200 by positivity)]
  by_cases h : θ^200 * F.mass (R.W j) ≤ F.mass (R.color i j false)
  · have hl : F.mass (R.color i j true) ≤ θ^200 * F.mass (R.W j) :=
      le_of_not_ge fun he => hn ⟨hij,h,he⟩
    refine ⟨false,_,hl.trans hu,?_⟩
    intro y h₁ h₂
    cases hb : R.bit i y with
    | true => exact (h₂ (Finset.mem_filter.mpr ⟨hy h₁,hb⟩)).elim
    | false => rfl
  refine ⟨true,R.color i j false,(le_of_not_ge h).trans hu,?_⟩
  intro y h₁ h₂
  cases hb : R.bit i y with
  | false => exact (h₂ (Finset.mem_filter.mpr ⟨hy h₁,hb⟩)).elim
  | true => rfl

theorem small (he : 0 < θ) (he' : θ ≤ 1/32) (hij : i < j)
    (hx : X ⊆ R.T i) (hy : Y ⊆ R.W j)
    (hw : θ^305 ≤ F.mass X) (hw' : θ^305 ≤ F.mass Y) (ha : R.alike i Y) :
    min (density G X Y) (density Gᶜ X Y) ≤ θ^180 := by
  have h₀ : θ ≤ 1 := by linarith
  have hl : θ^900 ≤ θ^200 * F.mass X :=
    (pow_le_pow_of_le_one he.le h₀ (by decide : 505 ≤ 900)).trans
      ((show θ^505 = θ^200*θ^305 by ring).le.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hc : 2*θ^200 + θ^200 ≤ θ^180 := by
    have h₁ : θ^181 ≤ θ^180*(1/32) := by
      rw [show θ^181 = θ^180*θ by ring]
      exact mul_le_mul_of_nonneg_left he' (by positivity)
    linarith [pow_le_pow_of_le_one he.le h₀ (by decide : 181 ≤ 200),
      show 0 < θ^180 by positivity]
  have hX := hx.trans (R.sub i)
  have hY := (hy.trans (R.part j)).trans (R.sub j)
  have hX' := lt_of_lt_of_le (show 0 < θ^305 by positivity) hw
  have hY' := lt_of_lt_of_le (show 0 < θ^305 by positivity) hw'
  obtain ⟨b,B,hb,hu⟩ := ha
  rw [Count.densitySwap G,Count.densitySwap Gᶜ]
  cases b with
  | false =>
    refine (min_le_left _ _).trans ((F.pairError hY hX hY' hX' hb
      (by positivity : 0 ≤ θ^200) ?_).trans hc)
    intro y h₁ h₂
    exact (F.mono (Count.traceMono G y hx)).trans
      ((R.zeroBit i j hij _ (hy h₁) (hu _ h₁ h₂)).le.trans hl)
  | true =>
    refine (min_le_right _ _).trans ((F.pairError hY hX hY' hX' hb
      (by positivity : 0 ≤ θ^200) ?_).trans hc)
    intro y h₁ h₂
    refine (F.mono ?_).trans ((R.oneBit i j hij _ (hy h₁) (hu _ h₁ h₂)).le.trans hl)
    intro z hz
    simp only [trace,Finset.mem_filter,compl_adj] at hz
    exact Finset.mem_sdiff.mpr ⟨hx hz.1,fun h => hz.2.2 (Finset.mem_filter.mp h).2⟩

end SixVertexEH.Dom.Band.Rows
end
end

-- Source ORetain.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band.Rows
variable {I V : Type} {F : Band I V} {G : SimpleGraph V} {θ r q h : ℝ}
  {k l : ℕ} {i j t : Fin k} {x y z : V} {E S : Finset (Fin k)} (R : F.Rows G k θ)

variable {D : Fin k → Finset V}

/-- Retain the largest bit class on a chain, or use the no-arc
estimate directly. In either case all retained rows fit one bound. -/
theorem retain (he : 0 < θ) (hc : R.Clean S D) (hs : E ⊆ S)
    (hu : 1 ≤ sz S) (hw : sz S * θ^305 ≤ θ^301/4)
    (h : (∀ i ∈ E, ∀ j ∈ E, i < j → R.precedes S D i j) ∨ (∀ i ∈ E, ∀ j ∈ E, ¬ R.arc i j)) :
    ∃ U : Fin k → Finset V, (∀ j ∈ E, U j ⊆ R.W j ∧ θ^305 ≤ F.mass (U j)) ∧
      ∀ i ∈ E, ∀ j ∈ E, i < j → R.alike i (U j) := by
  have hl (j) (hj : j ∈ E) : sz S * θ^305 ≤ F.mass (D j) := by
    linarith [R.large j,R.half j,hc.half j (hs hj)]
  rcases h with h|h
  · choose! U hU hW hf using fun t (ht : t ∈ E) => R.prefixClass he hc hs h ht
    have h₁ (j) (hj : j ∈ E) : θ^305 ≤ F.mass (U j) :=
      le_of_mul_le_mul_left ((hl j hj).trans (hW j hj)) (by linarith)
    refine ⟨U,fun j hj => ⟨(hU j hj).trans (hc.sub j (hs hj)),h₁ j hj⟩,?_⟩
    intro i hi j hj hij
    obtain ⟨x,hx⟩ := F.nonempty (lt_of_lt_of_le (by positivity) (h₁ j hj))
    exact ⟨R.bit i x,∅,by rw [F.empty]; exact mul_nonneg (by positivity) (F.nn _),
      fun y hy _ => hf j hj i hi hij _ hy _ hx⟩
  refine ⟨D,fun j hj => ⟨hc.sub j (hs hj),?_⟩,
    fun i hi j hj hij => R.mostly hij (h _ hi _ hj) (hc.sub j (hs hj)) (hc.half j (hs hj))⟩
  exact (le_mul_of_one_le_left (by positivity) hu).trans (hl j hj)

def family (G : SimpleGraph V) (F : Band I V) (r q h : ℝ) :=
  ∃ l : ℕ, r ≤ (l:ℝ) ∧ ∃ (ι : Fin l ↪ I) (B : Fin l → Finset V),
    (∀ i, B i ⊆ F.block (ι i) ∧ (B i).Nonempty ∧ q * sz (F.block (ι i)) ≤ sz (B i)) ∧
    SmallError G B h

theorem finish (he : 0 < θ) (he' : θ ≤ 1/32) (hc : R.Clean S D)
    (hu : 1 ≤ sz S) (hw : sz S * θ^305 ≤ θ^301/4) (hr : 1 ≤ r) (hs : r^2 ≤ sz S) :
    family G F r (θ^305) (θ^180) := by
  obtain ⟨E,hE,hsize,hh⟩ := R.levels hc hr hs
  obtain ⟨U,hs',ha⟩ := R.retain he hc hE hu hw hh
  obtain ⟨g,hg⟩ := Band.indexSample (le_refl E.card)
  have he₁ (i) (hi : i ∈ E) := (hs' i hi).1.trans (R.part i)
  have small (i) (hi : i ∈ E) (j) (hj : j ∈ E) (hij : i < j) :=
    R.small he he' hij (he₁ i hi) (hs' j hj).1 (hs' i hi).2 (hs' j hj).2 (ha i hi j hj hij)
  refine ⟨E.card,hsize,g.trans R.idx,fun j => U (g j),?_,?_⟩
  · intro i
    have hb := (he₁ _ (hg i)).trans (R.sub _)
    exact ⟨hb,F.nonempty (lt_of_lt_of_le (by positivity) (hs' _ (hg i)).2),
      (F.relative hb).mp (hs' _ (hg i)).2⟩
  intro i j hij
  rcases lt_or_gt_of_ne (g.injective.ne hij) with h₁|h₁
  · exact small _ (hg i) _ (hg j) h₁
  rw [Count.densitySwap G,Count.densitySwap Gᶜ]
  exact small _ (hg j) _ (hg i) h₁

end SixVertexEH.Dom.Band.Rows
end
end

-- Source OScale2.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}
variable {θ l : ℝ}

set_option maxHeartbeats 900000 in
theorem sampleRates (hn : 256 ≤ n) (hk : n^30 ≤ k) (hk' : k ≤ 2*n^30)
    (hl : n^5 ≤ l) (hl' : l ≤ 2*n^5) :
    2 ≤ l ∧ l ≤ k ∧ k < n^5000 ∧
    k*(1/(4*n^30)) ≤ 1/2 ∧ k*(1+n) ≤ (n^5000-k)*(1/(4*n^30)) ∧
    k^2*n ≤ 1/n^29*k^3 ∧ 1/n^29*l^3 ≤ 1/2 ∧ n^2 ≤ l ∧ k ≤ n^10000 := by
  have h : 1 ≤ n := by linarith
  have h₀ : 0 < n := by linarith
  have hl₀ : 0 ≤ l := (by positivity : 0 ≤ n^5).trans hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,(pow_le_pow_right₀ h (by decide)).trans hl,?_⟩
  · linarith [gap hn 0 5 (by decide)]
  · linarith [gap hn 5 30 (by decide),show 0 < n^5 by positivity]
  · linarith [gap hn 30 5000 (by decide),show 0 < n^30 by positivity]
  · field_simp
    linarith
  · rw [mul_one_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
      (by positivity : 0 ≤ 1+n)) (by positivity : 0 ≤ 4*n^30)).trans ?_
    linarith [gap hn 30 5000 (by decide),gap hn 60 5000 (by decide),
      gap hn 61 5000 (by decide),show 0 < n^5000 by positivity]
  · have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
    field_simp
    exact hk
  · apply le_trans (b:=1/n^29*(2*n^5)^3) (by gcongr)
    field_simp
    linarith [gap hn 0 14 (by decide)]
  · linarith [gap hn 30 10000 (by decide),show 0 < n^30 by positivity]

theorem lossRates (he : 0 < θ) (ht : 32 ≤ t) (he' : θ ≤ 1/t)
    (hk : k ≤ t) (hl : l ≤ k) :
    θ ≤ 1/32 ∧ θ^900 + k*(2*θ^700) < θ^301 ∧ l*θ^305 ≤ θ^301/4 := by
  have hu := he'.trans (one_div_le_one_div_of_le (by norm_num) ht)
  have h : θ ≤ 1 := by linarith
  have h₁ : k*θ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hk he.le).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith : 0 < t)).mp he')
  have h₂ : θ^302 ≤ θ^301*(1/32) := by
    rw [show θ^302 = θ^301*θ by ring]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have h₃ : 0 < θ^301 := by positivity
  refine ⟨hu,?_,?_⟩
  · linarith [pow_le_pow_of_le_one he.le h (by decide : 302 ≤ 900),
      pow_le_pow_of_le_one he.le h (by decide : 302 ≤ 699),
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ θ^699 by positivity)]
  · linarith [pow_le_pow_of_le_one he.le h (by decide : 302 ≤ 304),
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ θ^304 by positivity),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ θ^305 by positivity)]

end SixVertexEH.Dom
end
end

-- Source OFinal.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)
variable [Fintype I] {l n : ℕ} {h u v w r θ : ℝ}

variable {H : SimpleGraph I} {e : I → V}

set_option maxHeartbeats 900000 in
theorem afterTests (hg : Avoids G domino) (hh : Handles G F.block e)
    (he : 0 < θ) (he' : θ ≤ 1/r^10000)
    (hα : (H.indepNum:ℝ) < r)
    (hd : ∀ a b, H.Adj a b → LowDegreePair G (F.block a) (F.block b) (θ^2000))
    (hr : 256 ≤ r) (hk : r^30 ≤ k) (hk' : (k:ℝ) ≤ 2*r^30)
    (hl : r^5 ≤ l) (hl' : (l:ℝ) ≤ 2*r^5)
    (hn : ∀ i, ¬ SparsePart Gᶜ (F.block i) (θ^201) (θ^70))
    (ho : F.Ordered G F.pool k (r^5000) (θ^200)) :
    Rows.family G F r (θ^305) (θ^180) := by
  have hr₀ : 0 < r := by linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := sampleRates hr hk hk' hl hl'
  have ht : 32 ≤ r^10000 := by linarith [gap hr 0 10000 (by decide)]
  obtain ⟨hu,hcost,hw⟩ := lossRates he ht he' h₉ h₂
  obtain ⟨L,T,hL⟩ := F.eligible he hu hn ho
  obtain ⟨R⟩ := F.getRows hg hh he hu hα hd hL hr₀.le h₃ (by positivity) h₄ h₅
  have hc (t i : Fin k) (y) (hy : y ∈ R.W t) : sz (R.violates t i y) ≤ r := by
    by_cases hs : (R.violates t i y).Nonempty
    · obtain ⟨j,hj⟩ := hs
      obtain ⟨ha,hjt,hb,_⟩ := R.memV.mp hj
      refine (R.countArcs hg hh he hu hα hd hcost (ha.1.trans hjt) hy hb ?_).le
      intro v hv
      exact ⟨(R.memV.mp hv).1,(R.memV.mp hv).2.1,(R.memV.mp hv).2.2.2⟩
    simpa [Finset.not_nonempty_iff_eq_empty.mp hs,sz] using hr₀.le
  obtain ⟨S,hS,D,hD⟩ := R.clean he hc (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by positivity) h₆ h₇
  have eq : sz S = l := by rw [sz,hS]
  exact R.finish he hu hD (by linarith) (by rw [eq];exact hw)
    (by linarith) (by rw [eq];exact h₈)

end SixVertexEH.Dom.Band
end
end

-- Source OLemma.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

set_option maxHeartbeats 1000000 in
/-- Lemma 12.8. A transversal clique, a nearly complete subset, or small error. -/
theorem lem_12_8 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / (r : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A : Fin r → Finset (Fin n)) (b : Fin r → Fin n), Blocks Finset.univ A 0 →
    Handles G A b → ∀ F : SimpleGraph (Fin r), (F.indepNum : ℝ) < (r : ℝ) ^ ((1 : ℝ) / 10000) →
    (∀ i j, F.Adj i j → LowDegreePair G (A i) (A j) (θ ^ 2000)) →
    (∃ (S : Finset (Fin r)) (f : Fin r → Fin n), ⌈(r : ℝ) ^ ((3 : ℝ) / 1000)⌉₊ ≤ S.card ∧
      (∀ i ∈ S, f i ∈ A i) ∧ G.IsClique (f '' (S : Set (Fin r)))) ∨
    (∃ i, SparsePart Gᶜ (A i) (θ ^ 201) (θ ^ 70)) ∨
    ErrorSub G A ((r : ℝ) ^ ((1 : ℝ) / 100000)) (θ ^ 305) (θ ^ 180) := by
  refine ⟨⌈(256:ℝ)^10000⌉₊,?_⟩
  intro r hr θ he he' n G hg A b ha hh H hα hd
  have ht : (256:ℝ)^10000 ≤ r := Nat.ceil_le.mp hr
  have hr₀ : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) ht
  have hr₁ : 1 ≤ (r:ℝ) := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 256)).trans ht
  let _ : Nonempty (Fin r) := ⟨⟨0,Nat.cast_pos.mp hr₀⟩⟩
  obtain ⟨F,rfl⟩ := Dom.Band.label ha
  let a := (r:ℝ)^(1/10000:ℝ)
  have ha' : 256 ≤ a := by
    have h := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/10000)
    rw [← Real.rpow_natCast_mul (by norm_num),
      show (↑(10000:ℕ):ℝ)*(1/10000) = 1 by norm_num,Real.rpow_one] at h
    exact h
  have ha₁ : 1 ≤ a := by linarith
  have ha₂ : a^10000 = r := by
    unfold a
    rw [← Real.rpow_mul_natCast hr₀.le,
      show (1/10000:ℝ)*(↑(10000:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  have ha₃ : a^30 = (r:ℝ)^(3/1000:ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast hr₀.le]
    norm_num
  have ha₄ : (r:ℝ)^(1/100000:ℝ) ≤ a :=
    Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
  let k := ⌈a^30⌉₊
  let l := ⌈a^5⌉₊
  have bound (d : ℕ) : (⌈a^d⌉₊:ℝ) ≤ 2*a^d := by
    have hu := one_le_pow₀ (n:=d) ha₁
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ a^d)]
  have hk : a^30 ≤ k := Nat.le_ceil _
  have h₀ : 1 ≤ k := Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < a) _)
  rw [← ha₃]
  by_cases cl : F.rainbow G k
  · exact Or.inl (F.rainbowIndex cl)
  right
  by_cases sp : ∃ i, SparsePart Gᶜ (F.block i) (θ^201) (θ^70)
  · exact Or.inl sp
  right
  push Not at sp
  have hu : θ ≤ 1/a^10000 := by rw [ha₂];exact he'
  have ht' : a^10000 = Fintype.card (Fin r) := by rw [Fintype.card_fin,ha₂]
  rcases F.startOrder ha' he hu ht' h₀ (bound 30) cl with ho|ho
  · obtain ⟨u,hw,ι,B,hb,hb'⟩ := F.afterTests hg hh he hu hα hd ha' hk (bound 30)
      (show a^5 ≤ l from Nat.le_ceil _) (bound 5) sp ho
    exact ⟨u,ha₄.trans hw,ι,B,hb,hb'⟩
  obtain ⟨ι,B,hb,hb'⟩ := F.untag (by positivity : 0 < θ^305) (Or.inr ho)
  refine ⟨k,ha₄.trans ((le_self_pow₀ ha₁ (by decide : (30:ℕ) ≠ 0)).trans hk),ι,B,hb,?_⟩
  intro i j hij
  rcases hb' with hc|hc
  · exact Dom.zeroBoth (by positivity) (Or.inl (hc hij))
  exact (min_le_left _ _).trans (hc hij)

end SixVertexEH
end
end

-- Source JUniform.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem mixedUp (hs : X ⊆ Y) (h : Mixed G a X) : Mixed G a Y :=
  ⟨fun hh => h.1 fun _ hx => hh _ (hs hx),fun hh => h.2 fun _ hx => hh _ (hs hx)⟩

theorem uniformKeep {ι : Fin s ↪ Fin t} {C D : Fin s → Finset V}
    (h : OneUniform G A B) (ha : Retained A ι C p) (hb : Retained B ι D p) :
    OneUniform G C D := by
  intro i j hij
  rcases h _ _ (ι.injective.ne hij) with h|h
  · exact Or.inl fun _ hx hm => h _ ((ha i).1 hx) (mixedUp (ha j).1 hm)
  · exact Or.inr fun _ hx hm => h _ ((hb i).1 hx) (mixedUp (hb j).1 hm)

theorem lowMixed (h : b ∈ Y) (he : G.Adj a b) (hx : ε < 1)
    (hl : (degIn G a Y:ℝ) ≤ ε * sz Y) : Mixed G a Y := by
  refine ⟨?_,fun hn => hn b h he⟩
  intro hf
  have hh : trace G a Y = Y := Finset.filter_true_of_mem hf
  have hh' : (degIn G a Y:ℝ) = sz Y := by rw [degIn,hh];rfl
  linarith [mul_lt_mul_of_pos_right hx (Count.pos (show Y.Nonempty from ⟨b,h⟩))]

theorem forcedComplete (h : OneUniform G A B) (hij : i ≠ j)
    (hl : LowDegreePair G (A i) (A j) ε) (hx : ε < 1)
    (ha : ¬ Anticomplete G (A i) (A j)) (hb : ¬ Anticomplete G (B i) (B j)) :
    CompleteTo G (B i) (B j) := by
  unfold Anticomplete EmptyTo at ha hb
  push Not at ha hb
  obtain ⟨a,ha,b,hb',he⟩ := ha
  obtain ⟨u,hu,v,hv,hf⟩ := hb
  have hi := (h i j hij).resolve_left fun hh => hh _ ha (lowMixed hb' he hx (hl.1 a ha))
  have hj := (h j i hij.symm).resolve_left fun hh => hh _ hb' (lowMixed ha he.symm hx (hl.2 b hb'))
  have hv' : Full G v (B i) := Classical.byContradiction fun hn =>
    hj v hv ⟨hn,fun h => h u hu hf.symm⟩
  intro y hy
  exact Classical.byContradiction fun hn => hi _ hy ⟨hn,fun h => h v hv (hv' _ hy).symm⟩

theorem onlyOne (h : OneUniform G A B) (hij : i ≠ j)
    (hl : LowDegreePair G (A i) (A j) ε ∨ LowDegreePair G (B i) (B j) ε) (hx : ε < 1)
    (ha : CompleteTo G (A i) (A j) → ¬ Anticomplete G (B i) (B j) → False)
    (hb : CompleteTo G (B i) (B j) → ¬ Anticomplete G (A i) (A j) → False) :
    Anticomplete G (A i) (A j) ∨ Anticomplete G (B i) (B j) := by
  by_contra! hn
  rcases hl with hl|hl
  · exact hb (forcedComplete h hij hl hx hn.1 hn.2) hn.1
  · have hf : OneUniform G B A := fun u v hne => (h u v hne).symm
    exact ha (forcedComplete hf hij hl hx hn.2 hn.1) hn.2

end SixVertexEH.Dom
end
end

-- Source JExtract.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

/-- The two graphs of exceptional pairs have a large common stable set,
unless the clique argument already gives the first outcome. -/
theorem extract :
    ∃ m : ℕ, ∀ s : ℕ, m ≤ s → ∀ z : ℝ, 0 < z → z ≤ 1/(s:ℝ)^16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin s → Finset (Fin n)) (x ε : ℝ), Paired G A B x → OneUniform G A B →
    x ≤ 1/(s:ℝ)^4 → ε < 1 →
    (∀ i j, i ≠ j → LowDegreePair G (A i) (A j) ε ∨ LowDegreePair G (B i) (B j) ε) →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((s:ℝ)^(1/1000:ℝ)) (z^3/2) z) ∨
    ∃ S : Finset (Fin s), (s:ℝ)^(3/10:ℝ) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Anticomplete G (A i) (A j) ∨ Anticomplete G (B i) (B j) := by
  obtain ⟨m,hm⟩ := alternative
  refine ⟨max m (5^10),?_⟩
  intro s hs z hz hz' n G hg A B x ε h ho hx he hl
  have hs₁ : m ≤ s := le_trans (le_max_left _ _) hs
  have hs₂ : (5:ℝ)^10 ≤ s := by exact_mod_cast (le_trans (le_max_right _ _) hs)
  have hs₃ : 1 ≤ s := by
    have : (1:ℝ) ≤ s := le_trans (by norm_num) hs₂
    exact_mod_cast this
  obtain ⟨h₁,h₂,_,_⟩ := coverRates hs₂
  by_cases ha : ErrorSub G A ((s:ℝ)^(1/1000:ℝ)) (z^3/2) z
  · exact Or.inl ⟨_,Or.inl rfl,ha⟩
  by_cases hb : ErrorSub G B ((s:ℝ)^(1/1000:ℝ)) (z^3/2) z
  · exact Or.inl ⟨_,Or.inr rfl,hb⟩
  have hc : Fintype.card (Fin s × Fin s) * (1/(s:ℝ)^4) ≤ 1/2 := by simpa using h₂
  obtain ⟨a,ha',hA⟩ := reps hg h hx (by positivity) hc
  obtain ⟨b,hb',hB⟩ := reps hg (flip h) hx (by positivity) hc
  have hga := hm _ hs₁ _ hz hz' n G hg _ _ x h hx h₁ hb a ha'
  have hgb := hm _ hs₁ _ hz hz' n G hg _ _ x (flip h) hx h₁ ha b hb'
  obtain ⟨C,hw,hu⟩ := stableTwo _ _ hs₃ hga hgb
  refine Or.inr ⟨C,coverScale hs₂ hw,?_⟩
  intro i hi j hj hij
  exact onlyOne ho hij (hl _ _ hij) he
    (fun h' h'' => (hu _ hi _ hj).1 (hA _ _ hij h' h''))
    (fun h' h'' => (hu _ hi _ hj).2 (hB _ _ hij h' h''))

end SixVertexEH.Dom
end
end

-- Source JYield.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

def Outcome (G : SimpleGraph V) (A B : Fin t → Finset V) (l w z : ℝ) :=
  (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C l w z) ∨
    ∃ i, SparsePart Gᶜ (A i) w z ∨ SparsePart Gᶜ (B i) w z

theorem liftSparse (hs : X ⊆ Y) (hw : q*sz Y ≤ sz X)
    (h : SparsePart G X p ε) (hp : 0 ≤ p) (hl : w ≤ p*q) (he : ε ≤ z) :
    SparsePart G Y w z := by
  obtain ⟨T,ht,hh,hg⟩ := h
  refine ⟨T,ht.trans hs,?_,fun v hv => (hg v hv).trans (mul_le_mul_of_nonneg_right he (Count.nn _))⟩
  exact (mul_le_mul_of_nonneg_right hl (Count.nn Y)).trans
    ((mul_assoc p q _).le.trans ((mul_le_mul_of_nonneg_left hw hp).trans hh))

theorem weakenError {u : ℝ} (h : ErrorSub G A u p ε) (hl : l ≤ u) (hw : w ≤ p) (he : ε ≤ z) :
    ErrorSub G A l w z := by
  obtain ⟨n,hn,ι,X,hx,hs⟩ := h
  exact ⟨n,hl.trans hn,ι,X,fun i => ⟨(hx i).1,(hx i).2.1,
    (mul_le_mul_of_nonneg_right hw (Count.nn _)).trans (hx i).2.2⟩,
    fun _ _ hij => (hs hij).trans he⟩

theorem liftOutcome {C D : Fin s → Finset V} {ι : Fin s ↪ Fin t} {u : ℝ}
    (ha : Retained A ι C q) (hb : Retained B ι D q) (hp : 0 ≤ p)
    (hl : l ≤ u) (hw : w ≤ p*q) (h : Outcome G C D u p z) : Outcome G A B l w z := by
  rcases h with ⟨E,hE,he⟩|⟨i,hi⟩
  · rcases hE with rfl|rfl
    · exact Or.inl ⟨_,Or.inl rfl,liftError ha hl hw hp he⟩
    · exact Or.inl ⟨_,Or.inr rfl,liftError hb hl hw hp he⟩
  refine Or.inr ⟨ι i,?_⟩
  exact hi.imp (fun h => liftSparse (ha i).1 (ha i).2.2 h hp hw le_rfl)
    (fun h => liftSparse (hb i).1 (hb i).2.2 h hp hw le_rfl)

theorem restrictOutcome {ι : Fin s ↪ Fin t} {u : ℝ} (hl : l ≤ u)
    (h : Outcome G (A ∘ ι) (B ∘ ι) u w z) : Outcome G A B l w z := by
  have lift (X : Fin t → Finset V) (he : ErrorSub G (X ∘ ι) u w z) : ErrorSub G X l w z := by
    obtain ⟨k,hk,g,Y,hr,hp⟩ := he
    exact ⟨k,hl.trans hk,g.trans ι,Y,hr,hp⟩
  rcases h with ⟨C,hC,h⟩|⟨i,hi⟩
  · rcases hC with hC|hC
    · exact Or.inl ⟨A,Or.inl rfl,lift _ (hC ▸ h)⟩
    · exact Or.inl ⟨B,Or.inr rfl,lift _ (hC ▸ h)⟩
  exact Or.inr ⟨ι i,hi⟩

end SixVertexEH.Dom
end
end

-- Source JIndex.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem reverseAnti (h : Anticomplete G X Y) : Anticomplete G Y X :=
  fun y hy x hx he => h x hx y hy he.symm

theorem degZero (h : EmptyTo G a Y) : (degIn G a Y:ℝ) = 0 := by
  have ht : trace G a Y = ∅ := Finset.eq_empty_of_forall_notMem
    (fun y hy => h y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  simp [degIn,ht]

theorem antiLow (h : Anticomplete G X Y) (hp : 0 ≤ p) : LowDegreePair G X Y p := by
  constructor
  · intro a ha
    rw [degZero (h a ha)]
    exact mul_nonneg hp (Count.nn _)
  intro b hb
  rw [degZero (reverseAnti h b hb)]
  exact mul_nonneg hp (Count.nn _)

def antiGraph (G : SimpleGraph V) (A : Fin t → Finset V) : SimpleGraph (Fin t) where
  Adj i j := i ≠ j ∧ Anticomplete G (A i) (A j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,reverseAnti h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem stableOther [Fintype V] (hB : Blocks Finset.univ B 0)
    (hc : ∀ i j, i ≠ j → Anticomplete G (A i) (A j) ∨ Anticomplete G (B i) (B j))
    (hs : l ≤ ((antiGraph G A).indepNum:ℝ)) (hz : 0 < z) (hz' : z ≤ 1) :
    ErrorSub G B l (z^3/2) z := by
  obtain ⟨S,hS⟩ := (antiGraph G A).exists_isNIndepSet_indepNum
  rw [← hS.card_eq] at hs
  apply pureSample (C:=S) hB hz hz' hs
  intro i hi j hj hij
  exact Or.inr ((hc i j hij).resolve_left fun ha => hS.isIndepSet hi hj hij ⟨hij,ha⟩)

theorem restrictPaired [Fintype V] (h : Paired G A B x) (ι : Fin s ↪ Fin t) :
    Paired G (A ∘ ι) (B ∘ ι) x where
  first := ⟨fun _ => h.first.1 _,fun _ _ hn => h.first.2 (ι.injective.ne hn)⟩
  second := ⟨fun _ => h.second.1 _,fun _ _ hn => h.second.2 (ι.injective.ne hn)⟩
  cross_disjoint _ _ := h.cross_disjoint _ _
  diagonal _ := h.diagonal _
  off _ _ hn := h.off _ _ (ι.injective.ne hn)

end SixVertexEH.Dom
end
end

-- Source JClique.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem rootFor {a u : ℝ} {d : ℕ} (hd : 0 < d) (ha : 0 ≤ a) (ht : a^d ≤ u) :
    a ≤ u^(1/(d:ℝ)) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hh := Real.rpow_le_rpow (pow_nonneg ha _) ht (by positivity : 0 ≤ 1/(d:ℝ))
  rw [← Real.rpow_natCast_mul ha,mul_one_div_cancel hd'.ne',Real.rpow_one] at hh
  exact hh

/-- The clique in the first outcome of Lemma 12.8 need not meet the
larger clique threshold in Corollary 12.4. Use Lemma 12.2 directly. -/
theorem cliqueAgain :
    ∃ m : ℕ, ∀ r : ℕ, m ≤ r → ∀ z : ℝ, 0 < z → z ≤ 1/(r:ℝ)^16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin r → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1/(r:ℝ)^4 →
    ∀ (S : Finset (Fin r)) (f : Fin r → Fin n), ⌈(r:ℝ)^(3/1000:ℝ)⌉₊ ≤ S.card →
      (∀ i ∈ S, f i ∈ A i) → G.IsClique (f '' (S : Set (Fin r))) →
      ErrorSub G B ((r:ℝ)^(1/100000:ℝ)) (z^3/2) z := by
  obtain ⟨d,hd⟩ := lem_12_2
  refine ⟨max (5^10) (d^1000),?_⟩
  intro r hr z hz hz' n G hg A B x h hx S f hS hf hc
  have hr₁ : (5:ℝ)^10 ≤ r := by exact_mod_cast (le_trans (le_max_left _ _) hr)
  have hr₂ : (d:ℝ)^1000 ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
  have hr₃ : 1 ≤ (r:ℝ) := le_trans (by norm_num) hr₁
  have hu : (r:ℝ)^(1/1000:ℝ) ≤ sz S :=
    (Real.rpow_le_rpow_of_exponent_le hr₃ (by norm_num : (1/1000:ℝ) ≤ 3/1000)).trans
      (Nat.ceil_le.mp hS)
  have hd' : d ≤ S.card := by
    have hh : (d:ℝ) ≤ S.card := (rootFor (by decide) (Nat.cast_nonneg _) hr₂).trans
      (by norm_num;exact hu)
    exact_mod_cast hh
  have h₁ : 0 < sz S := lt_of_lt_of_le (by positivity) hu
  have h₂ : z ≤ 1 / (S.card:ℝ)^16 := hz'.trans (one_div_le_one_div_of_le (pow_pos h₁ _)
    (pow_le_pow_left₀ h₁.le (Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq
        (Fintype.card_fin _))) _))
  choose b hb using fun i => (h.first.1 i).2.1
  let e := fun i => if i ∈ S then f i else b i
  have he (i) : e i ∈ A i := by
    unfold e
    split
    next hi => exact hf _ hi
    exact hb _
  have hc' : G.IsClique (e '' (S : Set (Fin r))) := by
    rw [Set.image_congr (show Set.EqOn e f S from fun i hi => by
      change i ∈ S at hi
      simp [e,hi])]
    exact hc
  obtain ⟨Y,hy,hw,hy',hh⟩ := furnish h hx (by positivity) (by simpa using (coverRates hr₁).1) he
  obtain ⟨g,hg'⟩ := Band.indexSample (le_refl S.card)
  have hY : Blocks Finset.univ (fun i => Y (g i)) 0 :=
    ⟨fun i => hy'.1 _,fun _ _ hij => hy'.2 (g.injective.ne hij)⟩
  obtain ⟨ι,D,hr',hp⟩ := hd _ hd' z hz h₂ n G _ hY (noAcross hg hh S hc' g hg')
  have hs := Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 1/100)
  rw [← Real.rpow_mul (by positivity),show (1/1000:ℝ)*(1/100) = 1/100000 by norm_num] at hs
  exact halfError (ι:=ι.trans g) (C:=D) hz hy hw (hs.trans (Nat.le_ceil _)) hr' hp

end SixVertexEH.Dom
end
end

-- Source JAccurate.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem narrowed (hz : 0 < z) (hz' : z ≤ 1/2) :
    z^305/2 ≤ z^3/2 ∧ z^305/2 ≤ z^201*(1/2) ∧ z^310 ≤ z^305/2*(1/2) ∧
    z^310 ≤ z^6 ∧ z^70 ≤ z ∧ z^180 ≤ z := by
  have hu : z ≤ 1 := by linarith
  refine ⟨div_le_div_of_nonneg_right (pow_le_pow_of_le_one hz.le hu (by decide)) (by norm_num),
    ?_,?_,pow_le_pow_of_le_one hz.le hu (by decide),pow_le_of_le_one hz.le hu (by decide),
    pow_le_of_le_one hz.le hu (by decide)⟩
  · linarith [pow_le_pow_of_le_one hz.le hu (by decide : 201 ≤ 305)]
  have h : z^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hz.le hz' _
  linarith only [pow_le_pow_of_le_one hz.le hu (by decide : 307 ≤ 310),
    mul_le_mul_of_nonneg_left h (show 0 ≤ z^305 by positivity)]

theorem preparedSide {D : Fin t → Finset V} (hz : 0 < z) (hz' : z ≤ 1/2)
    (hd : ∀ i, D i ⊆ A i) (hw : ∀ i, sz (A i)/2 ≤ sz (D i))
    (ha : ErrorSub G D l (z^305) (z^180)) : ErrorSub G A l (z^305/2) z := by
  have hs := (narrowed hz hz').2.2.2.2.2
  have hn : ∀ i, z^305/2 * sz (A i) ≤ z^305 * sz (D i) := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (hw i) (show 0 ≤ z^305 by positivity)]
  obtain ⟨k,hk,g,Y,hY,he⟩ := ha
  exact ⟨k,hk,g,Y,fun i => ⟨(hY i).1.trans (hd _),(hY i).2.1,
    (hn (g i)).trans (hY i).2.2⟩,fun _ _ hij => (he hij).trans hs⟩

end SixVertexEH.Dom
end
end

-- Source JFinish.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem antiFinish :
    ∃ m : ℕ, ∀ r : ℕ, m ≤ r → ∀ z : ℝ, 0 < z → z ≤ 1/(r:ℝ)^16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin r → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1/(r:ℝ)^4 →
    (∀ i j, i ≠ j → Anticomplete G (A i) (A j) ∨ Anticomplete G (B i) (B j)) →
    Outcome G A B ((r:ℝ)^(1/100000:ℝ)) (z^305/2) z := by
  obtain ⟨m,hm⟩ := cliqueAgain
  obtain ⟨d,hd⟩ := lem_12_8
  refine ⟨max (5^10) (max m d),?_⟩
  intro r hr z hz hz' n G hg A B x h hx hc
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  obtain ⟨hrm,hrd⟩ := max_le_iff.mp hr₂
  have ht : (5:ℝ)^10 ≤ r := by exact_mod_cast hr₁
  have ht' : 2 ≤ (r:ℝ) := le_trans (by norm_num) ht
  have hr' : 1 ≤ (r:ℝ) := by linarith
  have hu : z ≤ 1/(r:ℝ) := hz'.trans
    (one_div_le_one_div_of_le (by linarith) (le_self_pow₀ hr' (by decide)))
  have hv := hu.trans (one_div_le_one_div_of_le (by norm_num) ht')
  obtain ⟨hw,hs,_,_,he,_⟩ := narrowed hz hv
  let H := antiGraph G A
  by_cases hα : (H.indepNum:ℝ) < (r:ℝ)^(1/10000:ℝ)
  · choose b hb using fun i => (h.second.1 i).2.1
    obtain ⟨D,hD,hW,hb',hh⟩ := furnish (flip h) hx (by positivity)
      (by simpa using (coverRates ht).1) hb
    have hlow (i j) (hij : H.Adj i j) : LowDegreePair G (D i) (D j) (z^2000) :=
      antiLow (fun _ hi _ hj => hij.2 _ (hD i hi) _ (hD j hj)) (by positivity)
    rcases hd _ hrd _ hz hu n G hg D b hb' hh H hα hlow with
        ⟨S,f,hS,hf,hcl⟩|⟨i,hi⟩|hu'
    · have hc' := hm _ hrm _ hz hz' n G hg A B x h hx S f hS
        (fun j hj => hD j (hf _ hj)) hcl
      exact Or.inl ⟨B,Or.inr rfl,weakenError hc' le_rfl hw le_rfl⟩
    · exact Or.inr ⟨i,Or.inl (liftSparse (hD i) (by linarith [hW i] : 1/2*sz (A i) ≤ sz (D i))
        hi (by positivity) hs he)⟩
    · exact Or.inl ⟨A,Or.inl rfl,preparedSide hz hv hD hW hu'⟩
  have hsize : (r:ℝ)^(1/100000:ℝ) ≤ (H.indepNum:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hr'
      (by norm_num : (1/100000:ℝ) ≤ 1/10000)).trans (le_of_not_gt hα)
  have hu' := stableOther h.second hc hsize hz (by linarith)
  exact Or.inl ⟨B,Or.inr rfl,weakenError hu' le_rfl hw le_rfl⟩

end SixVertexEH.Dom
end
end

-- Source JMiddle.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem middle :
    ∃ m : ℕ, ∀ s : ℕ, m ≤ s → ∀ z : ℝ, 0 < z → z ≤ 1/(s:ℝ)^16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin s → Finset (Fin n)) (x ε : ℝ), Paired G A B x → OneUniform G A B →
    x ≤ 1/(s:ℝ)^4 → ε < 1 →
    (∀ i j, i ≠ j → LowDegreePair G (A i) (A j) ε ∨ LowDegreePair G (B i) (B j) ε) →
    Outcome G A B ((s:ℝ)^(1/1000000:ℝ)) (z^305/2) z := by
  obtain ⟨m,hm⟩ := extract
  obtain ⟨d,hd⟩ := antiFinish
  refine ⟨max 2 (max m (d^10)),?_⟩
  intro s hs z hz hz' n G hg A B x ε h ho hx he hl
  obtain ⟨hs₀,hs'⟩ := max_le_iff.mp hs
  obtain ⟨hsm,hsd⟩ := max_le_iff.mp hs'
  have h₂ : 2 ≤ (s:ℝ) := by exact_mod_cast hs₀
  have h₁ : 1 ≤ (s:ℝ) := by linarith
  have hv : z ≤ 1/2 := hz'.trans (one_div_le_one_div_of_le (by norm_num)
    (h₂.trans (le_self_pow₀ h₁ (by decide))))
  rcases hm _ hsm z hz hz' n G hg A B x ε h ho hx he hl with ⟨C,hC,hc⟩|⟨S,hS,hc⟩
  · exact Or.inl ⟨C,hC,weakenError hc (Real.rpow_le_rpow_of_exponent_le h₁
      (by norm_num)) (narrowed hz hv).1 le_rfl⟩
  have hw : (s:ℝ)^(1/10:ℝ) ≤ sz S := (Real.rpow_le_rpow_of_exponent_le h₁
    (by norm_num : (1/10:ℝ) ≤ 3/10)).trans hS
  have h₀ : 0 < sz S := lt_of_lt_of_le (by positivity) hw
  have hd' : d ≤ S.card := by
    have ht : (d:ℝ)^10 ≤ s := by exact_mod_cast hsd
    have : (d:ℝ) ≤ S.card := (bigRoot (Nat.cast_nonneg d) ht).trans hw
    exact_mod_cast this
  have power (u : ℕ) : 1/(s:ℝ)^u ≤ 1/(S.card:ℝ)^u :=
    one_div_le_one_div_of_le (pow_pos h₀ _) (pow_le_pow_left₀ h₀.le
      (Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _))) _)
  obtain ⟨g,hg'⟩ := Band.indexSample (le_refl S.card)
  have hu := hd _ hd' z hz (hz'.trans (power _)) n G hg _ _ x (restrictPaired h g)
    (hx.trans (power _)) (fun i j hij => hc _ (hg' i) _ (hg' j) (g.injective.ne hij))
  have hr := Real.rpow_le_rpow (by positivity) hw (by norm_num : (0:ℝ) ≤ 1/100000)
  rw [← Real.rpow_mul (by positivity),show (1/10:ℝ)*(1/100000) = 1/1000000 by norm_num] at hr
  exact restrictOutcome hr hu

end SixVertexEH.Dom
end
end
