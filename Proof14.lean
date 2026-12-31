import Proof13

-- Source DLow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I]

/-- In the absence of a dense good center, bound the total edge weight.
Integrate the two cases for each center instead of naming the exceptional set. -/
theorem edgeBound (hg : ¬F.Transversal G) (hc : ¬F.Joined G k q)
    (hq : 0 ≤ q) (ht : Fintype.card I*q ≤ (k:ℝ))
    (hs : 0 ≤ s) (hp : 0 < p)
    (hn : ∀ z ∈ F.pool, s ≤ F.degree G z → p < F.bad G z) :
    ∑ z ∈ F.pool, F.wt z * F.degree G z ≤
      Fintype.card I*s + ((Fintype.card I:ℝ)/p)*(2*k*(Fintype.card I:ℝ)^2) := by
  let t : ℝ := Fintype.card I
  have ht' : 0 ≤ t := Nat.cast_nonneg _
  have row (z) (hz : z ∈ F.pool) :
      F.wt z * F.degree G z ≤ F.wt z*s + (t/p)*(F.wt z*F.bad G z) := by
    have hh : F.degree G z ≤ s + t/p*F.bad G z := by
      rcases le_total (F.degree G z) s with hd|hd
      · exact hd.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (F.badNN _ _)))
      have h₁ : F.degree G z ≤ t := (F.mono (F.nsub G z)).trans_eq F.size
      have h₂ := mul_le_mul_of_nonneg_left (hn z hz hd).le (show 0 ≤ t/p by positivity)
      rw [div_mul_cancel₀ _ hp.ne'] at h₂
      linarith
    exact (mul_le_mul_of_nonneg_left hh (F.pos z).le).trans_eq (by ring)
  refine (Finset.sum_le_sum row).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    show ∑ x ∈ F.pool, F.wt x = Fintype.card I from F.size]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (F.tripleCount hg hc hq ht) (by positivity))

theorem discard (hp : 0 < p) (h : ∑ z ∈ F.pool, F.wt z * F.degree G z ≤ m*p) :
    ∃ R ⊆ F.pool, Fintype.card I - m ≤ F.mass R ∧ ∀ z ∈ R, F.degree G z ≤ p := by
  let D := F.pool.filter fun z => p < F.degree G z
  have hd : D ⊆ F.pool := Finset.filter_subset ..
  have he : F.mass D * p ≤ m*p := by
    rw [mass,Finset.sum_mul]
    refine le_trans (b:=∑ z ∈ D, F.wt z * F.degree G z)
      (Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left
        (Finset.mem_filter.mp hz).2.le (F.pos z).le)) ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hd
      (fun z _ _ => mul_nonneg (F.pos z).le (F.nn _))).trans h
  refine ⟨F.pool \ D,Finset.sdiff_subset,?_,?_⟩
  · rw [F.diff hd,F.size]
    exact sub_le_sub_left (le_of_mul_le_mul_right he hp) _
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
  exact le_of_not_gt fun hh => hn (Finset.mem_filter.mpr ⟨hz,hh⟩)

end SixVertexEH.Dom.Band
end
end

-- Source DPressure.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

/-- Split an ordered sum by the blocks of both endpoints. -/
theorem gatherPair [Fintype I] (w : V → V → ℝ) (hx : X ⊆ F.pool) :
    Average.total w X = ∑ i, ∑ j, ∑ u ∈ F.block i ∩ X, ∑ v ∈ F.block j ∩ X, w u v := by
  unfold Average.total
  rw [F.gather _ hx]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => F.gather _ hx)

def pressure (G : SimpleGraph V) (X : Finset V) (i j : I) :=
  ∑ u ∈ F.block i ∩ X, ∑ v ∈ F.block j ∩ X, F.pair G u v

theorem pdiag (G : SimpleGraph V) (X : Finset V) (i : I) : F.pressure G X i i = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  simp [pair,F.own _ _ (Finset.mem_inter.mp hu).1,F.own _ _ (Finset.mem_inter.mp hv).1]

theorem pnn (G : SimpleGraph V) (X : Finset V) (i j : I) : 0 ≤ F.pressure G X i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => F.pairNN _ _ _

theorem pvalue (G : SimpleGraph V) (X : Finset V) (hij : i ≠ j) :
    F.pressure G X i j = (cross Gᶜ (F.block i ∩ X) (F.block j ∩ X):ℝ) /
      (sz (F.block i)*sz (F.block j)) := by
  have he (x) (hx : x ∈ F.block i ∩ X) (y) (hy : y ∈ F.block j ∩ X) :
      F.pair G x y = (if Gᶜ.Adj x y then (1:ℝ) else 0) /
        (sz (F.block i)*sz (F.block j)) := by
    have hx' := (Finset.mem_inter.mp hx).1
    have hy' := (Finset.mem_inter.mp hy).1
    have hn : x ≠ y := fun h => Finset.disjoint_left.mp (F.disjoint hij) hx' (h.symm ▸ hy')
    by_cases he : G.Adj x y <;> simp [pair,wt,F.own _ _ hx',F.own _ _ hy',hij,compl_adj,hn,he,mul_comm]
  rw [cross,Finset.card_filter,Finset.sum_product,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [he _ hx _ hy,div_eq_mul_inv]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem densityCost (hi : δ ≤ F.mass (F.block i ∩ X)) (hj : δ ≤ F.mass (F.block j ∩ X))
    (hδ : 0 < δ) (hp : 0 ≤ p) (hij : i ≠ j) (hh : F.pressure G X i j ≤ p*δ^2) :
    density Gᶜ (F.block i ∩ X) (F.block j ∩ X) ≤ p := by
  have ha := Count.pos (F.ne i)
  have hb := Count.pos (F.ne j)
  have hi' := (F.relative (i:=i) Finset.inter_subset_left).mp hi
  have hj' := (F.relative (i:=j) Finset.inter_subset_left).mp hj
  have hu := mul_le_mul hi' hj' (by positivity) ((mul_pos hδ ha).le.trans hi')
  rw [F.pvalue G X hij,div_le_iff₀ (by positivity)] at hh
  rw [density,div_le_iff₀ (lt_of_lt_of_le (by positivity) hu)]
  exact hh.trans ((show p*δ^2*(sz (F.block i)*sz (F.block j)) =
    p*(δ*sz (F.block i)*(δ*sz (F.block j))) by ring).le.trans
    (mul_le_mul_of_nonneg_left hu hp))

end SixVertexEH.Dom.Band
end
end

-- Source DSample.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {r a : ℝ}

theorem fullCost (G : SimpleGraph V) (S : Finset I) (hx : X ⊆ F.pool) :
    Average.total (F.pressure G X) S ≤ Average.total (F.pair G) X := by
  rw [F.gatherPair _ hx]
  exact le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => F.pnn G X i j))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun i _ _ => Finset.sum_nonneg fun j _ => F.pnn G X i j)

theorem sample (hk : 1 ≤ k) (hd : 0 < δ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hm : (2:ℝ)*k ≤ m) (hlarge : m + Fintype.card I * δ ≤ F.degree G z)
    (hsmall : F.bad G z ≤ a * m^2) (hc : a * (2*(k:ℝ))^2 ≤ r * δ^2) :
    ∃ S : Finset I, S.card = 2*k ∧
      (∀ i ∈ S, δ ≤ F.mass (F.block i ∩ F.N G z)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        density Gᶜ (F.block i ∩ F.N G z) (F.block j ∩ F.N G z) ≤ r := by
  let H := F.heavy (F.N G z) δ
  have hh : m ≤ sz H := le_of_add_le_add_right
    (hlarge.trans (F.heavyEstimate (F.nsub G z) hd.le))
  have hl : 2*k ≤ H.card := by
    have := hm.trans hh
    unfold sz at this
    exact_mod_cast this
  have ht : Average.total (F.pressure G (F.N G z)) H ≤ a * sz H^2 :=
    (F.fullCost G H (F.nsub G z)).trans (hsmall.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans (by positivity) hm) hh 2) ha))
  obtain ⟨S,hs,he,ht⟩ := Average.trimPairs (F.pdiag G (F.N G z)) ha ht (by omega) hl
  have h (i) (hi : i ∈ S) := F.memHeavy.mp (hs hi)
  refine ⟨S,he,h,fun i hi j hj hij => F.densityCost (h _ hi) (h _ hj) hd hr hij ?_⟩
  have hu : F.pressure G (F.N G z) i j ≤ Average.total (F.pressure G (F.N G z)) S :=
    le_trans (Finset.single_le_sum (fun l _ => F.pnn G _ i l) hj)
      (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun l _ => F.pnn G _ u l) hi)
  exact hu.trans (ht.trans (by simpa [sz,he] using hc))

end SixVertexEH.Dom.Band
end
end

-- Source DTrim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable {B : I → Finset V} {r a : ℝ}

theorem trimRow (hr : 0 < r) (ha : 0 < a) (hl : (S.card:ℝ)*r^2 ≤ 1/2)
    (hb : ∀ j ∈ S, 0 < sz (B j)) (hi : i ∈ S)
    (h : ∀ j ∈ S, i ≠ j → density Gᶜ (B i) (B j) ≤ r^2 * a) :
    ∃ Y ⊆ B i, sz (B i) / 2 ≤ sz Y ∧
      ∀ j ∈ S, i ≠ j → ∀ v ∈ Y, (degIn Gᶜ v (B j):ℝ) ≤ a * sz (B j) := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  obtain ⟨Y,hy,hw,hu⟩ := Transfer.oneRow (J:=Gᶜ) (B:=fun j => B (e j).val)
    hr hl (hb i hi) (fun j => hb _ (e j).property) (fun j => i ≠ (e j).val)
    (fun _ => a) (fun _ => ha) (fun j => h _ (e j).property)
  refine ⟨Y,hy,hw,fun j hj => ?_⟩
  simpa only [Equiv.apply_symm_apply] using hu (e.symm ⟨j,hj⟩)

private theorem inTrace (hx : y ∈ X) (he : J.Adj x y) : y ∈ trace J x X :=
  Finset.mem_filter.mpr ⟨hx,he⟩

private theorem traceIn (J : SimpleGraph V) (x : V) (X : Finset V) : trace J x X ⊆ X :=
  Finset.filter_subset ..

theorem commonLarge [Fintype I] {u : I} (hx : x ∈ F.block i) (hy : y ∈ F.block j)
    (hi : i ≠ u) (hj : j ≠ u) (hb : X ⊆ F.block u) (hd : δ ≤ F.mass X)
    (ha : a ≤ 1/4) (hδ : q ≤ δ/2)
    (hu : (degIn Gᶜ x X:ℝ) ≤ a * sz X) (hv : (degIn Gᶜ y X:ℝ) ≤ a * sz X) :
    u ∈ F.heavy (F.N G x ∩ F.N G y) q := by
  let T := trace Gᶜ x X ∪ trace Gᶜ y X
  have ht : T ⊆ X := Finset.union_subset (traceIn ..) (traceIn ..)
  have hs : X \ T ⊆ F.block u ∩ (F.N G x ∩ F.N G y) := by
    intro v hv
    obtain ⟨hv,he⟩ := Finset.mem_sdiff.mp hv
    have hi' : F.tag x ≠ F.tag v := by rw [F.own _ _ hx,F.own _ _ (hb hv)];exact hi
    have hj' : F.tag y ≠ F.tag v := by rw [F.own _ _ hy,F.own _ _ (hb hv)];exact hj
    have hx' : G.Adj x v := by
      by_contra hn
      exact he (Finset.mem_union_left _ (inTrace hv (by rw [compl_adj]; exact ⟨fun e => hi' (congrArg F.tag e),hn⟩)))
    have hy' : G.Adj y v := by
      by_contra hn
      exact he (Finset.mem_union_right _ (inTrace hv (by rw [compl_adj]; exact ⟨fun e => hj' (congrArg F.tag e),hn⟩)))
    simp only [Finset.mem_inter,memN]
    exact ⟨hb hv,⟨F.sub u (hb hv),hi',hx'⟩,F.sub u (hb hv),hj',hy'⟩
  have hn : 0 ≤ sz X := by unfold sz; positivity
  have hc : sz T ≤ sz X / 2 := by
    apply (Count.unionBound _ _).trans
    change (degIn Gᶜ x X:ℝ) + (degIn Gᶜ y X:ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right ha hn]
  apply F.memHeavy.mpr
  refine le_trans ?_ (F.mono hs)
  rw [F.relative (Finset.sdiff_subset.trans hb),Count.sub ht]
  linarith [(F.relative hb).mp hd,mul_le_mul_of_nonneg_right hδ (Count.pos (F.ne u)).le]

end SixVertexEH.Dom.Band
end
end

-- Source DDense.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {r a : ℝ} {B : I → Finset V}

theorem completeSample (hg : ¬ F.Transversal G) (hk : 2 ≤ k)
    (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1/4) (hl : (2:ℝ)*k*r^2 ≤ 1/2)
    (hd : 0 < δ) (hq : q ≤ δ/2) (he : S.card = 2*k)
    (hb : ∀ i ∈ S, B i ⊆ F.block i ∧ δ ≤ F.mass (B i))
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → density Gᶜ (B i) (B j) ≤ r^2 * a) :
    F.Joined G k q := by
  by_contra hc
  have hl' : (S.card:ℝ)*r^2 ≤ 1/2 := by simpa [he] using hl
  have hw (i) (hi : i ∈ S) := Count.pos (F.nonempty (hd.trans_le (hb i hi).2))
  choose! Y hy hsz hu using fun i (hi : i ∈ S) => trimRow hr ha hl' hw hi (hp i hi)
  have sub (i) (hi : i ∈ S) := (hy i hi).trans (hb i hi).1
  apply hc
  refine ⟨S,by omega,Y,fun i hi => ⟨sub _ hi,?_⟩,?_⟩
  · rw [F.relative (sub i hi)]
    linarith [(F.relative (hb i hi).1).mp (hb i hi).2,hsz i hi,
      mul_le_mul_of_nonneg_right hq (Count.pos (F.ne i)).le]
  intro i hi j hj hij x hx y hy
  have hx' := sub i hi hx
  have hy' := sub j hj hy
  by_contra hn
  have hxy : F.tag x ≠ F.tag y := by rw [F.own _ _ hx',F.own _ _ hy'];exact hij
  have hf := F.fewShared hg hc (F.sub _ hx') (F.sub _ hy') hxy hn
  have hsub : (S.erase i).erase j ⊆ F.heavy (F.N G x ∩ F.N G y) q := by
    intro u h
    obtain ⟨huj,h⟩ := Finset.mem_erase.mp h
    obtain ⟨hui,hs⟩ := Finset.mem_erase.mp h
    exact F.commonLarge hx' hy' hui.symm huj.symm (hb u hs).1 (hb u hs).2 ha' hq
      (hu i hi u hs hui.symm x hx) (hu j hj u hs huj.symm y hy)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),
    Finset.card_erase_of_mem hi] at hh
  omega

theorem noCenter (hg : ¬ F.Transversal G) (hc : ¬ F.Joined G k q) (hk : 2 ≤ k)
    {b : ℝ} (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1/4) (hl : (2:ℝ)*k*r^2 ≤ 1/2)
    (hd : 0 < δ) (hq : q ≤ δ/2) (h₀ : 0 ≤ b) (hm : (2:ℝ)*k ≤ m)
    (h₁ : m + Fintype.card I * δ ≤ s) (h₂ : p ≤ b * m^2)
    (h₃ : b * (2*(k:ℝ))^2 ≤ r^2 * a * δ^2) :
    ∀ z ∈ F.pool, s ≤ F.degree G z → p < F.bad G z := by
  intro z _ hz
  by_contra! hn
  obtain ⟨S,he,hb,hu⟩ := F.sample (by omega : 1 ≤ k) hd (by positivity : 0 ≤ r^2 * a)
    h₀ hm (h₁.trans hz) (hn.trans h₂) h₃
  exact hc (F.completeSample (B:=fun i => F.block i ∩ F.N G z) hg hk hr ha ha' hl hd hq he
    (fun i hi => ⟨Finset.inter_subset_left,hb i hi⟩) hu)

end SixVertexEH.Dom.Band
end
end

-- Source DTax.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)


/-- Total weight of vertices reporting a given exceptional index. -/
def tax (X : Finset V) (P : V → Finset I) (j : I) :=
  F.mass (X.filter fun x => j ∈ P x)

theorem taxSum (X : Finset V) (P : V → Finset I) (S : Finset I)
    (h : ∀ x ∈ X, sz (P x) ≤ m) :
    ∑ j ∈ S, F.tax X P j ≤ m * F.mass X := by
  unfold tax mass
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (F.pos _).le
  exact (Count.mono (show S.filter (fun j => j ∈ P x) ⊆ P x from
    fun _ hj => (Finset.mem_filter.mp hj).2)).trans (h _ hx)

theorem avoidTax [Fintype I] (X : Finset V) (P : V → Finset I) (S : Finset I) :
    F.mass X - ∑ j ∈ S, F.tax X P j ≤
      F.mass (X.filter (fun x => ∀ j ∈ S, j ∉ P x)) := by
  rw [sub_le_iff_le_add]
  unfold tax mass
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s:=S),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hn (j : I) (_ : j ∈ S) : 0 ≤ if j ∈ P x then F.wt x else 0 := by
    split
    · exact (F.pos _).le
    · exact le_rfl
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  next hh =>
    push Not at hh
    obtain ⟨j,hj,hp⟩ := hh
    simpa [hp] using Finset.single_le_sum hn hj

theorem byMass [Fintype I] (hx : X ⊆ F.block i) (hy : Y ⊆ F.block j)
    (hx' : 0 < F.mass X) (hy' : 0 < F.mass Y) (hij : i ≠ j)
    (h : ∀ x ∈ X, F.mass (Y ∩ F.N G x) ≤ ε * F.mass Y) :
    density G X Y ≤ ε := by
  rw [Count.densityIff (Count.pos (F.nonempty hx')) (Count.pos (F.nonempty hy'))]
  refine (Count.upper (d:=ε * sz Y) ?_).trans_eq (by ring)
  intro x hh
  have hh' := h x hh
  rw [F.part (Finset.inter_subset_left.trans hy),F.part hy,← mul_div_assoc,
    F.subN (hx hh) hy hij] at hh'
  exact (div_le_div_iff_of_pos_right (Count.pos (F.ne j))).mp hh'

def Thin (G : SimpleGraph V) (R : Finset V) (k : ℕ) (q ε : ℝ) :=
  ∃ S : Finset I, S.card = k ∧ ∃ U : I → Finset V,
    (∀ i ∈ S, U i ⊆ F.block i ∩ R ∧ q ≤ F.mass (U i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → density G (U i) (U j) ≤ ε

end SixVertexEH.Dom.Band
end
end

-- Source DQuiet.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I]

def reports (G : SimpleGraph V) (R : Finset V) (s : ℝ) (x : V) :=
  F.heavy (R ∩ F.N G x) s

def loss (G : SimpleGraph V) (R : Finset V) (s : ℝ) (i j : I) :=
  F.tax (F.block i ∩ R) (F.reports G R s) j

theorem diagLoss (G : SimpleGraph V) (R : Finset V) (hs : 0 < s) (i : I) :
    F.loss G R s i i = 0 := by
  have he : ((F.block i ∩ R).filter fun x => i ∈ F.reports G R s x) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    have hi := (Finset.mem_inter.mp hx).1
    obtain ⟨y,hy⟩ := F.nonempty (hs.trans_le (F.memHeavy.mp h))
    simp only [Finset.mem_inter,memN] at hy
    exact hy.2.2.2.1 ((F.own _ _ hi).trans (F.own _ _ hy.1).symm)
  rw [loss,tax,he,F.empty]

theorem lowLoss (hR : R ⊆ F.pool) (S : Finset I)
    (h : ∀ x ∈ R, sz (F.reports G R s x) ≤ m) (hm : 0 ≤ m) :
    Average.total (F.loss G R s) S ≤ m * Fintype.card I := by
  have ht := F.mono hR
  rw [F.size] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hm)
  rw [F.partition hR,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (s:=S) fun i _ =>
    F.taxSum (F.block i ∩ R) (F.reports G R s) S (fun x hx =>
      h x (Finset.mem_inter.mp hx).2)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => mul_nonneg hm (F.nn _))

theorem saveQuiet (he : S.card = k) (hq : q ≤ 1/4) (hε : 0 ≤ ε) (hs : s ≤ ε/4)
    (hh : ∀ i ∈ S, 1/2 ≤ F.mass (F.block i ∩ R))
    (ht : Average.total (F.loss G R s) S ≤ 1/4) : F.Thin G R k q ε := by
  let P := F.reports G R s
  let Y := fun i => (F.block i ∩ R).filter fun x => ∀ j ∈ S, j ∉ P x
  have hsub (i : I) : Y i ⊆ F.block i ∩ R := Finset.filter_subset ..
  have hw (i) (hi : i ∈ S) : 1/4 ≤ F.mass (Y i) := by
    have nn (u j) : 0 ≤ F.loss G R s u j :=
      F.nn ((F.block u ∩ R).filter fun x => j ∈ F.reports G R s x)
    have h : ∑ j ∈ S, F.loss G R s i j ≤ 1/4 :=
      (Finset.single_le_sum (f:=fun u => ∑ j ∈ S, F.loss G R s u j)
        (fun u _ => Finset.sum_nonneg fun j _ => nn u j) hi).trans ht
    refine le_trans ?_ (F.avoidTax (F.block i ∩ R) P S)
    change 1/4 ≤ F.mass (F.block i ∩ R) - ∑ j ∈ S, F.loss G R s i j
    linarith [hh i hi]
  have pos (i) (hi : i ∈ S) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (hw i hi)
  refine ⟨S,he,Y,fun i hi => ⟨hsub i,hq.trans (hw i hi)⟩,?_⟩
  intro i hi j hj hij
  apply F.byMass ((hsub i).trans Finset.inter_subset_left) ((hsub j).trans Finset.inter_subset_left)
    (pos i hi) (pos j hj) hij
  intro x hx
  have hn : j ∉ F.heavy (R ∩ F.N G x) s := (Finset.mem_filter.mp hx).2 j hj
  have ht := le_of_not_ge (mt F.memHeavy.mpr hn)
  have hu : Y j ∩ F.N G x ⊆ F.block j ∩ (R ∩ F.N G x) := by
    rw [← Finset.inter_assoc]
    exact Finset.inter_subset_inter (hsub j) (Finset.Subset.refl _)
  refine ((F.mono hu).trans ht).trans (hs.trans ?_)
  linarith [mul_le_mul_of_nonneg_left (hw j hj) hε]

end SixVertexEH.Dom.Band
end
end

-- Source DResidual.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {l : ℕ} {a : ℝ}

/-- If no vertex sees large pieces of many blocks, use only the large
residual blocks and remove all reported vertices from the sample. -/
theorem quiet (hR : R ⊆ F.pool) (hw : 3*(Fintype.card I:ℝ)/4 ≤ F.mass R)
    (h : ∀ x ∈ R, sz (F.reports G R s x) ≤ m)
    (hq : q ≤ 1/4) (hε : 0 ≤ ε) (hs : s ≤ ε/4) (hs' : 0 < s)
    (hm : 0 ≤ m) (ha : 0 ≤ a)
    (ha' : m * Fintype.card I ≤ a*((Fintype.card I:ℝ)/2)^2)
    (hk : (k:ℝ) ≤ (Fintype.card I:ℝ)/2) (hk' : a*(k:ℝ)^2 ≤ 1/4)
    (hl : 1 ≤ l) (hl' : l ≤ k) : F.Thin G R l q ε := by
  let H := F.heavy R (1/2)
  have hH : (Fintype.card I:ℝ)/2 ≤ sz H := by
    unfold H
    linarith [F.heavyHalf hR]
  have h₁ : l ≤ H.card := by
    have : (k:ℝ) ≤ H.card := hk.trans hH
    exact hl'.trans (by exact_mod_cast this)
  have ht := (F.lowLoss hR H h hm).trans (ha'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH 2) ha))
  obtain ⟨S,hsub,he,hu⟩ := Average.trimPairs (F.diagLoss G R hs') ha ht hl h₁
  refine F.saveQuiet he hq hε hs (fun i hi => F.memHeavy.mp (hsub hi)) (hu.trans ?_)
  have hsz : sz S ≤ k := by unfold sz; rw [he]; exact_mod_cast hl'
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsz 2) ha).trans hk'

end SixVertexEH.Dom.Band
end
end

-- Source DSelect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable {a : ℝ}

theorem deleteCost (R X : Finset V) : F.mass R ≤ F.mass (R \ X) + F.mass X := by
  refine le_trans (F.mono ?_) (F.unionLe _ _)
  intro x hx
  by_cases hy : x ∈ X
  · exact Finset.mem_union_right _ hy
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hy⟩)

/-- Choose a large neighborhood slice with few exceptions and pay for
deleting the two used blocks, the neighborhood and these exceptions. -/
theorem select [Fintype I] (hg : ¬F.Transversal G) (hc : ¬F.Joined G k q)
    (hR : R ⊆ F.pool) (hx : x ∈ R) (hd : F.degree G x ≤ p)
    (hm : 0 < m) (h : m ≤ sz (F.reports G R s x))
    (ha : (k:ℝ) * Fintype.card I ≤ m * a) :
    ∃ (j : I) (Y Z : Finset V), Y ⊆ F.block j ∩ R ∧ s ≤ F.mass Y ∧ Z ⊆ R ∧
      Disjoint Z (F.block j) ∧ F.mass R ≤ F.mass Z + (2+p+a) ∧
      ∀ y ∈ Z, F.mass (Y ∩ F.N G y) ≤ q := by
  let D := R \ (F.block (F.tag x) ∪ F.N G x)
  let P := fun y => F.heavy (F.N G x ∩ F.N G y) q
  let H := F.reports G R s x
  have hD : D ⊆ R := Finset.sdiff_subset
  have hf (y) (hy : y ∈ D) : sz (P y) ≤ k := by
    have hp := hR (hD hy)
    have hn := (Finset.mem_sdiff.mp hy).2
    have hi : F.tag x ≠ F.tag y := by
      intro he
      apply hn
      exact Finset.mem_union_left _ (he.symm ▸ F.home hp)
    have hxy : ¬ G.Adj x y := fun hu => hn (Finset.mem_union_right _
      (F.memN.mpr ⟨hp,hi,hu⟩))
    exact Nat.cast_le.mpr (F.fewShared hg hc (hR hx) hp hi hxy).le
  have hb : ∑ j ∈ H, F.tax D P j ≤ m*a :=
    (F.taxSum D P H hf).trans ((mul_le_mul_of_nonneg_left
      ((F.mono (hD.trans hR)).trans_eq F.size) (Nat.cast_nonneg _)).trans ha)
  have hH : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le h))
  obtain ⟨j,hj,hu⟩ := Average.atMost (F.tax D P) hH
  let E := D.filter fun y => j ∈ P y
  have he : F.mass E ≤ a := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right h (F.nn E)).trans (hu.trans hb)) hm
  let Z := D \ (F.block j ∪ E)
  have hz : Z ⊆ D := Finset.sdiff_subset
  refine ⟨j,F.block j ∩ (R ∩ F.N G x),Z,?_,F.memHeavy.mp hj,hz.trans hD,?_,?_,?_⟩
  · exact Finset.inter_subset_inter (Finset.Subset.refl _) Finset.inter_subset_left
  · exact Finset.disjoint_left.mpr fun _ hy hy' =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hy')
  · have h₁ : F.mass R ≤ F.mass D + (1+p) :=
      (F.deleteCost _ _).trans (add_le_add le_rfl ((F.unionLe _ _).trans
        (add_le_add (F.unit _).le hd)))
    have h₂ : F.mass D ≤ F.mass Z + (1+a) :=
      (F.deleteCost _ _).trans (add_le_add le_rfl ((F.unionLe _ _).trans
        (add_le_add (F.unit _).le he)))
    linarith
  intro y hy
  have hn : j ∉ P y := fun hh => (Finset.mem_sdiff.mp hy).2
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz hy,hh⟩))
  refine le_trans (F.mono ?_) (le_of_not_ge (mt F.memHeavy.mpr hn))
  intro v hv
  simp only [Finset.mem_inter] at hv ⊢
  exact ⟨hv.1.1,hv.1.2.2,hv.2⟩

end SixVertexEH.Dom.Band
end
end

-- Source DExtend.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {l : ℕ}

/-- Put the saved slice back before all the blocks obtained recursively. -/
theorem prepend (hq : 0 < q) (hs : q ≤ s) (he : 0 ≤ ε) (he' : q ≤ ε*s)
    (hb : Y ⊆ F.block j ∩ R) (hy : s ≤ F.mass Y) (hz : Z ⊆ R)
    (hd : Disjoint Z (F.block j)) (h : ∀ x ∈ Z, F.mass (Y ∩ F.N G x) ≤ q)
    (hu : F.Thin G Z l q ε) : F.Thin G R (l+1) q ε := by
  obtain ⟨S,hS,U,hU,hp⟩ := hu
  have pos (i) (hi : i ∈ S) := hq.trans_le (hU i hi).2
  have hj : j ∉ S := by
    intro hj
    obtain ⟨x,hx⟩ := F.nonempty (pos j hj)
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ((hU j hj).1 hx)
    exact Finset.disjoint_left.mp hd h₂ h₁
  have hn (i) (hi : i ∈ S) : i ≠ j := fun e => hj (e ▸ hi)
  have cross (i) (hi : i ∈ S) : density G (U i) Y ≤ ε := by
    refine F.byMass ((hU i hi).1.trans Finset.inter_subset_left)
      (hb.trans Finset.inter_subset_left) (pos _ hi) (hq.trans_le (hs.trans hy)) (hn _ hi) ?_
    exact fun x hx => (h _ (Finset.mem_inter.mp ((hU i hi).1 hx)).2).trans
      (he'.trans (mul_le_mul_of_nonneg_left hy he))
  refine ⟨insert j S,by rw [Finset.card_insert_of_notMem hj,hS],
    fun i => if i = j then Y else U i,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp only [ite_true]
      exact ⟨hb,hs.trans hy⟩
    simp only [hn i hi,ite_false]
    exact ⟨(hU i hi).1.trans (Finset.inter_subset_inter (Finset.Subset.refl _) hz),(hU i hi).2⟩
  intro u hu' v hv'₀ huv
  rcases Finset.mem_insert.mp hu' with rfl|hu
  · have hv' := (Finset.mem_insert.mp hv'₀).resolve_left huv.symm
    simp only [ite_true,huv.symm,ite_false]
    rw [Count.densitySwap]
    exact cross _ hv'
  simp only [hn u hu,ite_false]
  rcases Finset.mem_insert.mp hv'₀ with rfl|hv
  · simp only [ite_true]
    exact cross _ hu
  simp only [hn v hv,ite_false]
  exact hp u hu v hv huv

end SixVertexEH.Dom.Band
end
end

-- Source DSparse.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {l : ℕ} {a b : ℝ}

/-- The residual mass pays for one more choice each time a vertex sees
at least m other large slices. If it cannot be found, sample all the
remaining output indices at once. -/
theorem sparse (hg : ¬ F.Transversal G) (hc : ¬ F.Joined G k q)
    (hq : 0 < q) (hq' : q ≤ 1/4) (he : 0 ≤ ε) (hs : q ≤ s)
    (hs' : s ≤ ε/4) (he' : q ≤ ε*s)
    (hm : 0 < m) (ha : (k:ℝ) * Fintype.card I ≤ m * a)
    (hb : 0 ≤ b) (hb' : m * Fintype.card I ≤ b*((Fintype.card I:ℝ)/2)^2)
    (hk : (k:ℝ) ≤ (Fintype.card I:ℝ)/2) (hk' : b*(k:ℝ)^2 ≤ 1/4)
    (hp : 0 ≤ p) (ha' : 0 ≤ a)
    (hl : l ≤ k) (hR : R ⊆ F.pool) (hd : ∀ x ∈ R, F.degree G x ≤ p)
    (hw : 3*(Fintype.card I:ℝ)/4 + l*(2+p+a) ≤ F.mass R) :
    F.Thin G R l q ε := by
  induction l generalizing R with
  | zero => exact ⟨∅,rfl,fun _ => ∅,by simp,by simp⟩
  | succ l ih =>
    by_cases h : ∃ x ∈ R, m ≤ sz (F.reports G R s x)
    · obtain ⟨x,hx,hx'⟩ := h
      obtain ⟨j,Y,Z,hy,hy',hz,hz',hw',hu⟩ := F.select hg hc hR hx (hd x hx) hm hx' ha
      refine F.prepend hq hs he he' hy hy' hz hz' hu
        (ih (by omega) (hz.trans hR) (fun x hx => hd _ (hz hx)) ?_)
      push_cast at hw
      linarith
    push Not at h
    have hw' : 3*(Fintype.card I:ℝ)/4 ≤ F.mass R :=
      (le_add_of_nonneg_right (by positivity)).trans hw
    exact F.quiet hR hw' (fun x hx => (h x hx).le) hq' he hs' (hq.trans_le hs)
      hm.le hb hb' hk hk' (by omega) hl

end SixVertexEH.Dom.Band
end
end

-- Source DRoot.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}

/-- Use n = t^(1/100) as the unit for the estimates in Lemma 12.2. -/
theorem scale {T : ℕ} (ht : ⌈(256:ℝ)^100⌉₊ ≤ T) :
    256 ≤ (T:ℝ)^(1/100:ℝ) ∧ ((T:ℝ)^(1/100:ℝ))^100 = T ∧
    2 ≤ ⌈(T:ℝ)^(1/100:ℝ)⌉₊ ∧ (⌈(T:ℝ)^(1/100:ℝ)⌉₊:ℝ) ≤ 2*(T:ℝ)^(1/100:ℝ) := by
  have h₀ : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have h₁ := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp ht)
    (by norm_num : (0:ℝ) ≤ 1/100)
  rw [← Real.rpow_natCast_mul (by norm_num),
    show (↑(100:ℕ):ℝ)*(1/100) = 1 by norm_num,Real.rpow_one] at h₁
  refine ⟨h₁,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast h₀,
      show (1/100:ℝ)*(↑(100:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  · have h : (2:ℝ) ≤ ⌈(T:ℝ)^(1/100:ℝ)⌉₊ :=
      (le_trans (by norm_num) h₁).trans (Nat.le_ceil _)
    exact_mod_cast h
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)^(1/100:ℝ) by positivity)]

theorem gap (hn : 256 ≤ n) (i j : ℕ) (h : i < j) : 256*n^i ≤ n^j := by
  have h₀ : 1 ≤ n := by linarith
  calc
    _ ≤ n * n^i := mul_le_mul_of_nonneg_right hn (pow_nonneg (by linarith) _)
    _ = n^(i+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h₀ h

theorem tiny (hn : 256 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/(n^100)^16) :
    ε ≤ 1/4 ∧ n^100 * ε^3 ≤ 1 ∧ ε^3 ≤ (1/n^20)/2 := by
  have h : 1 ≤ n := by linarith
  have hn' : 0 < n := by linarith
  have h₁ : ε ≤ 1/n^100 :=
    he'.trans (one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (one_le_pow₀ h) (by decide)))
  have ht : 4 ≤ n^100 := by linarith [gap hn 0 100 (by decide)]
  have h₂ := h₁.trans (one_div_le_one_div_of_le (by norm_num) ht)
  have h₃ := pow_le_of_le_one he.le (by linarith : ε ≤ 1) (by decide : (3:ℕ) ≠ 0)
  refine ⟨h₂,?_,(h₃.trans h₁).trans ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (h₃.trans h₁)
  · field_simp
    linarith [gap hn 0 80 (by decide)]

end SixVertexEH.Dom
end
end

-- Source DDenseScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}

set_option maxHeartbeats 800000 in
theorem denseScale (hn : 256 ≤ n) (hk : 0 ≤ k) (hu : k ≤ 2*n) :
    1/n^4 ≤ 1/4 ∧ 2*k*(1/n^3)^2 ≤ 1/2 ∧ 2*k ≤ n^90/4 ∧
    n^90/4 + n^100*(1/n^20) ≤ n^90/2 ∧
    n^120 ≤ 16/n^60*(n^90/4)^2 ∧
    16/n^60*(2*k)^2 ≤ (1/n^3)^2*(1/n^4)*(1/n^20)^2 ∧
    n^100*(n^90/2)+(n^100/n^120)*(2*k*(n^100)^2) ≤ n^94*n^96 := by
  have h : 0 < n := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith [gap hn 0 4 (by decide)]
  · apply le_trans (b:=2*(2*n)*(1/n^3)^2) (by gcongr)
    field_simp
    linarith [gap hn 0 5 (by decide)]
  · linarith [gap hn 1 90 (by decide)]
  · field_simp
    linarith [gap hn 0 10 (by decide),gap hn 80 90 (by decide),show 0 < n^80 by positivity]
  · field_simp
    norm_num
  · apply le_trans (b:=16/n^60*(2*(2*n))^2) (by gcongr)
    field_simp
    linarith [gap hn 0 8 (by decide)]
  · apply le_trans (b:=n^100*(n^90/2)+(n^100/n^120)*(2*(2*n)*(n^100)^2)) (by gcongr)
    field_simp
    linarith [gap hn 0 9 (by decide),gap hn 181 190 (by decide),show 0 < n^181 by positivity]

end SixVertexEH.Dom
end
end

-- Source DThinScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}

set_option maxHeartbeats 800000 in
theorem thinScale (hn : 256 ≤ n) (hk : 0 ≤ k) (hu : k ≤ 2*n) :
    k * n^100 ≤ n^5 * (k*n^95) ∧
    n^5 * n^100 ≤ 4/n^95 * (n^100/2)^2 ∧
    k ≤ n^100/2 ∧ 4/n^95*k^2 ≤ 1/4 ∧
    3*n^100/4 + k*(2+n^96+k*n^95) ≤ n^100 - n^94 := by
  have h : 0 < n := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact le_of_eq (by ring)
  · field_simp
    norm_num
  · linarith [gap hn 1 100 (by decide)]
  · apply le_trans (b:=4/n^95*(2*n)^2) (by gcongr)
    field_simp
    linarith [gap hn 0 93 (by decide)]
  · apply le_trans (b:=3*n^100/4 + (2*n)*(2+n^96+(2*n)*n^95)) (by gcongr)
    linarith [gap hn 1 100 (by decide),gap hn 94 100 (by decide),
      gap hn 97 100 (by decide),show 0 < n^100 by positivity]

end SixVertexEH.Dom
end
end

-- Source DConclusion.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I] {n : ℝ}

set_option maxHeartbeats 900000 in
theorem dichotomy (hg : ¬ F.Transversal G) (hn : 256 ≤ n)
    (ht : n^100 = Fintype.card I) (hk : 2 ≤ k) (hu : (k:ℝ) ≤ 2*n)
    (he : 0 < ε) (he' : ε ≤ 1/(Fintype.card I:ℝ)^16) :
    F.Joined G k (ε^3) ∨ F.Thin G F.pool k (ε^3) ε := by
  by_cases hc : F.Joined G k (ε^3)
  · exact Or.inl hc
  right
  have hn' : 0 < n := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [← ht] at he'
  obtain ⟨he₁,he₂,he₃⟩ := tiny hn he he'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := denseScale hn (Nat.cast_nonneg _) hu
  rw [ht] at h₄ h₇ he₂
  have h₈ := F.noCenter hg hc hk (by positivity) (by positivity) h₁ h₂
    (by positivity) he₃ (by positivity) h₃ h₄ h₅ h₆
  have h₉ := F.edgeBound hg hc (by positivity) (he₂.trans hk') (by positivity) (by positivity) h₈
  obtain ⟨R,hR,hw,hd⟩ := F.discard (by positivity) (h₉.trans h₇)
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := thinScale hn (Nat.cast_nonneg _) hu
  rw [ht] at a₁ a₂ a₃ a₅
  have hε : ε ≤ 1 := by linarith
  have hq : ε^3 ≤ ε^2 := pow_le_pow_of_le_one he.le hε (by decide)
  have hs : ε^2 ≤ ε/4 := by nlinarith
  have hq' : ε^3 ≤ 1/4 := hq.trans (hs.trans (by linarith))
  obtain ⟨S,hS,U,hU,hp⟩ := F.sparse hg hc (by positivity) hq' he.le hq hs
    (by exact le_of_eq (by ring)) (by positivity) a₁ (by positivity) a₂ a₃ a₄
    (by positivity) (by positivity) (le_refl k) hR hd (a₅.trans hw)
  exact ⟨S,hS,U,fun i hi => ⟨(hU i hi).1.trans (Finset.inter_subset_inter
    (Finset.Subset.refl _) hR),(hU i hi).2⟩,hp⟩

end SixVertexEH.Dom.Band
end
end

-- Source DSquare.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom.Band
variable {I V : Type} {G J : SimpleGraph V} {X Y Z R A B : Finset V} {S U : Finset I}
  {x y z a b c d : V} {i j : I} {k t : ℕ} {ε δ q s m M p : ℝ}
  (F : Band I V)

variable [Fintype I]

omit [Fintype I] in
theorem indexSample (h : k ≤ S.card) :
    ∃ ι : Fin k ↪ I, ∀ i, ι i ∈ S := by
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq h
  let e : Fin k ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans he)).symm
  exact ⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun i => ht (e i).property⟩

theorem untag (hq : 0 < q) (h : F.Joined G k q ∨ F.Thin G F.pool k q ε) :
    ∃ (ι : Fin k ↪ I) (B : Fin k → Finset V),
      (∀ i, B i ⊆ F.block (ι i) ∧ (B i).Nonempty ∧ q * sz (F.block (ι i)) ≤ sz (B i)) ∧
      CompleteOrThin G B ε := by
  have lift (i) (X : Finset V) (hx : X ⊆ F.block i) (hy : q ≤ F.mass X) :=
    And.intro hx (And.intro (F.nonempty (hq.trans_le hy)) ((F.relative hx).mp hy))
  rcases h with ⟨S,hS,U,hu,hp⟩ | ⟨S,hS,U,hu,hp⟩
  · obtain ⟨ι,hι⟩ := indexSample hS
    exact ⟨ι,fun i => U (ι i),fun i => lift _ _ (hu _ (hι i)).1 (hu _ (hι i)).2,
      Or.inl fun i j hij => hp _ (hι i) _ (hι j) (ι.injective.ne hij)⟩
  · obtain ⟨ι,hι⟩ := indexSample hS.ge
    exact ⟨ι,fun i => U (ι i),fun i => lift _ _
      ((hu _ (hι i)).1.trans Finset.inter_subset_left) (hu _ (hι i)).2,
      Or.inr fun i j hij => hp _ (hι i) _ (hι j) (ι.injective.ne hij)⟩

omit [Fintype I] in
theorem label [Nonempty I] {A : I → Finset V} (hb : Blocks X A 0) :
    ∃ F : Band I V, F.block = A := by
  have label (x : V) : ∃ j, ∀ i, x ∈ A i → j = i := by
    by_cases h : ∃ i, x ∈ A i
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun i hi => Classical.byContradiction fun h => Finset.disjoint_left.mp (hb.2 h) hj hi⟩
    · exact ⟨Classical.arbitrary _,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose f hf using label
  exact ⟨⟨A,f,fun i => (hb.1 i).2.1,fun i x hx => hf x i hx⟩,rfl⟩

end SixVertexEH.Dom.Band
end

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Lemma 12.2. No induced square has a vertex in each of four distinct blocks. -/
theorem lem_12_2 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Fin t → Finset (Fin n)), Blocks Finset.univ A 0 →
    (¬ ∃ (f : cycleGraph 4 ↪g G) (ι : Fin 4 ↪ Fin t), ∀ i, f i ∈ A (ι i)) →
    let k := ⌈(t : ℝ) ^ ((1 : ℝ) / 100)⌉₊
    ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset (Fin n)), Retained A ι B (ε ^ 3) ∧
      CompleteOrThin G B ε := by
  refine ⟨⌈(256:ℝ)^100⌉₊,?_⟩
  intro t ht ε he he' n G A hb hg
  have ht' : 0 < t := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) ht
  let _ : Nonempty (Fin t) := ⟨⟨0,ht'⟩⟩
  obtain ⟨F,rfl⟩ := Dom.Band.label hb
  obtain ⟨hn,hu,hk,hk'⟩ := Dom.scale ht
  have ht₁ : ((t:ℝ)^(1/100:ℝ))^100 = Fintype.card (Fin t) := by simpa using hu
  rw [← Fintype.card_fin t] at he'
  exact F.untag (by positivity) (F.dichotomy hg hn ht₁ hk hk' he he')

end SixVertexEH
end
end

-- Source DDomino.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}


/-- In the order a,u,v,b,c,d, the cycle has the sole chord ab. -/
theorem forbidden (h : Avoids G domino)
    (hau : G.Adj a u) (hav : ¬G.Adj a v) (hab : G.Adj a b)
    (hac : ¬G.Adj a c) (had : G.Adj a d) (huv : G.Adj u v)
    (hub : ¬G.Adj u b) (huc : ¬G.Adj u c) (hud : ¬G.Adj u d)
    (hvb : G.Adj v b) (hvc : ¬G.Adj v c) (hvd : ¬G.Adj v d)
    (hbc : G.Adj b c) (hbd : ¬G.Adj b d) (hcd : G.Adj c d) : False := by
  apply h
  apply sixRows (a:=a) (b:=u) (c:=v) (d:=b) (e:=c) (f:=d)
  · unfold domino; decide +kernel
  · exact iff_of_true hau (by unfold domino; decide)
  · exact iff_of_false hav (by unfold domino; decide)
  · exact iff_of_true hab (by unfold domino; decide)
  · exact iff_of_false hac (by unfold domino; decide)
  · exact iff_of_true had (by unfold domino; decide)
  · exact iff_of_true huv (by unfold domino; decide)
  · exact iff_of_false hub (by unfold domino; decide)
  · exact iff_of_false huc (by unfold domino; decide)
  · exact iff_of_false hud (by unfold domino; decide)
  · exact iff_of_true hvb (by unfold domino; decide)
  · exact iff_of_false hvc (by unfold domino; decide)
  · exact iff_of_false hvd (by unfold domino; decide)
  · exact iff_of_true hbc (by unfold domino; decide)
  · exact iff_of_false hbd (by unfold domino; decide)
  · exact iff_of_true hcd (by unfold domino; decide)

theorem corners (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    (cycleGraph 4).Adj j k ∧ (cycleGraph 4).Adj k l ∧ (cycleGraph 4).Adj i l ∧
    ¬ (cycleGraph 4).Adj i k ∧ ¬ (cycleGraph 4).Adj j l := by
  revert i j
  decide +kernel

end SixVertexEH.Dom
end
end

-- Source DHandles.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}

variable {U : I → Finset V} {e : I → V} {i j : I}

theorem off (hh : Handles G U e) (hne : i ≠ j) (hx : x ∈ U j) : ¬ G.Adj (e i) x :=
  fun h => hne (((hh.2 i j).2 x hx).mp h)

theorem onBlock (hh : Handles G U e) (hx : x ∈ U i) : G.Adj (e i) x :=
  ((hh.2 i i).2 x hx).mpr rfl

/-- A transversal square on the blocks cannot use a pair of adjacent handles. -/
theorem noAcross (hg : Avoids G domino) (hh : Handles G U e)
    (C : Finset I) (hc : G.IsClique (e '' (C : Set I)))
    (g : Fin k ↪ I) (hs : ∀ i, g i ∈ C) :
    ¬ ∃ (f : cycleGraph 4 ↪g G) (ι : Fin 4 ↪ Fin k), ∀ i, f i ∈ U (g (ι i)) := by
  rintro ⟨f,ι,hf⟩
  have ne {i j : Fin 4} (h : i ≠ j) := g.injective.ne (ι.injective.ne h)
  have h01 := (f.map_rel_iff).mpr (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := (f.map_rel_iff).mpr (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := (f.map_rel_iff).mpr (by decide : (cycleGraph 4).Adj 2 3)
  have h03 := (f.map_rel_iff).mpr (by decide : (cycleGraph 4).Adj 0 3)
  have h02 : ¬G.Adj (f 0) (f 2) := mt f.map_rel_iff.mp (by decide)
  have h13 : ¬G.Adj (f 1) (f 3) := mt f.map_rel_iff.mp (by decide)
  have he : G.Adj (e (g (ι 0))) (e (g (ι 1))) :=
    hc (Set.mem_image_of_mem e (hs _)) (Set.mem_image_of_mem e (hs _))
      (hh.1.ne (ne (by decide)))
  exact forbidden hg (onBlock hh (hf 0)).symm
    (fun h => off hh (ne (by decide)) (hf 0) h.symm) h01 h02 h03 he
    (off hh (ne (by decide)) (hf 1)) (off hh (ne (by decide)) (hf 2))
    (off hh (ne (by decide)) (hf 3)) (onBlock hh (hf 1))
    (off hh (ne (by decide)) (hf 2)) (off hh (ne (by decide)) (hf 3)) h12 h13 h23

/-- Conversely, an edge joining two blocks and an edge joining their
handles force that handle edge to be in no induced square. -/
theorem noAround (hg : Avoids G domino) (hh : Handles G U e)
    (he : G.Adj (e i) (e j)) (ha : a ∈ U i) (hb : b ∈ U j) (hab : G.Adj a b) :
    (bare (G.comap e)).Adj i j := by
  refine ⟨he,?_⟩
  rintro ⟨f,⟨p,rfl⟩,⟨q,rfl⟩⟩
  obtain ⟨r,s,pr,ps,qr,qs,hqr,hrs,hps,hpr,hqs⟩ :=
    corners p q (f.map_rel_iff.mp he)
  have hpq : f p ≠ f q := fun h => he.ne (congrArg e h)
  exact forbidden hg (onBlock hh ha) (off hh hpq hb) he
    (mt f.map_rel_iff.mp hpr) (f.map_rel_iff.mpr hps) hab
    (fun h => off hh hpq.symm ha h.symm)
    (fun h => off hh (f.injective.ne pr.symm) ha h.symm)
    (fun h => off hh (f.injective.ne ps.symm) ha h.symm)
    (onBlock hh hb).symm
    (fun h => off hh (f.injective.ne qr.symm) hb h.symm)
    (fun h => off hh (f.injective.ne qs.symm) hb h.symm)
    (f.map_rel_iff.mpr hqr) (mt f.map_rel_iff.mp hqs) (f.map_rel_iff.mpr hrs)

end SixVertexEH.Dom
end
end

-- Source DStable.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}


private theorem missed (h : y ∈ misses G A x) : ¬G.Adj x y := (Finset.mem_filter.mp h).2

theorem missesBare [Fintype V] (G : SimpleGraph V) (x : V) :
    sz (misses (bare G)ᶜ Finset.univ x) ≤ 1 + sz (nbr G x) := by
  have h : misses (bare G)ᶜ Finset.univ x ⊆ {x} ∪ nbr G x := by
    intro y hy
    have hn := missed hy
    by_cases he : x = y
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr he.symm)
    apply Finset.mem_union_right
    exact memNbr.mpr (Classical.byContradiction fun hh => hn (by rw [compl_adj];exact ⟨he,hh⟩))
  exact (Count.mono h).trans ((Count.unionBound _ _).trans_eq (by simp [sz]))

theorem stable (G : SimpleGraph (Fin t)) (ht : 1 ≤ t) :
    ∃ S : Finset (Fin t), (t:ℝ) ≤ sz S * (1 + 2 * G.cliqueNum * Real.sqrt t) ∧
      ∀ i ∈ S, ∀ j ∈ S, ¬(bare G).Adj i j := by
  obtain ⟨S,_,hc,hs⟩ := randomClique (bare G)ᶜ Finset.univ
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => missesBare G i)
  rw [Finset.sum_add_distrib,total,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  have h : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh := (div_le_iff₀ h).mp (lem_12_3 t ht G)
  refine ⟨S,?_,?_⟩
  · have hl := hs.trans (mul_le_mul_of_nonneg_left (hu.trans
      (add_le_add le_rfl hh)) (Count.nn _))
    rw [show sz (Finset.univ : Finset (Fin t)) = (t:ℝ) by simp [sz]] at hl
    apply le_of_mul_le_mul_right _ h
    linarith only [hl]
  intro i hi j hj he
  have hn := hc hi hj he.ne
  rw [compl_adj] at hn
  exact hn.2 he

theorem fewHandles {U : Fin t → Finset V} {e : Fin t → V} {r : ℝ}
    (hg : Avoids G domino) (hh : Handles G U e) (ht : 1 ≤ t)
    (hn : ¬ ∃ S : Finset (Fin t), r ≤ sz S ∧ G.IsClique (e '' (S : Set (Fin t)))) :
    ∃ S : Finset (Fin t), (t:ℝ) ≤ sz S * (1 + 2*r*Real.sqrt t) ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj (e i) (e j) → Anticomplete G (U i) (U j) := by
  let H := G.comap e
  have hl : (H.cliqueNum:ℝ) ≤ r := by
    obtain ⟨C,hC⟩ := H.exists_isNClique_cliqueNum
    by_contra! hr
    apply hn
    refine ⟨C,by rw [sz,hC.card_eq];exact hr.le,?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    exact hC.isClique hi hj (fun h => hij (congrArg e h))
  obtain ⟨S,hs,hu⟩ := stable H ht
  refine ⟨S,hs.trans ?_,?_⟩
  · have := Count.nn S
    gcongr
  intro i hi j hj he x hx y hy hxy
  exact hu _ hi _ hj (noAround hg hh he hx hy hxy)

end SixVertexEH.Dom
end
end

-- Source DCombScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}

theorem ten (ht : 0 ≤ t) : (t^(1/10:ℝ))^10 = t := by
  rw [← Real.rpow_mul_natCast ht,show (1/10:ℝ)*(↑(10:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]

theorem bigRoot (hx : 0 ≤ n) (ht : n^10 ≤ t) : n ≤ t^(1/10:ℝ) := by
  have hu := Real.rpow_le_rpow (pow_nonneg hx _) ht (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul hx,show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,Real.rpow_one] at hu
  exact hu

theorem combScale (ht : 3^10 ≤ t) (h : t ≤ n*(1+2*t^(1/10:ℝ)*Real.sqrt t)) :
    t^(3/10:ℝ) ≤ n := by
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let x := t^(1/10:ℝ)
  have hx : 3 ≤ x := bigRoot (by norm_num) ht
  have hx' : 0 < x := by linarith
  have he : x^10 = t := ten ht'.le
  have hr : x^3 = t^(3/10:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast ht'.le,show (1/10:ℝ)*(↑(3:ℕ):ℝ) = 3/10 by norm_num]
  have hs : x^5 = Real.sqrt t := by
    unfold x
    rw [← Real.rpow_mul_natCast ht'.le,show (1/10:ℝ)*(↑(5:ℕ):ℝ) = 1/2 by norm_num,
      Real.sqrt_eq_rpow]
  rw [← hr]
  rw [← hs] at h
  change t ≤ n*(1+2*x*x^5) at h
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*x*x^5 by positivity)
  refine le_trans ?_ h
  rw [← he]
  have hu := pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 3 ≤ 9)
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^9 by positivity)]

end SixVertexEH.Dom
end
end

-- Source DComb.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Corollary 12.4. Clique and nonclique cases for handles of a blockade. -/
theorem cor_12_4 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A : Fin t → Finset (Fin n)) (b : Fin t → Fin n), Blocks Finset.univ A 0 →
    Handles G A b →
    let big := ∃ S : Finset (Fin t), (t : ℝ) ^ ((1 : ℝ) / 10) ≤ sz S ∧
      G.IsClique (b '' (S : Set (Fin t)))
    (big → ∃ k : ℕ, (t : ℝ) ^ ((1 : ℝ) / 1000) ≤ (k : ℝ) ∧
      ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset (Fin n)),
        Retained A ι B (ε ^ 3) ∧ CompleteOrThin G B ε) ∧
    (¬ big → ∃ S : Finset (Fin t), (t : ℝ) ^ ((3 : ℝ) / 10) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj (b i) (b j) → Anticomplete G (A i) (A j)) := by
  obtain ⟨m,hm⟩ := lem_12_2
  refine ⟨max (m^10) (3^10),?_⟩
  intro t ht ε he he' n G hg A b ha hh
  have h₁ : (m:ℝ)^10 ≤ t := by exact_mod_cast (le_trans (le_max_left _ _) ht)
  have h₂ : (3:ℝ)^10 ≤ t := by exact_mod_cast (le_trans (le_max_right _ _) ht)
  have ht' : 1 ≤ t := by
    have : (1:ℝ) ≤ t := le_trans (by norm_num) h₂
    exact_mod_cast this
  constructor
  · rintro ⟨C,hw,hc⟩
    have h₃ : m ≤ C.card := by
      have h : (m:ℝ) ≤ C.card := (Dom.bigRoot (Nat.cast_nonneg m) h₁).trans hw
      exact_mod_cast h
    have h₄ : 0 < sz C := lt_of_lt_of_le (by positivity) hw
    have h₅ : ε ≤ 1 / (C.card:ℝ)^16 := by
      apply le_trans he'
      apply one_div_le_one_div_of_le (pow_pos h₄ _)
      exact pow_le_pow_left₀ h₄.le (Nat.cast_le.mpr (Finset.card_le_univ C |>.trans_eq
        (Fintype.card_fin _))) _
    obtain ⟨g,hg'⟩ := Dom.Band.indexSample (le_refl C.card)
    have ha' : Blocks Finset.univ (fun i => A (g i)) 0 :=
      ⟨fun i => ha.1 _,fun _ _ hij => ha.2 (g.injective.ne hij)⟩
    obtain ⟨ι,B,hr,hp⟩ := hm _ h₃ ε he h₅ n G _ ha' (Dom.noAcross hg hh C hc g hg')
    refine ⟨_,?_,ι.trans g,B,hr,hp⟩
    have h := Real.rpow_le_rpow (by positivity) hw (by norm_num : (0:ℝ) ≤ 1/100)
    rw [← Real.rpow_mul (by positivity),show (1/10:ℝ)*(1/100) = 1/1000 by norm_num] at h
    exact h.trans (Nat.le_ceil _)
  · intro hn
    obtain ⟨S,hs,hu⟩ := Dom.fewHandles hg hh ht' hn
    exact ⟨S,Dom.combScale h₂ hs,hu⟩

end SixVertexEH
end
end

-- Source DStrip.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}

/-- Two jointly disjoint sequences with complete diagonal and degree bounds off it.
These are conditions (i) and (ii) in Section 12. -/
structure Paired [Fintype V] (G : SimpleGraph V) (A B : I → Finset V) (x : ℝ) : Prop where
  first : Blocks Finset.univ A 0
  second : Blocks Finset.univ B 0
  cross_disjoint : ∀ i j, Disjoint (A i) (B j)
  diagonal : ∀ i, CompleteTo G (A i) (B i)
  off : ∀ i j, i ≠ j → LowDegreePair G (A i) (B j) x

/-- Condition (iii). Off-diagonal edges force the two indicated completions. -/
def OffDiagonal (G : SimpleGraph V) (A B : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ B j, G.Adj a b → Full G a (A j) ∧ Full G b (B i)

/-- Condition (iv) concerns ordered pairs, with the choice of sequence allowed to vary. -/
def OneUniform (G : SimpleGraph V) (A B : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → (∀ a ∈ A i, ¬ Mixed G a (A j)) ∨ (∀ b ∈ B i, ¬ Mixed G b (B j))

end SixVertexEH
end

noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} [Fintype V] {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem flip (h : Paired G A B x) : Paired G B A x where
  first := h.second
  second := h.first
  cross_disjoint i j := (h.cross_disjoint j i).symm
  diagonal i _ ha _ hb := (h.diagonal i _ hb _ ha).symm
  off i j hij := ⟨(h.off j i hij.symm).2,(h.off j i hij.symm).1⟩

theorem strip [Fintype I] [Fintype J] (h : Paired G A B x)
    (W : I → J → V) (hw : ∀ i j, W i j ∈ B i)
    (hx : x ≤ p) (hp : 0 ≤ p) (hc : Fintype.card (I × J) * p ≤ (1/2:ℝ)) (i : I) :
    ∃ X ⊆ A i, sz (A i)/2 ≤ sz X ∧ X.Nonempty ∧
      ∀ a ∈ X, ∀ j, i ≠ j → ∀ u, ¬G.Adj a (W j u) := by
  let D (z : I × J) := if i ≠ z.1 then trace G (W z.1 z.2) (A i) else ∅
  let U := Finset.univ.biUnion D
  have sub : U ⊆ A i := by
    intro v hv
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hv
    unfold D at hz
    split at hz
    · exact Count.traceSub _ _ _ hz
    · simp at hz
  have hd (z : I × J) (_ : z ∈ Finset.univ) : sz (D z) ≤ p * sz (A i) := by
    unfold D
    split
    next hn =>
      exact ((h.off _ _ hn).2 _ (hw z.1 z.2)).trans
        (mul_le_mul_of_nonneg_right hx (Count.nn _))
    · simpa [sz] using mul_nonneg hp (Count.nn (A i))
  have hu : sz U ≤ sz (A i)/2 := by
    refine ((Count.biBound _ D).trans (Finset.sum_le_sum hd)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hc (Count.nn (A i))]
  have hl : sz (A i)/2 ≤ sz (A i \ U) := by rw [Count.sub sub];linarith
  have hpos := (half_pos (Count.pos (h.first.1 i).2.1)).trans_le hl
  refine ⟨_,Finset.sdiff_subset,hl,Finset.card_pos.mp (Nat.cast_pos.mp hpos),?_⟩
  intro a ha j hij u hadj
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  apply hn
  refine Finset.mem_biUnion.mpr ⟨(j,u),Finset.mem_univ _,?_⟩
  simp [D,ne_eq,hij]
  exact Finset.mem_filter.mpr ⟨ha,hadj.symm⟩

end SixVertexEH.Dom
end
end

-- Source DReps.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} [Fintype V] {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem chooseEnds [LinearOrder I] (h : Paired G A B x) :
    ∃ W : I → I → V, (∀ i j, W i j ∈ B i) ∧
      ∀ i j, i ≠ j → ¬ Anticomplete G (B i) (B j) → G.Adj (W i j) (W j i) := by
  have pick (i j : I) : ∃ u ∈ B i, ∃ v ∈ B j,
      ¬ Anticomplete G (B i) (B j) → G.Adj u v := by
    by_cases h₀ : Anticomplete G (B i) (B j)
    · obtain ⟨u,hu⟩ := (h.second.1 i).2.1
      obtain ⟨v,hv⟩ := (h.second.1 j).2.1
      exact ⟨u,hu,v,hv,fun hn => (hn h₀).elim⟩
    unfold Anticomplete EmptyTo at h₀
    push Not at h₀
    obtain ⟨u,hu,v,hv,he⟩ := h₀
    exact ⟨u,hu,v,hv,fun _ => he⟩
  choose u hu v hv he using pick
  refine ⟨fun i j => if i < j then u i j else v j i,?_,?_⟩
  · intro i j
    dsimp only
    split
    · exact hu _ _
    · exact hv _ _
  intro i j hij hn
  rcases lt_or_gt_of_ne hij with hl|hl
  · simpa [hl,not_lt_of_ge hl.le] using he i j hn
  · have h' : ¬ Anticomplete G (B j) (B i) :=
      fun h => hn fun _ hu _ hv ha => h _ hv _ hu ha.symm
    simpa [hl,not_lt_of_ge hl.le] using (he j i h').symm

theorem reps [LinearOrder I] [Fintype I] (hg : Avoids G domino) (h : Paired G A B x)
    (hx : x ≤ p) (hp : 0 ≤ p) (hc : Fintype.card (I × I) * p ≤ (1/2:ℝ)) :
    ∃ e : I → V, (∀ i, e i ∈ A i) ∧ ∀ i j, i ≠ j →
      CompleteTo G (A i) (A j) → ¬ Anticomplete G (B i) (B j) →
      (bare (G.comap e)).Adj i j := by
  obtain ⟨W,hw,he⟩ := chooseEnds h
  choose X hs _ hne hd using strip h W hw hx hp hc
  choose e hm using hne
  have ha (i) := hs i (hm i)
  have off (i j) (hij : i ≠ j) (u) := hd i _ (hm i) j hij u
  refine ⟨e,ha,?_⟩
  intro i j hij hA hB
  have hij' := hA _ (ha i) _ (ha j)
  refine ⟨hij',?_⟩
  rintro ⟨f,⟨u,rfl⟩,⟨v,rfl⟩⟩
  obtain ⟨r,s,ur,us,vr,vs,hvr,hrs,hus,hur,hvs⟩ := corners u v (f.map_rel_iff.mp hij')
  exact forbidden hg (h.diagonal _ _ (ha _) _ (hw _ _)) (off _ _ hij _) hij'
    (mt f.map_rel_iff.mp hur) (f.map_rel_iff.mpr hus) (he _ _ hij hB)
    (fun h => off _ _ hij.symm _ h.symm)
    (fun h => off _ _ (f.injective.ne ur.symm) _ h.symm)
    (fun h => off _ _ (f.injective.ne us.symm) _ h.symm)
    (h.diagonal _ _ (ha _) _ (hw _ _)).symm
    (fun h => off _ _ (f.injective.ne vr.symm) _ h.symm)
    (fun h => off _ _ (f.injective.ne vs.symm) _ h.symm)
    (f.map_rel_iff.mpr hvr) (mt f.map_rel_iff.mp hvs) (f.map_rel_iff.mpr hrs)

end SixVertexEH.Dom
end
end
