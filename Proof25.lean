import Proof24

-- Source RDist.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Renew
open ExactPairs
variable {V : Type} {G J : SimpleGraph V} {A B W X Y S T : Finset V}
  {a b u v x y : V} {q p z r w d m l : ℝ} {k n t : ℕ}
  {U P L : Fin t → Finset V} {Z : SimpleGraph (Fin t)} {i j : Fin t}

theorem other (h : Distinguishes G X Y u v) : Distinguishes Gᶜ X Y v u := by
  obtain ⟨hx,hy,hd,huv,h₁,h₂,h₃,h₄,hu,hu',hv,hv'⟩ := h
  have hh {u : V} {A : Finset V} (hn : u ∉ A) (he : EmptyTo G u A) : Full Gᶜ u A := by
    intro x hx
    rw [compl_adj]
    exact ⟨fun e => hn (e ▸ hx),he _ hx⟩
  exact ⟨hx,hy,hd,huv.symm,h₃,h₄,h₁,h₂,hh h₃ hv',fun _ ha he => he.2 (hv _ ha),
    hh h₂ hu',fun _ ha he => he.2 (hu _ ha)⟩

def pin (Z : SimpleGraph (Fin t)) (a b : Fin t → V) (i j : Fin t) :=
  if Z.Adj i j then a i else b i

variable {f g : Fin t → V}

theorem own (h : Pair G Z U d w i (f i) (g i) (P i)) (j : Fin t) :
    pin Z f g i j ∈ U i ∧ Full (errGraph G Z i j) (pin Z f g i j) (P i) := by
  unfold pin errGraph
  split
  · exact ⟨h.fst,h.left⟩
  exact ⟨h.snd,h.right⟩

theorem omitOther (h : ∀ i, Pair G Z U d w i (f i) (g i) (P i))
    (hd : 0 ≤ d) (i : Fin t) :
    ∃ X ⊆ P i, (w-t*d)*sz (U i) ≤ sz X ∧
      ∀ j, i ≠ j → EmptyTo (errGraph G Z j i) (pin Z f g j i) X := by
  let F := fun j => trace (errGraph G Z j i) (pin Z f g j i) (U i)
  have hh (j) (hj : i ≠ j) : sz (F j) ≤ d*sz (U i) := by
    apply (h j).control i hj.symm
    unfold pin
    split <;> simp
  obtain ⟨X,hx,hs,hn⟩ := remove (P i) i F hh (mul_nonneg hd (Count.nn _))
  exact ⟨X,hx,by linarith only [hs,(h i).width],fun j hj x hv ha =>
    hn j hj x hv (Finset.mem_filter.mpr ⟨(h i).sub (hx hv),ha⟩)⟩

theorem dist (h : ∀ i, Pair G Z U d w i (f i) (g i) (P i))
    (hu : Pairwise fun i j => Disjoint (U i) (U j))
    (hl : ∀ i, L i ⊆ P i) (hn : ∀ i, (L i).Nonempty)
    (he : ∀ i j, i ≠ j → EmptyTo (errGraph G Z j i) (pin Z f g j i) (L i))
    (hij : i ≠ j) : ∃ a b, Distinguishes G (L i) (L j) a b := by
  let J := errGraph G Z i j
  let a := pin Z f g i j
  let b := pin Z f g j i
  have hs : errGraph G Z j i = J := by unfold J errGraph; rw [adj_comm]
  obtain ⟨ha,ha'⟩ := own (h i) j
  obtain ⟨hb,hb'⟩ := own (h j) i
  rw [hs] at hb'
  have h₁ := he i j hij
  rw [hs] at h₁
  have hi := (hl i).trans (h i).sub
  have hj := (hl j).trans (h j).sub
  have hd := Finset.disjoint_left.mp (hu hij)
  have hc : Distinguishes J (L i) (L j) a b :=
    ⟨hn i,hn j,Disjoint.mono hi hj (hu hij),fun e => hd ha (show a ∈ U j by rw [e]; exact hb),
      fun hx => (ha' a (hl i hx)).ne rfl,fun hx => hd ha (hj hx),
      fun hx => hd (hi hx) hb,fun hx => (hb' b (hl j hx)).ne rfl,
      fun _ hx => ha' _ (hl i hx),he j i hij.symm,fun _ hx => hb' _ (hl j hx),h₁⟩
  unfold J errGraph at hc
  split at hc
  · have h' := other hc
    rw [compl_compl] at h'
    exact ⟨b,a,h'⟩
  exact ⟨a,b,hc⟩

end SixVertexEH.Renew
end
end

-- Source RBound.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Renew
open ExactPairs
variable {V : Type} {G J : SimpleGraph V} {A B W X Y S T : Finset V}
  {a b u v x y : V} {q p z r w d m l : ℝ} {k n t : ℕ}
  {U P L : Fin t → Finset V} {Z : SimpleGraph (Fin t)} {i j : Fin t}

theorem costs (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : t = cutLength q (10^20)) :
    t*q^50 ≤ 1/5 ∧ 4*q^10 ≤ q^8 ∧ q^21 ≤ (q^10)^2/4 - t*q^50 := by
  have hb : (t:ℝ) ≤ 2*q⁻¹ := by
    rw [ht,cutLength,neg_div,← Real.rpow_neg_one]
    exact (Marker.cutUpper hq hu (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hq (Columns.unit hu) (by norm_num)) (by norm_num))
  have hc : t*q^50 ≤ 2*q^49 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    field_simp
  have hn := Probe.smaller hq hu (by decide : 8 < 10)
  have h₁ := Probe.smaller hq hu (by decide : 20 < 21)
  have h₂ := Probe.smaller hq hu (by decide : 20 < 49)
  have h₃ := Probe.smaller hq hu (by decide : 0 < 49)
  exact ⟨by linarith only [hc,h₃],by linarith only [hn,show 0 < q^8 by positivity],
    by linarith only [hc,h₁,h₂,show 0 < q^20 by positivity]⟩

theorem preserve (hq : 0 < q) (hu : q ≤ Cut.cap) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hx' : q^21*sz A ≤ sz X) (hy' : q^21*sz B ≤ sz Y)
    (ha : 0 < sz A) (hb : 0 < sz B)
    (hh : density G A B ≤ q^100) : density G X Y ≤ q^50 := by
  apply Count.thick hx hy (lt_of_lt_of_le (by positivity) hx')
    (lt_of_lt_of_le (by positivity) hy') hh
  have he := mul_le_mul hx' hy' (by positivity) (Count.nn _)
  have hd := pow_le_pow_of_le_one hq.le (Columns.unit hu) (by decide : 92 ≤ 100)
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ q^50),
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ sz A*sz B)]

theorem renew (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : t = cutLength q (10^20))
    (hb : Blocks W U 0) (he : SmallError G U (q^100))
    (hn : ∀ i, ¬RestrictionIn G (U i) (q^8) (sz (U i)/5)) :
    ∃ L : Fin t → Finset V, Retained U (Function.Embedding.refl _) L (q^21) ∧
      SmallError G L (q^50) ∧ Pairwise (fun i j => ∃ u v, Distinguishes G (L i) (L j) u v) := by
  let Z := denseIndex G U (q^100)
  obtain ⟨h₁,h₂,h₃⟩ := costs hq hu ht
  have hp (i) := Count.pos (hb.1 i).2.1
  have herr (i j) (hij : i ≠ j) :
      density (errGraph G Z i j) (U i) (U j) ≤ (q^50)^2 := by
    rw [← pow_mul]
    exact errors rfl hp hb.2 he hij
  choose f g P hP using fun i =>
    select hp herr (by positivity) h₁ (by positivity) (by positivity) h₂ i (hn i)
  choose L hl hl' hf using omitOther hP (by positivity)
  have hs (i) := (hl i).trans (hP i).sub
  have hw (i) := (mul_le_mul_of_nonneg_right h₃ (hp i).le).trans (hl' i)
  have hne (i) := Count.nonempty (lt_of_lt_of_le (mul_pos (by positivity) (hp i)) (hw i))
  refine ⟨L,fun i => ⟨hs i,hne i,hw i⟩,?_,fun _ _ hij => dist hP hb.2 hl hne hf hij⟩
  intro i j hij
  rcases min_le_iff.mp (he hij) with h|h
  · exact (min_le_left ..).trans (preserve hq hu (hs i) (hs j) (hw i) (hw j) (hp i) (hp j) h)
  exact (min_le_right ..).trans (preserve hq hu (hs i) (hs j) (hw i) (hw j) (hp i) (hp j) h)

end SixVertexEH.Renew
end
end

-- Source REnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Lemma 15.2. Renew the distinguishing pairs on the retained blocks. -/
theorem lem_15_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    let l := cutLength q (10 ^ 20)
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ B : Fin l → Finset (Fin n), Blocks Finset.univ B 0 → SmallError G B (q ^ 100) →
    (∃ i, RestrictionIn G (B i) (q ^ 8) (sz (B i) / 5)) ∨
    ∃ C : Fin l → Finset (Fin n), Retained B (Function.Embedding.refl _) C (q ^ 21) ∧
      SmallError G C (q ^ 50) ∧ Pairwise (fun i j => ∃ u v, Distinguishes G (C i) (C j) u v) := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro q hq hu l n G _ B hb he
  apply or_iff_not_imp_left.mpr
  intro hn
  exact Renew.renew hq hu rfl hb he (fun i h => hn ⟨i,h⟩)

end SixVertexEH
end
end

-- Source SCore.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Roots
open Marker
variable {V : Type} {G : SimpleGraph V} {A B W X Y T : Finset V}
  {a b x y : V} {q β z r p d m s δ ε : ℝ} {k n t : ℕ}

theorem core (G : SimpleGraph V) (X : Finset V) (hq : 0 < q)
    (hb : 0 < β) (hu : β ≤ 1/16)
    (hn : ¬SparsePart G X β (β*q)) :
    ∃ W ⊆ X, 0 < sz X ∧ sz X/2 ≤ sz W ∧
      ∀ a ∈ W, β^3*(q*sz X) ≤ (degIn G a W:ℝ) := by
  have hx : 0 < sz X := by
    by_contra! hh
    have he : sz X = 0 := le_antisymm hh (Count.nn _)
    exact hn ⟨∅,Finset.empty_subset _,by simp [sz] at he ⊢; simp [he],by simp [Sparse]⟩
  obtain ⟨W,hw,hd,hc⟩ := Dom.peel G X (β^3*(q*sz X))
  have hm : sz (X \ W) < 2*β*sz X := by
    by_contra! h
    have he : (cross G (X \ W) (X \ W):ℝ) ≤ sz (X \ W)/2 * (4*β^3*q*sz X) :=
      hc.trans_eq (by ring)
    obtain ⟨Y,hy,hl,hu'⟩ := Count.truncate (by positivity) he
    have hsize : β*sz X ≤ sz Y := by linarith only [h,hl]
    refine hn ⟨Y,hy.trans Finset.sdiff_subset,hsize,?_⟩
    intro v hv
    refine (Count.degMono G v hy).trans ((hu' v hv).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ β*q),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ β^2*q*sz X),
      show 0 < β^2*q*sz X by positivity]
  rw [Count.sub hw] at hm
  exact ⟨W,hw,hx,by linarith only [hm,mul_le_mul_of_nonneg_right hu hx.le,hx],hd⟩

theorem intersection (G : SimpleGraph V) (W : Finset V) (a b : V) :
    sz (trace G a W ∩ trace G b W) = (degIn G b (trace G a W):ℝ) := by
  have he : trace G a W ∩ trace G b W = trace G b (trace G a W) := by
    ext v
    simp [trace,and_assoc,and_left_comm]
  rw [he]
  rfl

theorem shared (h : ∀ v ∈ W, (degIn G v W:ℝ) ≤ d) (hd : 0 ≤ d) (ha : a ∈ W) :
    (∑ b ∈ W, sz (trace G a W ∩ trace G b W)) ≤ d^2 := by
  simp_rw [intersection]
  rw [← Count.sumDegree,Count.swap,sq]
  exact (Count.upper (fun v hv => h _ (Count.traceSub G a W hv))).trans
    (mul_le_mul_of_nonneg_right (h a ha) hd)

theorem paths (h : ∀ v ∈ W, (degIn G v W:ℝ) ≤ d) (hd : 0 ≤ d) (ha : a ∈ W) :
    (∑ b ∈ W, (cross G (trace G a W) (trace G b W):ℝ)) ≤ d^3 := by
  simp_rw [Count.sumDegree]
  rw [Finset.sum_comm]
  have he (x) (hx : x ∈ trace G a W) :
      (∑ b ∈ W, (degIn G x (trace G b W):ℝ)) ≤ d^2 := by
    have hh (b) : (degIn G x (trace G b W):ℝ) = sz (trace G x W ∩ trace G b W) := by
      rw [Finset.inter_comm,intersection]
    simp_rw [hh]
    exact shared h hd (Count.traceSub _ _ _ hx)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,pow_succ' d 2]
  exact mul_le_mul_of_nonneg_right (h a ha) (sq_nonneg _)

end SixVertexEH.Roots
end
end

-- Source SCost.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Roots
open Marker
variable {V : Type} {G : SimpleGraph V} {A B W X Y T : Finset V}
  {a b x y : V} {q β z r p d m s δ ε : ℝ} {k n t : ℕ}

def cost (G : SimpleGraph V) (W : Finset V) (r s : ℝ) (a b : V) :=
  Sample.bit G a b + sz (trace G a W ∩ trace G b W) / r +
    (cross G (trace G a W) (trace G b W):ℝ) / s

theorem costNN (G : SimpleGraph V) (W : Finset V) (hr : 0 < r) (hs : 0 < s) (a b : V) :
    0 ≤ cost G W r s a b := add_nonneg
  (add_nonneg (Sample.bitNN ..) (div_nonneg (Count.nn _) hr.le)) (by positivity)

theorem sumBound (h : ∀ v ∈ W, (degIn G v W:ℝ) ≤ d) (hd : 0 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (ha : a ∈ W) :
    (∑ b ∈ W, cost G W r s a b) ≤ d+d^2/r+d^3/s := by
  unfold cost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Sample.divide,← Sample.divide,Sample.sumBit]
  exact add_le_add (add_le_add (h a ha)
    (div_le_div_of_nonneg_right (shared h hd ha) hr.le))
    (div_le_div_of_nonneg_right (paths h hd ha) hs.le)

theorem pick (h : ∀ v ∈ W, (degIn G v W:ℝ) ≤ d) (hd : 0 ≤ d) (hw : 0 < sz W)
    (hr : 0 < r) (hs : 0 < s) (hc : (t:ℝ)^2*(d+d^2/r+d^3/s) < sz W) :
    ∃ f : Fin t → V, (∀ i, f i ∈ W) ∧
      ∀ i j, i ≠ j → ¬G.Adj (f i) (f j) ∧
        sz (trace G (f i) W ∩ trace G (f j) W) ≤ r ∧
        (cross G (trace G (f i) W) (trace G (f j) W):ℝ) ≤ s := by
  let μ := fun _ : V => 1/sz W
  have hm : mean W μ (fun _ => 1) = 1 := (Sample.avgEq W _).symm.trans (Sample.avgConst hw 1)
  have hn : ∀ a ∈ W, 0 ≤ μ a := fun _ _ => by unfold μ; positivity
  have he : both W μ (cost G W r s) ≤ (d+d^2/r+d^3/s) / sz W := by
    rw [both,← Sample.avgEq]
    apply Sample.avgBound hw
    intro a ha
    rw [← Sample.avgEq,Sample.avg]
    exact div_le_div_of_nonneg_right (sumBound h hd hr hs ha) hw.le
  have ht : t*mean W μ (fun _ => 0) + (t:ℝ)^2*both W μ (cost G W r s) < 1 := by
    rw [Sample.constMean hm,mul_zero,zero_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ?_
    rw [← mul_div_assoc,div_lt_iff₀ hw,one_mul]
    exact hc
  obtain ⟨f,hf,hf'⟩ := Marker.cheap hn hm _ _ (fun _ _ => le_rfl)
    (fun _ _ _ _ => costNN G W hr hs _ _) ht
  refine ⟨f,hf,?_⟩
  intro i j hij
  have hh : cost G W r s (f i) (f j) < 1 := (Finset.single_le_sum
    (f:=fun j => cost G W r s (f i) (f j)) (fun _ _ => costNN G W hr hs _ _)
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)).trans_lt (hf' i).2
  unfold cost at hh
  have hu := div_nonneg (Count.nn (trace G (f i) W ∩ trace G (f j) W)) hr.le
  have hv : 0 ≤ (cross G (trace G (f i) W) (trace G (f j) W):ℝ)/s := by positivity
  have ha := Sample.bitNN G (f i) (f j)
  refine ⟨?_,?_,?_⟩
  · intro hab
    simp [Sample.bit,hab] at hh
    linarith only [hu,hv,hh]
  · apply (div_le_one hr).mp
    linarith only [hh,hv,ha]
  apply (div_le_one hs).mp
  linarith only [hh,hu,ha]

end SixVertexEH.Roots
end
end

-- Source SRates.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Roots
open Marker
variable {V : Type} {G : SimpleGraph V} {A B W X Y T : Finset V}
  {a b x y : V} {q β z r p d m s δ ε : ℝ} {k n t : ℕ}

theorem beta (hq : 0 < q) (hb : β = q^((1:ℝ)/10000)) :
    q = β^10000 ∧ Real.sqrt q = β^5000 := by
  rw [hb,← Real.rpow_mul_natCast hq.le,← Real.rpow_mul_natCast hq.le,Real.sqrt_eq_rpow]
  norm_num

theorem rates (hb : 0 < β) (hu : β ≤ 1/16) (ht : t = ⌈1/β⌉₊)
    (hq : q = β^10000) :
    (t:ℝ)^2*(q+β^5000+β^2500) < 1/2 ∧
      t*β^5000 ≤ β^3/2 ∧ q ≤ β^3/2 ∧ β^7500 ≤ β^5000*(β^3/2)^2 := by
  have h₁ : β ≤ 1 := by linarith
  have h₂ : (t:ℝ) ≤ 2/β := by
    rw [ht]
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/β)).le.trans ?_
    field_simp
    linarith
  have le {i j : ℕ} (h : i < j) : β^j ≤ β^i*(1/16) := by
    refine (pow_le_pow_of_le_one hb.le h₁ (show i+1 ≤ j from h)).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hu (pow_nonneg hb.le _)
  subst q
  refine ⟨?_,?_,?_,?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg t) h₂ 2
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (by positivity)) ?_
    rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [le (by decide : 3 < 2500),le (by decide : 3 < 5000),
      le (by decide : 3 < 10000),le (by decide : 2 < 3),sq_pos_of_pos hb]
  · refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith only [le (by decide : 4 < 5000),le (by decide : 3 < 4999),
      show 0 < β^4 by positivity,show 0 < β^3 by positivity]
  · linarith only [le (by decide : 3 < 10000),show 0 < β^3 by positivity]
  linarith only [le (by decide : 5006 < 7500),show 0 < β^5006 by positivity]

theorem numbers (hb : 0 < β) (hu : β ≤ 1/16) (ht : t = ⌈1/β⌉₊)
    (hq : q = β^10000) (hm : 0 < m) :
    let D := q*m
    (t:ℝ)^2*(D+D^2/(β^5000*D)+D^3/(β^7500*D^2)) < m/2 ∧
      q^2*m ≤ β^3*D/2 ∧ t*(β^5000*D) ≤ β^3*D/2 ∧
      β^7500*D^2 ≤ Real.sqrt q * (β^3*D/2) * (β^3*D/2) := by
  intro D
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rates hb hu ht hq
  have hp : 0 < q := hq.symm ▸ (by positivity : 0 < β^10000)
  have hd : 0 < D := mul_pos hp hm
  have hs : Real.sqrt q = β^5000 := by
    rw [hq,show β^10000 = (β^5000)^2 by rw [← pow_mul],Real.sqrt_sq (by positivity)]
  refine ⟨?_,?_,?_,?_⟩
  · have ha : D^2/(β^5000*D) = β^5000*m := by
      rw [div_eq_iff (by positivity)]
      unfold D
      rw [hq]
      ring
    have hc : D^3/(β^7500*D^2) = β^2500*m := by
      rw [div_eq_iff (by positivity)]
      unfold D
      rw [hq]
      ring
    rw [ha,hc]
    unfold D
    linarith only [mul_lt_mul_of_pos_right h₁ hm]
  · unfold D
    linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hp hm).le]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hd.le]
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg D)]

end SixVertexEH.Roots
end
end

-- Source SBuild.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Roots
open Marker
variable {V : Type} {G : SimpleGraph V} {A B W X Y T : Finset V}
  {a b x y : V} {q β z r p d m s δ ε : ℝ} {k n t : ℕ}

theorem build {f : Fin t → V} (hw : W ⊆ X) (hf : ∀ i, f i ∈ W)
    (hd : 0 < d) (hr : 0 ≤ r) (hp : 0 ≤ p) (ht : t*r ≤ d/2) (hs : s ≤ p*(d/2)*(d/2))
    (hc : ∀ i j, i ≠ j → ¬G.Adj (f i) (f j) ∧
      sz (trace G (f i) W ∩ trace G (f j) W) ≤ r ∧
      (cross G (trace G (f i) W) (trace G (f j) W):ℝ) ≤ s)
    (hl : ∀ v ∈ W, d ≤ (degIn G v W:ℝ)) :
    ∃ B : Fin t → Finset V, Blocks X B (d/2) ∧
      Pairwise (fun i j => (∃ u v, Distinguishes G (B i) (B j) u v) ∧
        density G (B i) (B j) ≤ p) := by
  let U := fun i => trace G (f i) W
  have hh (i) (j) (hij : i ≠ j) : sz (U i ∩ U j) ≤ r := (hc i j hij).2.1
  choose B hb hb' hn using fun i => Renew.remove (U i) i (fun j => U i ∩ U j) (hh i) hr
  have hs' (i) : d/2 ≤ sz (B i) := by
    have h₁ : d ≤ sz (U i) := hl (f i) (hf i)
    linarith only [ht,hb' i,h₁]
  have h₀ (i) := (half_pos hd).trans_le (hs' i)
  have hbw (i) := (hb i).trans (Count.traceSub ..)
  have hd' {i j} (hij : i ≠ j) : Disjoint (B i) (B j) :=
    Finset.disjoint_left.mpr fun x hx hy =>
      hn i j hij x hx (Finset.mem_inter.mpr ⟨hb i hx,hb j hy⟩)
  have hyes (i) : Full G (f i) (B i) := fun _ hx => (Finset.mem_filter.mp (hb i hx)).2
  have hno {i j} (hij : i ≠ j) : EmptyTo G (f i) (B j) := fun x hx he =>
    hn j i hij.symm x hx (Finset.mem_inter.mpr ⟨hb j hx,Finset.mem_filter.mpr ⟨hbw j hx,he⟩⟩)
  have hout (i j) : f i ∉ B j := by
    intro hx
    have he := hyes j _ hx
    exact (hc j i (fun h => he.ne (congrArg f h))).1 he
  have hi : Function.Injective f := by
    intro i j he
    by_contra hij
    obtain ⟨a,ha⟩ := Count.nonempty (h₀ j)
    exact hno hij a ha (he.symm ▸ hyes j _ ha)
  refine ⟨B,⟨fun i => ⟨(hbw i).trans hw,Count.nonempty (h₀ i),hs' i⟩,fun _ _ h => hd' h⟩,?_⟩
  intro i j hij
  refine ⟨⟨f i,f j,Count.nonempty (h₀ i),Count.nonempty (h₀ j),hd' hij,hi.ne hij,
    hout i i,hout i j,hout j i,hout j j,hyes i,hno hij,hyes j,hno hij.symm⟩,?_⟩
  rw [Count.densityIff (h₀ i) (h₀ j)]
  refine (Count.shrink G (hb i) (hb j)).trans ((hc i j hij).2.2.trans (hs.trans ?_))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hs' i) (hs' j) (half_pos hd).le (h₀ i).le) hp

end SixVertexEH.Roots
end
end

-- Source SEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Roots
open Marker
variable {V : Type} {G : SimpleGraph V} {A B W X Y T : Finset V}
  {a b x y : V} {q β z r p d m s δ ε : ℝ} {k n t : ℕ}

theorem initiate (hq : 0 < q) (hb : β = q^((1:ℝ)/10000)) (hu : β ≤ 1/16)
    (ht : t = ⌈1/β⌉₊) (h : Sparse G q X) :
    SparsePart G X β (β*q) ∨
    ∃ B : Fin t → Finset V, Blocks X B (q^2*sz X) ∧
      Pairwise (fun i j => (∃ u v, Distinguishes G (B i) (B j) u v) ∧
        density G (B i) (B j) ≤ Real.sqrt q) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hb' : 0 < β := by rw [hb]; positivity
  obtain ⟨W,hw,hx,hw',hl⟩ := core G X hq hb' hu hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := numbers hb' hu ht (beta hq hb).1 hx
  have hh (a) (ha : a ∈ W) : (degIn G a W:ℝ) ≤ q*sz X :=
    (Count.degMono G a hw).trans (h a (hw ha))
  obtain ⟨f,hf,hc⟩ := pick hh (by positivity) ((half_pos hx).trans_le hw')
    (by positivity) (by positivity) (h₁.trans_le hw')
  obtain ⟨B,hB,hh'⟩ := build hw hf (by positivity) (by positivity) (by positivity) h₃ h₄ hc hl
  exact ⟨B,Columns.relax hB (Finset.Subset.refl _) h₂,hh'⟩

theorem betaSmall (hq : 0 < q) (hu : q ≤ ((1:ℝ)/16)^10000) :
    q^((1:ℝ)/10000) ≤ 1/16 := by
  refine (Real.rpow_le_rpow hq.le hu (by norm_num : (0:ℝ) ≤ 1/10000)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/16),
    show ↑(10000:ℕ) * ((1:ℝ)/10000) = 1 by norm_num,Real.rpow_one]

end SixVertexEH.Roots
namespace SixVertexEH

/-- Lemma 15.3. Initialization from a sparse graph. -/
theorem lem_15_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x ≤ c →
    let β := x ^ ((1 : ℝ) / 10000)
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)), Sparse F x Finset.univ →
    SparsePart F Finset.univ β (β * x) ∨
    ∃ B : Fin ⌈1 / β⌉₊ → Finset (Fin n), Blocks Finset.univ B (x ^ 2 * n) ∧
      Pairwise (fun i j => (∃ u v, Distinguishes F (B i) (B j) u v) ∧
        density F (B i) (B j) ≤ Real.sqrt x) := by
  refine ⟨((1:ℝ)/16)^10000,by positivity,?_⟩
  intro q hq hu β n G h
  have hh := Roots.initiate hq (show β = q^((1:ℝ)/10000) from rfl)
    (Roots.betaSmall hq hu) rfl h
  rw [Count.univ,Fintype.card_fin] at hh
  exact hh

end SixVertexEH
end
end

-- Source EBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

def exponent (s : ℕ) := 10^20*(10*s+10)

def Final (G : SimpleGraph V) (W : Finset V) (x : ℝ) (s : ℕ) :=
  ∃ (t : ℕ) (U : Fin t → Finset V), 2 ≤ t ∧ (t:ℝ) ≤ 1/x ∧
    Blocks W U (sz W/(t:ℝ)^(exponent s)) ∧ SmallError G U x

def Current (G : SimpleGraph V) (W : Finset V) (s : ℕ) (z : ℝ) :=
  RestrictionIn G W z (z^s*sz W)

def Exit (G : SimpleGraph V) (W : Finset V) (x : ℝ) (s : ℕ) (z : ℝ) :=
  Final G W x s ∨ ∃ y, x^9 ≤ y ∧ y ≤ z/2 ∧ Current G W s y

def Active (G : SimpleGraph V) (W : Finset V) (s : ℕ) (q : ℝ) :=
  ∃ S ⊆ W, q^(3*s)*sz W ≤ sz S ∧ Prize G S q

def Allowed (x q : ℝ) (t : ℕ) :=
  2 ≤ t ∧ (t:ℝ) ≤ 1/x ∧ q^(-(1:ℝ)/10^20) ≤ t

def Eligible (G : SimpleGraph V) (p x : ℝ) :=
  ∀ F, (F = G ∨ F = Gᶜ) → ∀ A B u v, Distinguishes F A B u v →
    density F A B ≤ p → Result F A B p x

def Offered (G : SimpleGraph V) (U : Fin t → Finset V) (p : ℝ) :=
  ∀ i j, i ≠ j → ∃ F, (F = G ∨ F = Gᶜ) ∧ density F (U i) (U j) ≤ p ∧
    ∃ u v, Distinguishes F (U i) (U j) u v

def Found (G : SimpleGraph V) (W : Finset V) (x p w : ℝ) :=
  ∃ q, x/4 ≤ q ∧ q ≤ p ∧ ∃ S ⊆ W, w ≤ sz S ∧ Prize G S q

theorem restrictionFlip (hh : RestrictionIn Gᶜ X x w) : RestrictionIn G X x w := by
  obtain ⟨Y,hy,hw,h⟩ := hh
  unfold Restricted at h
  rw [compl_compl] at h
  exact ⟨Y,hy,hw,h.symm⟩

theorem restrictTurn (hh : RestrictionIn F X x w) (hf : F = G ∨ F = Gᶜ) :
    RestrictionIn G X x w := by
  rcases hf with rfl|rfl
  · exact hh
  exact restrictionFlip hh

theorem turn (h : Prize F X q) (hf : F = G ∨ F = Gᶜ) : Prize G X q := by
  rcases h with ⟨k,hk,U,hu,he⟩|hh
  · refine Or.inl ⟨k,hk,U,hu,?_⟩
    rcases hf with rfl|rfl
    · exact he
    simpa using Columns.flip he le_rfl
  exact Or.inr (restrictTurn hh hf)

/-- A parameter bounded below cannot decrease by a factor of two indefinitely. -/
theorem contract {P : ℝ → Prop} {Q : Prop} (hd : 0 < d) (hz : d ≤ z) (hp : P z)
    (step : ∀ y, d ≤ y → y ≤ z → P y → Q ∨ ∃ v, d ≤ v ∧ v ≤ y/2 ∧ P v) : Q := by
  by_contra hn
  have hh (i : ℕ) : ∃ y, d ≤ y ∧ y ≤ (1/2:ℝ)^i*z ∧ P y := by
    induction i with
    | zero => exact ⟨z,hz,by simp,hp⟩
    | succ i ih =>
      obtain ⟨y,hy,hy',hh⟩ := ih
      have hu := hy'.trans (mul_le_of_le_one_left (hd.trans_le hz).le
        (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
      obtain ⟨v,hv,hv',hp⟩ := (step y hy hu hh).resolve_left hn
      exact ⟨v,hv,by rw [pow_succ]; linarith only [hv',hy'],hp⟩
  have hz' := hd.trans_le hz
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (div_pos hd hz') (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨y,hy,hy',_⟩ := hh i
  exact ((lt_div_iff₀ hz').mp hi).not_ge (hy.trans hy')

end SixVertexEH.Iterate
end
end

-- Source ECut.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

def TestPair (G : SimpleGraph V) (x : ℝ) (A B X Y : Finset V) :=
  ∃ F, (F = G ∨ F = Gᶜ) ∧ (cross F X Y:ℝ) ≤ x * sz A * sz B / 4

theorem shrink (hb : Blocks W U w) (hp : 0 < p) (ho : Offered G U p)
    (hc : Eligible G p x) (hn : ¬Found G W x p w) :
    let d := 3*p^((1:ℝ)/8)
    ∃ P : Fin t → Finset V, (∀ i, P i ⊆ U i ∧ sz (U i) ≤ sz (P i) + t*(d*sz (U i))) ∧
      ∀ i j, i ≠ j → TestPair G x (U i) (U j) (P i) (P j) := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  apply ExactPairs.sync U (fun i => d*sz (U i)) (fun i j => TestPair G x (U i) (U j))
    (fun _ => mul_nonneg hd.le (Count.nn _))
  intro i j hij
  obtain ⟨F,hf,he,u,v,huv⟩ := ho i j hij.ne
  rcases hc F hf _ _ u v huv he with ⟨X,Y,⟨hx,hy,hx',hy'⟩,hh⟩|⟨q,hq,hq',S,hs,hp⟩
  · rw [Count.sub hx] at hx'
    rw [Count.sub hy] at hy'
    refine ⟨X,hx,Y,hy,by unfold d; linarith only [hx'],by unfold d; linarith only [hy'],?_⟩
    intro A ha B hb
    have ht := (Count.shrink F ha hb).trans hh
    exact ⟨⟨F,hf,ht⟩,⟨F,hf,by rw [Count.swap]; linarith only [ht]⟩⟩
  exfalso
  have hm : S ⊆ W ∧ w ≤ sz S := by
    rcases hs with rfl|rfl
    · exact ⟨(hb.1 i).1,(hb.1 i).2.2⟩
    exact ⟨(hb.1 j).1,(hb.1 j).2.2⟩
  exact hn ⟨q,hq,hq',S,hm.1,hm.2,turn hp hf⟩

theorem useCuts (hb : Blocks W U w) (hp : 0 < p) (hx : 0 < x) (ho : Offered G U p)
    (hc : Eligible G p x) (ht : t*(3*p^((1:ℝ)/8)) ≤ 1/2) :
    (∃ P : Fin t → Finset V, Blocks W P (w/2) ∧ SmallError G P x) ∨ Found G W x p w := by
  by_cases hn : Found G W x p w
  · exact Or.inr hn
  obtain ⟨P,hp,he⟩ := shrink hb hp ho hc hn
  have hw (i) : sz (U i)/2 ≤ sz (P i) := by
    linarith only [(hp i).2,mul_le_mul_of_nonneg_right ht (Count.nn (U i))]
  have h₀ (i) := (half_pos (Count.pos (hb.1 i).2.1)).trans_le (hw i)
  refine Or.inl ⟨P,⟨fun i => ⟨(hp i).1.trans (hb.1 i).1,Count.nonempty (h₀ i),?_⟩,
    fun i j h => Disjoint.mono (hp i).1 (hp j).1 (hb.2 h)⟩,?_⟩
  · linarith only [hw i,(hb.1 i).2.2]
  intro i j hij
  obtain ⟨F,hf,hh⟩ := he i j hij
  have hF : density F (P i) (P j) ≤ x := by
    rw [Count.densityIff (h₀ i) (h₀ j)]
    linarith only [hh,mul_le_mul_of_nonneg_left (mul_le_mul (hw i) (hw j)
      (div_nonneg (Count.nn _) (by norm_num)) (h₀ i).le) hx.le]
  rcases hf with rfl|rfl
  · exact (min_le_left _ _).trans hF
  exact (min_le_right _ _).trans hF

end SixVertexEH.Iterate
end
end

-- Source ELength.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem allow (hx : 0 < x) (hx' : x ≤ Cut.cap)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (hl : x^3 ≤ q)
    (h₂ : 2 ≤ q^(-(1:ℝ)/10^20)) (hr : 1/10^20 ≤ r) (hr' : r ≤ 1/16)
    (ht : t = ⌈q^(-r)⌉₊) : Allowed x q t := by
  have hr₀ : 0 ≤ r := by linarith
  have hlo : q^(-(1:ℝ)/10^20) ≤ (t:ℝ) := by
    rw [ht]
    exact (Real.rpow_le_rpow_of_exponent_ge hq (unit hu)
      (by linarith : -r ≤ -(1:ℝ)/10^20)).trans (Nat.le_ceil _)
  refine ⟨by exact_mod_cast h₂.trans hlo,?_,hlo⟩
  rw [ht]
  refine (Marker.cutUpper hq hu hr₀).trans ?_
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x^3) hl (neg_nonpos.mpr hr₀)
  rw [← Real.rpow_natCast_mul hx.le] at hh
  rw [le_div_iff₀ hx]
  have hs := mul_le_mul_of_nonneg_right hh hx.le
  rw [← Real.rpow_add_one hx.ne'] at hs
  have hc : q^(-r)*x ≤ 1/16 := hs.trans (Cut.tiny hx hx' (by norm_num; linarith))
  linarith only [hc]

theorem cheap (hq : 0 < q) (hu : q ≤ Cut.cap) (hr : 0 ≤ r)
    (hd : (1:ℝ)/160 ≤ d*(1/8)-r) (ht : t = ⌈q^(-r)⌉₊) :
    t*(3*(q^d)^((1:ℝ)/8)) ≤ 1/2 := by
  rw [ht,← Real.rpow_mul hq.le]
  have hh := mul_le_mul_of_nonneg_right (Marker.cutUpper hq hu hr)
    (show 0 ≤ q^(d*((1:ℝ)/8)) by positivity)
  rw [mul_assoc,← Real.rpow_add hq] at hh
  linarith only [hh,Cut.tiny hq hu (by linarith only [hd] : (1:ℝ)/160 ≤ -r+d*(1/8))]

theorem yieldFinal (hq : 0 < q) (ht : Allowed x q t)
    (hb : Blocks W U w) (he : SmallError G U x) (hw : q^(10*s+10)*sz W ≤ w) :
    Final G W x s := by
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr (by have := ht.1; omega)
  have hh := pow_le_pow_left₀ (by positivity) ht.2.2 (exponent s)
  rw [← Real.rpow_mul_natCast hq.le,exponent,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,show -(1:ℝ)/10^20 * (10^20 * ↑(10*s+10:ℕ)) = -↑(10*s+10:ℕ) by ring,
    Real.rpow_neg hq.le,Real.rpow_natCast] at hh
  have he' : 1/(t:ℝ)^(exponent s) ≤ q^(10*s+10) := by
    rw [one_div]
    exact (inv_anti₀ (by positivity) hh).trans_eq (inv_inv _)
  refine ⟨t,U,ht.1,ht.2.1,relax hb (Finset.Subset.refl _) (le_trans ?_ hw),he⟩
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right he' (Count.nn W)

end SixVertexEH.Iterate
end
end

-- Source ESize.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem weaker (hq : 0 < q) (hu : q ≤ Cut.cap) (W : Finset V) (hk : k ≤ n) :
    q^n*sz W ≤ q^k*sz W :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le (unit hu) hk) (Count.nn _)

theorem times (hq : 0 < q) (hu : q ≤ Cut.cap) (hw : q^k*sz W ≤ w) (hn : n+k ≤ b) :
    q^b*sz W ≤ q^n*w := by
  refine le_trans (weaker hq hu W (show n+k ≤ b from hn)) ?_
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem less (hq : 0 < q) (hu : q ≤ Cut.cap) (hw : q^k*sz W ≤ w) (hn : k < n) :
    q^n*sz W ≤ w/5 := by
  linarith only [hw,mul_le_mul_of_nonneg_right (Probe.smaller hq hu hn) (Count.nn W),
    mul_nonneg (pow_nonneg hq.le k) (Count.nn W)]

theorem reduced (hz : 0 < z) (hu : z ≤ Cut.cap) (hw : z^n*sz W ≤ w)
    (hq : 0 < q) (hh : q ≤ z^k) (he : n ≤ k*b) : q^b*sz W ≤ w := by
  have hm := pow_le_pow_left₀ hq.le hh b
  rw [← pow_mul] at hm
  exact (mul_le_mul_of_nonneg_right hm (Count.nn _)).trans ((weaker hz hu W he).trans hw)

theorem longEnough (hq : 0 < q) (hu : q ≤ Cut.cap) (hw : q^k*sz W ≤ w)
    (hn : k < 10*s+10) : q^(10*s+10)*sz W ≤ w/2 := by
  have he := less hq hu hw hn
  linarith only [he,mul_nonneg (pow_nonneg hq.le (10*s+10)) (Count.nn W)]

theorem floorRate (hx : 0 < x) (hu : x ≤ Cut.cap) (hq : x/4 ≤ q) :
    x^3 ≤ q ∧ x^9 ≤ q^8 := by
  have hx' : x ≤ 1/4^8 := hu.trans (by
    unfold Cut.cap
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 4 ≤ 160)).trans ?_
    norm_num)
  have he := Probe.smaller hx hu (by decide : 1 < 3)
  refine ⟨by linarith only [he,hx,hq],?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hq 8)
  rw [div_pow,pow_succ x 8]
  linarith only [mul_le_mul_of_nonneg_left hx' (pow_nonneg hx.le 8)]

theorem update (hx : 0 < x) (hx' : x ≤ Cut.cap) (hz : 0 < z) (_hu : z ≤ Cut.cap)
    (hs : 10^12 ≤ s) (hq : x/4 ≤ q) (hh : q ≤ Real.sqrt z) (hq' : q ≤ Cut.cap)
    (h : RestrictionIn G W (q^8) (q^(4*s)*sz W/5)) : Exit G W x s z := by
  have hp : 0 < q := by linarith
  have h₂ := pow_le_pow_left₀ hp.le hh 2
  rw [Real.sq_sqrt hz.le] at h₂
  have hl : q^8 ≤ z/2 := by
    linarith only [h₂,Probe.smaller hp hq' (by decide : 2 < 8),hz]
  obtain ⟨S,hS,hw,hr⟩ := h
  refine Or.inr ⟨q^8,(floorRate hx hx' hq).2,hl,S,hS,?_,hr⟩
  rw [← pow_mul]
  exact (less (W:=W) (k:=4*s) hp hq' le_rfl (by omega)).trans hw

end SixVertexEH.Iterate
end
end

-- Source EBlock.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem offered (he : SmallError G U p)
    (hd : Pairwise (fun i j => ∃ u v, Distinguishes G (U i) (U j) u v)) : Offered G U p := by
  intro i j hij
  obtain ⟨u,v,h⟩ := hd hij
  rcases min_le_iff.mp (he hij) with hh|hh
  · exact ⟨G,Or.inl rfl,hh,u,v,h⟩
  exact ⟨Gᶜ,Or.inr rfl,hh,v,u,Renew.other h⟩

theorem shorten (ht : t = cutLength q (10^20)) (hS : S ⊆ W)
    (hh : ErrorIn G S (q^(-(1:ℝ)/10^20)) (q^(10^12:ℕ)) (q^100)) :
    ∃ U : Fin t → Finset V, Blocks W U (q^(10^12:ℕ)*sz S) ∧ SmallError G U (q^100) := by
  obtain ⟨k,hk,U,hu,he⟩ := hh
  have hl : t ≤ k := by rw [ht]; exact Nat.ceil_le.mpr hk
  let ι := Fin.castLEEmb hl
  exact ⟨U ∘ ι,⟨fun i => ⟨(hu.1 _).1.trans hS,(hu.1 _).2⟩,
    fun _ _ h => hu.2 (ι.injective.ne h)⟩,fun _ _ h => he (ι.injective.ne h)⟩

theorem alt (hq : 0 < q) (hu : q ≤ Cut.cap) (hs : 10^12 ≤ s)
    (ht : t = cutLength q (10^20)) (ha : Active G W s q) :
    RestrictionIn G W (q^8) (q^(4*s)*sz W/5) ∨
      ∃ U : Fin t → Finset V, Blocks W U (q^(5*s)*sz W) ∧ Offered G U (q^50) := by
  obtain ⟨S,hS,hw,hh⟩ := ha
  have hw' : q^(4*s)*sz W ≤ q^(10^12:ℕ)*sz S := times hq hu hw (by omega)
  have hn := mul_nonneg (pow_nonneg hq.le (4*s)) (Count.nn W)
  rcases hh with hh|⟨X,hx,hx',he⟩
  · obtain ⟨U,hU,hU'⟩ := shorten ht hS hh
    by_cases hr : ∃ i, RestrictionIn G (U i) (q^8) (sz (U i)/5)
    · obtain ⟨i,X,hx,hx',he⟩ := hr
      exact Or.inl ⟨X,hx.trans (hU.1 i).1,by linarith only [hw',hx',(hU.1 i).2.2],he⟩
    push Not at hr
    obtain ⟨P,hp,he,hd⟩ := Renew.renew hq hu ht (relax hU (Finset.Subset.refl W)
      (mul_nonneg (pow_nonneg hq.le _) (Count.nn S) : 0 ≤ q^(10^12:ℕ)*sz S)) hU' hr
    right
    have hp' (i) : P i ⊆ U i ∧ (P i).Nonempty ∧ q^21*sz (U i) ≤ sz (P i) := hp i
    refine ⟨P,⟨fun i => ⟨(hp' i).1.trans (hU.1 i).1,(hp' i).2.1,?_⟩,
      fun i j h => Disjoint.mono (hp' i).1 (hp' j).1 (hU.2 h)⟩,offered he hd⟩
    exact le_trans (times hq hu (hw'.trans (hU.1 i).2.2) (by omega)) (hp' i).2.2
  left
  refine ⟨X,hx.trans hS,by linarith only [hn,hw',hx'],?_⟩
  have hs' {F : SimpleGraph V} (hs : Sparse F (q^100) X) : Sparse F (q^8) X :=
    fun v hv => (hs v hv).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq.le (unit hu) (by decide)) (Count.nn X))
  exact he.imp hs' hs'

end SixVertexEH.Iterate
end
end

-- Source EInner.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

structure Plan (G : SimpleGraph V) (x z : ℝ) (s : ℕ) : Prop where
  pos : 0 < x
  small : x ≤ Cut.cap
  scale : 10^12 ≤ s
  zpos : 0 < z
  zsmall : z ≤ Cut.cap
  ceiling : Real.sqrt z ≤ Cut.cap
  long : ∀ q, 0 < q → q ≤ Real.sqrt z → 2 ≤ q^(-(1:ℝ)/10^20)
  cut : ∀ p, 0 < p → p ≤ Real.sqrt z → Eligible G p x

theorem inner (h : Plan G x z s) (hlo : x/4 ≤ q) (hhi : q ≤ Real.sqrt z)
    (ha : Active G W s q) : Exit G W x s z := by
  refine contract (P:=Active G W s) (by have := h.pos; positivity : 0 < x/4) hlo ha ?_
  intro y hy hy' hh
  have hp : 0 < y := by linarith only [h.pos,hy]
  have hu := (hy'.trans hhi).trans h.ceiling
  let t := cutLength y (10^20)
  have ht : t = ⌈y^(-(1/(10^20):ℝ))⌉₊ := by unfold t cutLength; rw [neg_div]
  rcases alt hp hu h.scale (show t = cutLength y (10^20) from rfl) hh with hr|⟨U,hU,ho⟩
  · exact Or.inl (update h.pos h.small h.zpos h.zsmall h.scale hy (hy'.trans hhi) hu hr)
  have he : y^50 ≤ y/2 := by
    linarith only [hp,Probe.smaller hp hu (by decide : 1 < 50)]
  have hc := h.cut (y^50) (by positivity) (le_trans (by linarith only [he,hp]) (hy'.trans hhi))
  have hb : t*(3*(y^50)^((1:ℝ)/8)) ≤ 1/2 := by
    rw [← Real.rpow_natCast y 50]
    exact Iterate.cheap hp hu (by norm_num) (by norm_num) ht
  rcases useCuts hU (by positivity) h.pos ho hc hb with ⟨P,hP,hP'⟩|⟨v,hv,hv',S,hS,hs,hpr⟩
  · have hl := allow h.pos h.small hp hu (floorRate h.pos h.small hy).1 (h.long y hp (hy'.trans hhi))
      (by norm_num) (by norm_num) ht
    exact Or.inl (Or.inl (yieldFinal hp hl hP hP'
      (longEnough (W:=W) (k:=5*s) hp hu le_rfl (by omega))))
  have hv₀ : 0 < v := by linarith only [h.pos,hv]
  exact Or.inr ⟨v,hv,hv'.trans he,S,hS,reduced hp hu hs hv₀ hv' (by omega),hpr⟩

end SixVertexEH.Iterate
end
end

-- Source EOuter.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem rootBlocks (h : Plan G x z s) (hz : x^3 < z)
    (hS : S ⊆ W) (hw : z^s*sz W ≤ sz S)
    (hf : F = G ∨ F = Gᶜ) (ht : t = ⌈1/z^((1:ℝ)/10000)⌉₊)
    (hb : Blocks S U (z^2*sz S))
    (he : Pairwise (fun i j => (∃ u v, Distinguishes F (U i) (U j) u v) ∧
        density F (U i) (U j) ≤ Real.sqrt z)) : Exit G W x s z := by
  have hp := h.zpos
  have hu := h.zsmall
  have ht' : t = ⌈z^(-(1/10000:ℝ))⌉₊ := by rw [ht,Real.rpow_neg hp.le,one_div (z^_)]
  have ht₀ : t*(3*(Real.sqrt z)^((1:ℝ)/8)) ≤ 1/2 := by
    rw [Real.sqrt_eq_rpow]
    exact Iterate.cheap hp hu (by norm_num) (by norm_num) ht'
  have ho : Offered G U (Real.sqrt z) := fun _ _ hij => ⟨F,hf,(he hij).2,(he hij).1⟩
  have hc := h.cut _ (Real.sqrt_pos.mpr hp) le_rfl
  have hwidth : z^(s+2)*sz W ≤ z^2*sz S := times hp hu hw (by omega)
  rcases useCuts (relax hb hS hwidth) (Real.sqrt_pos.mpr hp) h.pos ho hc ht₀
    with ⟨P,hP,hP'⟩|⟨q,hq,hq',X,hX,hX',hpr⟩
  · have hm : z ≤ Real.sqrt z := Real.le_sqrt_of_sq_le
      (by nlinarith only [mul_le_mul_of_nonneg_left (unit hu) hp.le])
    have hl := allow h.pos h.small hp hu hz.le (h.long z hp hm) (by norm_num) (by norm_num) ht'
    exact Or.inl (yieldFinal hp hl hP hP'
      (longEnough (W:=W) (k:=s+2) hp hu le_rfl (by omega)))
  have hq₀ : 0 < q := by linarith only [h.pos,hq]
  have h₁ := pow_le_pow_left₀ hq₀.le hq' 2
  rw [Real.sq_sqrt hp.le] at h₁
  have h₂ : q^(3*s)*sz W ≤ z^(s+2)*sz W := by
    have h₃ := pow_le_pow_left₀ (sq_nonneg q) h₁ (s+2)
    rw [← pow_mul] at h₃
    refine le_trans (weaker hq₀ (hq'.trans h.ceiling) W ?_) (mul_le_mul_of_nonneg_right h₃ (Count.nn W))
    have := h.scale
    omega
  exact inner h hq hq' ⟨X,hX,h₂.trans hX',hpr⟩

theorem outer (h : Plan G x z s) (hz : x^3 < z) (hu : z ≤ ((1:ℝ)/16)^10000)
    (ha : Current G W s z) : Exit G W x s z := by
  obtain ⟨S,hS,hw,hs⟩ := ha
  obtain ⟨F,hf,hs'⟩ : ∃ F, (F = G ∨ F = Gᶜ) ∧ Sparse F z S := by
    rcases hs with hs|hs
    · exact ⟨G,Or.inl rfl,hs⟩
    exact ⟨Gᶜ,Or.inr rfl,hs⟩
  let β := z^((1:ℝ)/10000)
  have hp := h.zpos
  have hb := Roots.betaSmall hp hu
  have hb₀ : 0 < β := Real.rpow_pos_of_pos hp _
  rcases Roots.initiate hp (show β = _ from rfl) hb rfl hs' with ⟨Y,hy,hy',hh⟩|⟨U,hU,he⟩
  · have h₁ : β ≤ 1/16 := hb
    have h₂ : z ≤ β := by
      unfold β
      simpa using Real.rpow_le_rpow_of_exponent_ge hp (unit h.zsmall)
        (by norm_num : (1:ℝ)/10000 ≤ 1)
    refine Or.inr ⟨β*z,?_,by linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,hp],
      Y,hy.trans hS,?_,?_⟩
    · have h₃ := mul_le_mul (hz.le.trans h₂) hz.le (pow_nonneg h.pos.le _) hb₀.le
      rw [← pow_add] at h₃
      exact le_trans (pow_le_pow_of_le_one h.pos.le (unit h.small) (by decide)) h₃
    · have hs := h.scale
      have hle : β^s ≤ β := pow_le_of_le_one hb₀.le (by linarith) (by omega)
      rw [mul_pow,mul_assoc]
      exact (mul_le_mul hle hw (mul_nonneg (pow_nonneg hp.le s) (Count.nn _)) hb₀.le).trans hy'
    rcases hf with rfl|rfl
    · exact Or.inl hh
    exact Or.inr hh
  exact rootBlocks h hz hS hw hf rfl hU he

end SixVertexEH.Iterate
end
end

-- Source EDivide.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem pack (hn : 0 < n) (ht : t*n ≤ S.card) :
    ∃ U : Fin t → Finset V, Blocks S U n := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show
    Fintype.card (Fin t × Fin n) ≤ Fintype.card S by simpa using ht)
  let e (i : Fin t) : Fin n ↪ V :=
    ⟨fun j => (f (i,j)).val,fun j k he => (Prod.mk.inj (f.injective (Subtype.ext he))).2⟩
  let U := fun i => Finset.univ.map (e i)
  have he (i) : sz (U i) = n := by simp [sz,U]
  refine ⟨U,⟨fun i => ⟨?_,Count.nonempty (by rw [he]; positivity),(he i).ge⟩,?_⟩⟩
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact (f (i,j)).property
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,_,he⟩ := Finset.mem_map.mp hj
  exact hij (Prod.mk.inj (f.injective (Subtype.ext he.symm))).1

theorem divide (hx : 0 < x) (ht : (t:ℝ) ≤ 1/x) (hs : 2 ≤ x*sz S) :
    ∃ U : Fin t → Finset V, Blocks S U (x*sz S/2) := by
  let n := ⌈x*sz S/2⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have he : (n:ℝ) ≤ x*sz S := by
    have hl : (n:ℝ) < x*sz S/2+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hc : (t:ℝ)*n ≤ sz S :=
    (mul_le_mul ht he (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hk : t*n ≤ S.card := by unfold sz at hc; exact_mod_cast hc
  obtain ⟨U,hu⟩ := pack hn hk
  exact ⟨U,relax hu (Finset.Subset.refl _) (Nat.le_ceil _)⟩

theorem low (hx : 0 < x) (hu : x ≤ Cut.cap) (hz : z ≤ x^3)
    (hs : Sparse G z S) (hb : Blocks S U (x*sz S/2)) :
    SmallError G U x := by
  intro i j _
  apply (min_le_left ..).trans
  rw [Count.densityIff (Count.pos (hb.1 i).2.1) (Count.pos (hb.1 j).2.1)]
  have hd (v) (hv : v ∈ U i) : (degIn G v (U j):ℝ) ≤ z*sz S :=
    (Count.degMono G v (hb.1 j).1).trans (hs v ((hb.1 i).1 hv))
  refine (Count.upper hd).trans ?_
  have h₁ : x^3 ≤ x^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right (hu.trans Cut.capSmall) (sq_nonneg x),sq_nonneg x]
  have h₂ : z*sz S ≤ x*sz (U j) := by
    linarith only [mul_le_mul_of_nonneg_right (hz.trans h₁) (Count.nn S),
      mul_le_mul_of_nonneg_left (hb.1 j).2.2 hx.le]
  linarith only [mul_le_mul_of_nonneg_left h₂ (Count.nn (U i))]

end SixVertexEH.Iterate
end
end

-- Source EFinish.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem floorLength (hx : 0 < x) (hu : x ≤ Cut.cap)
    (h₂ : 2 ≤ x^(-(1:ℝ)/10^20)) : Allowed x x ⌊1/x⌋₊ := by
  have hh : (x^(-(1:ℝ)/10^20)+1)*x ≤ 1 := by
    rw [add_mul,one_mul,← Real.rpow_add_one hx.ne']
    linarith only [Cut.tiny hx hu (by norm_num : (1:ℝ)/160 ≤ -1/10^20+1),hu.trans Cut.capSmall]
  have hl := (le_div_iff₀ hx).mpr hh
  have ht : x^(-(1:ℝ)/10^20) ≤ (⌊1/x⌋₊:ℝ) :=
    by linarith only [hl,Nat.lt_floor_add_one (1/x)]
  exact ⟨by exact_mod_cast h₂.trans ht,Nat.floor_le (by positivity),ht⟩

theorem generous (s : ℕ) : 9*s+2 ≤ exponent s ∧ 40 ≤ exponent s := by
  unfold exponent
  omega

theorem finish (hx : 0 < x) (hu : x ≤ Cut.cap) (h₂ : 2 ≤ x^(-(1:ℝ)/10^20))
    (hz : x^9 ≤ z) (hz' : z ≤ x^3) (hn : x^(-(exponent s:ℝ)) ≤ sz W)
    (hc : Current G W s z) : Final G W x s := by
  obtain ⟨S,hS,hw,hr⟩ := hc
  have he : x^(9*s)*sz W ≤ sz S := by
    rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz s) (Count.nn W)).trans hw
  have hl : x^(9*s+1)*sz W ≤ x*sz S := by simpa only [pow_one] using times hx hu he (by omega : 1+9*s ≤ 9*s+1)
  have hm : 1 ≤ x^(9*s+2)*sz W := by
    rw [Real.rpow_neg hx.le,Real.rpow_natCast,← one_div,div_le_iff₀ (by positivity),mul_comm] at hn
    exact hn.trans (weaker hx hu W (generous s).1)
  have hs : 2 ≤ x*sz S := by
    have hh := less (W:=W) (k:=9*s+1) hx hu hl (by omega : 9*s+1 < 9*s+2)
    linarith only [hh,hm]
  have ht := floorLength hx hu h₂
  obtain ⟨U,hU⟩ := divide hx ht.2.1 hs
  have he' : SmallError G U x := by
    rcases hr with hf|hf
    · exact low hx hu hz' hf hU
    have hh := Columns.flip (low hx hu hz' hf hU) le_rfl
    rwa [compl_compl] at hh
  exact yieldFinal hx ht (relax hU hS le_rfl) he'
    (longEnough hx hu hl (by omega : 9*s+1 < 10*s+10))

end SixVertexEH.Iterate
end
end

-- Source ERun.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Iterate
open BothCuts Columns
variable {V : Type} {G J F : SimpleGraph V} {A B X Y W S : Finset V}
  {u v : V} {x y z p q r w d m c β : ℝ} {n k t s b : ℕ}
  {U P : Fin t → Finset V}

theorem run (hx : 0 < x) (hu : x ≤ Cut.cap) (hz : x ≤ z) (hz' : z ≤ Cut.cap)
    (hb : z ≤ ((1:ℝ)/16)^10000) (hs : 10^12 ≤ s) (hr : Real.sqrt z ≤ Cut.cap)
    (hl : ∀ q, 0 < q → q ≤ Real.sqrt z → 2 ≤ q^(-(1:ℝ)/10^20))
    (hc : ∀ p, 0 < p → p ≤ Real.sqrt z → Eligible G p x)
    (hn : x^(-(exponent s:ℝ)) ≤ sz W) (ha : Current G W s z) :
    Final G W x s := by
  have hm := (pow_le_of_le_one hx.le (unit hu) (by decide : (9:ℕ) ≠ 0)).trans hz
  have he : z ≤ Real.sqrt z := Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_le_mul_of_nonneg_left (unit hz') (hx.trans_le hz).le])
  refine contract (P:=Current G W s) (by positivity : 0 < x^9) hm ha ?_
  intro y hy hy' hh
  by_cases hh' : y ≤ x^3
  · exact Or.inl (finish hx hu (hl x hx (hz.trans he)) hy hh' hn hh)
  have h₁ := Real.sqrt_le_sqrt hy'
  have hplan : Plan G x y s := ⟨hx,hu,hs,lt_of_lt_of_le (by positivity) hy,hy'.trans hz',
    h₁.trans hr,fun _ hp hp' => hl _ hp (hp'.trans h₁),fun _ hp hp' => hc _ hp (hp'.trans h₁)⟩
  exact outer hplan (lt_of_not_ge hh') (hy'.trans hb) hh

theorem start :
    ∃ s : ℕ, ∃ z : ℝ, 10^12 ≤ s ∧ 0 < z ∧ z ≤ Cut.cap ∧ z ≤ ((1:ℝ)/16)^10000 ∧
      Real.sqrt z ≤ Cut.cap ∧
      (∀ q, 0 < q → q ≤ Real.sqrt z → 2 ≤ q^(-(1:ℝ)/10^20)) ∧
      ∀ x, 0 < x → x ≤ z → ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), Avoids G domino →
        Current G Finset.univ s z ∧ ∀ p, 0 < p → p ≤ Real.sqrt z → Eligible G p x := by
  obtain ⟨c,hc,hh⟩ := cor_15_1
  obtain ⟨d,hd,hd',ht⟩ := Inc.threshold
    (by norm_num : (0:ℝ) < 1/10^20) (by norm_num : (0:ℝ) < 2)
  let z := min ((min c d)^2) (((1:ℝ)/16)^10000)
  have hz : 0 < z := by unfold z; positivity
  have hr : Real.sqrt z ≤ min c d :=
    (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hu := (hr.trans (min_le_right ..)).trans hd'
  have hz' : z ≤ Cut.cap :=
    (le_trans (min_le_left ..) ((pow_le_of_le_one (by positivity)
      (le_trans (min_le_right c d) (unit hd')) (by decide : (2:ℕ) ≠ 0)).trans
      ((min_le_right c d).trans hd')))
  obtain ⟨μ,hμ,hfix⟩ := lem_3_1 domino z hz
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hμ
    ((hz'.trans Cut.capSmall).trans_lt (by norm_num : (1:ℝ)/16 < 1))
  let s := max n (10^12)
  have hs : z^s ≤ μ :=
    (pow_le_pow_of_le_one hz.le (unit hz') (le_max_left _ _)).trans hn.le
  refine ⟨s,z,le_max_right _ _,hz,hz',min_le_right _ _,hu,?_,?_⟩
  · intro q hq hq'
    rw [neg_div]
    exact ht q hq (hq'.trans (hr.trans (min_le_right ..)))
  intro x hx hx' n hn G hg
  refine ⟨?_,fun p hp hp' => hh p hp (hp'.trans (hr.trans (min_le_left ..))) x hx
    (((hx'.trans hz').trans Cut.capSmall).trans_lt (by norm_num)) n G hg⟩
  obtain ⟨S,hS,hw,hg'⟩ := hfix n hn G hg
  refine ⟨S,hS,?_,hg'⟩
  rw [Count.univ,Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans hw

end SixVertexEH.Iterate
end
end

-- Source EEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Iterate

/-- Theorem 15.4. The local bound with the width measured in terms of actual length. -/
theorem thm_15_4 :
    ∃ b c : ℝ, 40 ≤ b ∧ 0 < c ∧ ∀ x : ℝ, 0 < x → x ≤ c →
    ∀ n : ℕ, x ^ (-b) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∃ (l : ℕ) (B : Fin l → Finset (Fin n)), 2 ≤ l ∧ (l : ℝ) ≤ 1 / x ∧
      Blocks Finset.univ B ((n : ℝ) / (l : ℝ) ^ b) ∧ SmallError G B x := by
  obtain ⟨s,z,hs,hz,hu,hb,hr,hl,hh⟩ := Iterate.start
  refine ⟨exponent s,z,by exact_mod_cast (generous s).2,hz,?_⟩
  intro x hx hx' n hn G hg
  have hn' : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)
  obtain ⟨ha,hc⟩ := hh x hx hx' n hn' G hg
  have hsize : x^(-(exponent s:ℝ)) ≤ sz (Finset.univ : Finset (Fin n)) := by
    rw [Count.univ,Fintype.card_fin]
    exact hn
  obtain ⟨t,U,ht,ht',hw,he⟩ := Iterate.run hx (hx'.trans hu) hx' hu hb hs hr hl hc hsize ha
  rw [Count.univ,Fintype.card_fin] at hw
  exact ⟨t,U,ht,ht',by rw [Real.rpow_natCast]; exact hw,he⟩

end SixVertexEH
end
end

-- Source GBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoLayouts
variable {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
  {X Y A B : Finset V} {k l : ℕ} {w T x y d b : ℝ}

def Good (G : SimpleGraph V) (X : Finset V) (k : ℕ) (w x : ℝ) :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧ SmallError G B x

theorem lift {S : Finset W} (e : J ↪g G) (h : Good J S k w x) :
    Good G (S.map e.toEmbedding) k w x := by
  obtain ⟨C,⟨hc,hd⟩,hl⟩ := h
  refine ⟨fun i => (C i).map e.toEmbedding,
    ⟨fun i => ⟨Finset.map_subset_map.mpr (hc i).1,(hc i).2.1.map,?_⟩,
      fun i j hij => Bulk.mapDisjoint _ (hd hij)⟩,?_⟩
  · rw [sz,Finset.card_map]
    exact (hc _).2.2
  intro i j hij
  rcases min_le_iff.mp (hl hij) with hh|hh
  · exact (min_le_left ..).trans ((Layouts.densityMap e _ _).trans_le hh)
  exact (min_le_right ..).trans ((Layouts.densityMap (Embedding.complEquiv e) _ _).trans_le hh)

theorem ambient (h : Good G X k w x) (hs : X ⊆ Y) : Good G Y k w x := by
  obtain ⟨C,hc,hl⟩ := h
  exact ⟨C,Columns.relax hc hs le_rfl,hl⟩

theorem lower (h : Good G X k w x) (hw : b ≤ w) (hx : x ≤ y) : Good G X k b y := by
  obtain ⟨C,hc,hl⟩ := h
  exact ⟨C,Columns.relax hc (Finset.Subset.refl _) hw,fun _ _ hij => (hl hij).trans hx⟩

theorem cut (h : Good G X k w x) (hl : l ≤ k) : Good G X l w x := by
  obtain ⟨C,⟨hc,hd⟩,ha⟩ := h
  let f : Fin l ↪ Fin k := Fin.castLEEmb hl
  exact ⟨C ∘ f,⟨fun i => hc (f i),fun _ _ hij => hd (f.injective.ne hij)⟩,
    fun _ _ hij => ha (f.injective.ne hij)⟩

theorem inherited [Fintype V] (h : density G X Y ≤ x) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (ha' : w ≤ sz A) (hb' : w ≤ sz B)
    (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2) : density G A B ≤ y := by
  refine Count.thick ha hb (hw.trans_le ha') (hw.trans_le hb') h ?_
  have hm (X : Finset V) : sz X ≤ Fintype.card V := by
    rw [← Count.univ];exact Count.mono (Finset.subset_univ _)
  rw [mul_assoc,mul_assoc y]
  rw [sq,sq] at hxy
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (hm X) (hm Y) (Count.nn _) (by positivity))
    hx).trans (hxy.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ha' hb' hw.le (Count.nn _)) hy))

end SixVertexEH.TwoLayouts
end
end

-- Source GRefine.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoLayouts
variable {V W : Type} {G : SimpleGraph V} 
  {X Y A B : Finset V} {k l : ℕ} {w T x y d b : ℝ}
variable [Fintype V] {J : SimpleGraph V}

theorem flatten {D : Fin k → Finset V} (hB : Blocks X D b) (he : SmallError J D x)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2)
    (h : ∀ i, Good J (D i) l w y) : Good J X (k*l) w y := by
  choose C hc hl using h
  let e := (finProdFinEquiv (m:=k) (n:=l)).symm
  let R (a : Fin k × Fin l) := C a.1 a.2
  have hs (a : Fin k × Fin l) : R a ⊆ D a.1 ∧ (R a).Nonempty ∧ w ≤ sz (R a) :=
    (hc a.1).1 a.2
  have hd : ∀ a b : Fin k × Fin l, a ≠ b → Disjoint (R a) (R b) ∧
      (min (density J (R a) (R b)) (density Jᶜ (R a) (R b)) ≤ y) := by
    rintro ⟨i,r⟩ ⟨j,s⟩ hab
    by_cases hij : i = j
    · subst j
      have hrs : r ≠ s := fun h => hab (by rw [h])
      exact ⟨(hc i).2 hrs,hl i hrs⟩
    obtain ⟨hi,_,h₁⟩ := hs (i,r)
    obtain ⟨hj,_,h₂⟩ := hs (j,s)
    refine ⟨Disjoint.mono hi hj (hB.2 hij),?_⟩
    rcases min_le_iff.mp (he hij) with hh|hh
    · exact (min_le_left ..).trans (inherited hh hi hj hx hy hw h₁ h₂ hxy)
    exact (min_le_right ..).trans (inherited hh hi hj hx hy hw h₁ h₂ hxy)
  exact ⟨R ∘ e,⟨fun i => ⟨(hs (e i)).1.trans (hB.1 _).1,(hs (e i)).2⟩,
    fun _ _ hij => (hd _ _ (e.injective.ne hij)).1⟩,fun _ _ hij => (hd _ _ (e.injective.ne hij)).2⟩


/-- Recursive refinement. Choose as many descendants in each branch as in
the shortest branch. The power bound survives by inspecting that branch. -/
theorem refineAll (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w)
    (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2)
    (h : ∀ X : Finset V, T ≤ sz X → ∃ k : ℕ, 2 ≤ k ∧ w ≤ sz X/(k:ℝ)^d ∧
        Good J X k (sz X/(k:ℝ)^d) x)
    (X : Finset V) (hX : w ≤ sz X) :
    ∃ l : ℕ, sz X ≤ (l:ℝ)^d*T ∧ Good J X l w y := by
  generalize hm : X.card = m
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    rcases lt_or_ge (sz X) T with hsmall|hlarge
    · refine ⟨1,by simpa using hsmall.le,fun _ => X,
        ⟨fun i => ⟨by rfl,Count.nonempty (hw.trans_le hX),hX⟩,
          fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩,
        fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩
    obtain ⟨k,hk,hkw,D,hD,he⟩ := h X hlarge
    have step (i : Fin k) := ih (D i).card (by rw [← hm];exact Layouts.strictBlock hD hk i)
      (D i) (hkw.trans (hD.1 i).2.2) rfl
    choose l hl hu using step
    have : NeZero k := ⟨by omega⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    refine ⟨k*l i,?_,flatten hD he hx hy hw hxy
      (fun j => cut (hu j) (hi j (Finset.mem_univ _)))⟩
    have hv := (div_le_iff₀ (Real.rpow_pos_of_pos hk' d)).mp ((hD.1 i).2.2.trans (hl i))
    rw [Nat.cast_mul,Real.mul_rpow hk'.le (by positivity),mul_assoc,mul_comm ((k:ℝ)^d)]
    exact hv

end SixVertexEH.TwoLayouts
end
end

-- Source GAll.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.TwoLayouts

theorem globalize (d ε : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 1 ≤ d ∧
      0 < ε ∧
      ε < 1 / 2 ∧
      ε ^ (-10 * d ^ 2) ≤ (n : ℝ) ∧
      (∀ X : Finset (Fin n), ε ^ d * n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧
        ∃ l : ℕ, k ≤ l ∧ Good J X l (sz X / (k : ℝ) ^ d) (ε ^ (5 * d)))) :
    ∃ k : ℕ, 1 / ε ≤ (k : ℝ) ∧
      Good J Finset.univ k (ε ^ (10 * d ^ 2) * n) (ε ^ d) := by
  obtain ⟨hd,he,he',hn,h⟩ := hyp
  have hd₀ : 0 < d := by linarith
  have he₁ : ε ≤ 1 := by linarith
  have hn₀ := lt_of_lt_of_le (by positivity : 0 < ε^(-10*d^2)) hn
  have hw : ε^(10*d^2)*n ≤ ε^(2*d)*n := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge he he₁ (by nlinarith)) hn₀.le
  have hy : ε^(5*d) ≤ ε^d := Real.rpow_le_rpow_of_exponent_ge he he₁ (by linarith)
  by_contra hbad
  have hs : ∀ X : Finset (Fin n), ε^d*n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ ε^(2*d)*n ≤ sz X/(k:ℝ)^d ∧
        Good J X k (sz X/(k:ℝ)^d) (ε^(5*d)) := by
    intro X hX
    obtain ⟨k,hk,hu,l,hl,u⟩ := h X hX
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have u' := cut u hl
    rcases le_or_gt (1/ε) (k:ℝ) with hle|hlt
    · have hh := Layouts.smallLength he he₁ hd₀ hk' hu (show 5*d*d+d ≤ 10*d^2 by nlinarith) hn₀.le hX
      exact (hbad ⟨k,hle,ambient (lower u' hh hy) (Finset.subset_univ _)⟩).elim
    · rw [← Real.rpow_one ε] at hlt
      exact ⟨k,hk,Layouts.smallLength he he₁ hd₀ hk' hlt.le (by linarith) hn₀.le hX,u'⟩
  have hxy : ε^(5*d)*(Fintype.card (Fin n):ℝ)^2 ≤ ε^d*(ε^(2*d)*n)^2 := by
    rw [Fintype.card_fin,mul_pow,← Real.rpow_mul_natCast he.le,← mul_assoc,
      ← Real.rpow_add he]
    exact le_of_eq (by push_cast;ring_nf)
  have hX : ε^(2*d)*n ≤ sz (Finset.univ : Finset (Fin n)) := by
    rw [Count.univ,Fintype.card_fin]
    exact mul_le_of_le_one_left hn₀.le (Real.rpow_le_one he.le he₁ (by positivity))
  obtain ⟨k,hk,u⟩ := refineAll (by positivity) (by positivity) (by positivity) hxy hs _ hX
  rw [Count.univ,Fintype.card_fin] at hk
  exact hbad ⟨k,Layouts.enough he hd₀ (by positivity) hn₀ hk,lower u hw le_rfl⟩

end SixVertexEH.TwoLayouts
end
end
