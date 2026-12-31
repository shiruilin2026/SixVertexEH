import Proof25

-- Source GEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open TwoLayouts

/-- Theorem 15.5. The global bound with an exact ceiling for the length. -/
theorem thm_15_5 :
    ∃ d c : ℝ, 40 ≤ d ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ c →
    ∀ n : ℕ, ε ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∃ B : Fin ⌈1 / ε⌉₊ → Finset (Fin n), Blocks Finset.univ B (ε ^ d * n) ∧
      SmallError G B (ε ^ 40) := by
  obtain ⟨b,c,hb,hc,hh⟩ := thm_15_4
  refine ⟨10*b^2,min c (1/4),by nlinarith,lt_min hc (by norm_num),?_⟩
  intro ε he hu n hn G hg
  have hu' := hu.trans (min_le_right ..)
  have he₁ : ε ≤ 1 := by linarith
  have he₂ : ε^(5*b) ≤ c := by
    refine le_trans ?_ (hu.trans (min_le_left ..))
    simpa using Real.rpow_le_rpow_of_exponent_ge he he₁ (by linarith : (1:ℝ) ≤ 5*b)
  rw [← neg_mul] at hn
  have hd : ∃ k : ℕ, 1/ε ≤ (k:ℝ) ∧ Good G Finset.univ k (ε^(10*b^2)*n) (ε^b) := by
    refine globalize b ε n G ⟨by linarith,he,by linarith,hn,?_⟩
    intro X hx
    have hsize := (Transfer.subStep (by linarith : 8 ≤ b) he he₁ rfl hn X hx).1
    obtain ⟨H,e,he'⟩ := Bootstrap.realise G X
    have ha : Avoids H domino := fun ⟨f⟩ => hg ⟨e.comp f⟩
    obtain ⟨k,U,hk,hk',hU,hU'⟩ := hh _ (by positivity) he₂ X.card hsize H ha
    exact ⟨k,hk,hk',k,le_rfl,TwoLayouts.ambient
      (TwoLayouts.lift e (show Good H Finset.univ k ((X.card:ℝ)/(k:ℝ)^b) (ε^(5*b))
        from ⟨U,hU,hU'⟩)) he'.le⟩
  obtain ⟨k,hk,hU⟩ := hd
  have he' : ε^b ≤ ε^40 := by
    rw [← Real.rpow_natCast ε 40]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num; exact hb)
  exact TwoLayouts.lower (TwoLayouts.cut hU (Nat.ceil_le.mpr hk)) le_rfl he'

end SixVertexEH
end
end

-- Source HFrame.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

def twin : SimpleGraph (Fin 7) := pentagonLeaf.comap ![0,1,2,3,4,5,2]

theorem twinEH : EH twin := Square.blowUp _ thm_7_1 _

structure Frame (G : SimpleGraph V) (Z : SimpleGraph (Fin t))
    (U : Fin t → Finset V) (m δ θ : ℝ) : Prop where
  size : 0 < m
  pos : 0 < δ
  tiny : 5 * δ < m/4
  room : δ < θ
  widths : ∀ i, m/2 ≤ sz (U i) ∧ sz (U i) ≤ m
  disj : Pairwise fun i j => Disjoint (U i) (U j)
  inside : ∀ i, ∀ v ∈ U i, θ ≤ sz (trace Gᶜ v (U i))
  errors : ∀ {i j}, i ≠ j → ∀ v ∈ U i, sz (trace (errGraph G Z i j) v (U j)) ≤ δ

def valid (U : Fin t → Finset V) (j : Fin t) : List (Fin t × V) → Prop
  | [] => True
  | (i,v)::L => i ≠ j ∧ v ∈ U i ∧ valid U j L

def matchesAt (G : SimpleGraph V) (Z : SimpleGraph (Fin t)) (j : Fin t) (x : V) :
    List (Fin t × V) → Prop
  | [] => True
  | (i,v)::L => (G.Adj v x ↔ Z.Adj i j) ∧ matchesAt G Z j x L

theorem Frame.pick (h : Frame G Z U m δ θ) (hx : X ⊆ U j) (L : List (Fin t × V))
    (hl : valid U j L) (hs : L.length * δ < sz X) : ∃ x ∈ X, matchesAt G Z j x L := by
  induction L generalizing X with
  | nil =>
    obtain ⟨x,hx⟩ := Count.nonempty (X:=X) (by simpa using hs)
    exact ⟨x,hx,trivial⟩
  | cons a L ih =>
    obtain ⟨i,v⟩ := a
    obtain ⟨hne,hv,hl⟩ := hl
    let D := trace (errGraph G Z i j) v (U j)
    have hd : sz D ≤ δ := h.errors hne v hv
    have hr : L.length * δ < sz (X \ D) := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hs
      linarith only [hs,hd,Profile.eraseBound X D]
    obtain ⟨x,hx',hh⟩ := ih (Finset.sdiff_subset.trans hx) hl hr
    obtain ⟨hx',hn⟩ := Finset.mem_sdiff.mp hx'
    refine ⟨x,hx',?_,hh⟩
    have ha : ¬ (errGraph G Z i j).Adj v x := fun e => hn (Finset.mem_filter.mpr ⟨hx hx',e⟩)
    unfold errGraph at ha
    split at ha
    next hz =>
      have ne : v ≠ x := fun e => Finset.disjoint_left.mp (h.disj hne) hv (e.symm ▸ hx hx')
      exact iff_of_true (by by_contra hn; exact ha ⟨ne,hn⟩) hz
    next hz => exact iff_of_false ha hz

theorem Frame.full (h : Frame G Z U m δ θ) (j : Fin t) (L : List (Fin t × V))
    (hl : valid U j L) (hs : L.length ≤ 5) : ∃ x ∈ U j, matchesAt G Z j x L := by
  apply h.pick (Finset.Subset.refl _) L hl
  have ht := mul_le_mul_of_nonneg_right (show (L.length:ℝ) ≤ 5 by exact_mod_cast hs) h.pos.le
  linarith only [ht,h.tiny,(h.widths j).1,h.size]

end SixVertexEH.Last
end
end

-- Source HPath.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

/-- A block path in the order A,B,C,L,E. Only nontrivial distinctness
conditions are needed below. -/
theorem Frame.force (h : Frame G Z U m δ θ) (hg : Avoids G domino)
    {A B C L E : Fin t} (ab : Z.Adj A B) (bc : Z.Adj B C) (cl : Z.Adj C L) (le : Z.Adj L E)
    (ac : ¬Z.Adj A C) (al : ¬Z.Adj A L) (ae : ¬Z.Adj A E)
    (bl : ¬Z.Adj B L) (be : ¬Z.Adj B E) (ce : ¬Z.Adj C E)
    (ac' : A ≠ C) (al' : A ≠ L) (ae' : A ≠ E) (bl' : B ≠ L) (be' : B ≠ E) (ce' : C ≠ E)
    (hp : p ∈ U A) (hq : q ∈ U L) : ¬G.Adj p q := by
  obtain ⟨u,hu,pu,_⟩ := h.pick (Count.traceSub Gᶜ q (U L)) [(A,p)]
    ⟨al',hp,trivial⟩ (by simpa using h.room.trans_le (h.inside L q hq))
  have mem {K : SimpleGraph V} {a b : V} {W : Finset V} (he : a ∈ trace K b W) : a ∈ W ∧ K.Adj b a := Finset.mem_filter.mp he
  obtain ⟨hu,qu⟩ := mem hu
  obtain ⟨b,hb,pb,qb,ub,_⟩ := h.full B [(A,p),(L,q),(L,u)]
    ⟨ab.ne,hp,bl'.symm,hq,bl'.symm,hu,trivial⟩ (by simp)
  obtain ⟨c,hc,pc,qc,uc,bc',_⟩ := h.full C [(A,p),(L,q),(L,u),(B,b)]
    ⟨ac',hp,cl.ne.symm,hq,cl.ne.symm,hu,bc.ne,hb,trivial⟩ (by simp)
  obtain ⟨f,_,pf,qf,uf,bf,cf,_⟩ := h.full E [(A,p),(L,q),(L,u),(B,b),(C,c)]
    ⟨ae',hp,le.ne,hq,le.ne,hu,be',hb,ce',hc,trivial⟩ (by simp)
  intro pq
  exact Dom.forbidden hg (bc'.mpr bc).symm (fun e => ac (pc.mp e.symm))
    (qc.mpr cl.symm).symm (fun e => ce (cf.mp e)) (uc.mpr cl.symm).symm (pb.mpr ab).symm
    (fun e => bl (qb.mp e.symm).symm) (fun e => be (bf.mp e))
    (fun e => bl (ub.mp e.symm).symm) pq (fun e => ae (pf.mp e)) (fun e => al (pu.mp e))
    (qf.mpr le) qu.2 (uf.mpr le).symm

def mixed (S : SimpleGraph V) (U : Fin t → Finset V) (v : V) : Finset (Fin t) :=
  Finset.univ.filter fun i => 0 < sz (trace S v (U i)) ∧ sz (trace S v (U i)) < sz (U i)/2

theorem scarce (hi : i ∈ mixed S U v) : ∃ p ∈ U i, S.Adj v p := by
  obtain ⟨p,hp⟩ := Count.nonempty (Finset.mem_filter.mp hi).2.1
  exact ⟨p,Finset.mem_filter.mp hp⟩

theorem Frame.plenty (h : Frame G Z U m δ θ) (hi : j ∈ mixed S U v)
    (L : List (Fin t × V)) (hl : valid U j L) (hs : L.length ≤ 5) :
    ∃ x ∈ U j, ¬ S.Adj v x ∧ matchesAt G Z j x L := by
  have ht := mul_le_mul_of_nonneg_right (show (L.length:ℝ) ≤ 5 by exact_mod_cast hs) h.pos.le
  let D := trace S v (U j)
  have hb : sz D < sz (U j)/2 := (Finset.mem_filter.mp hi).2.2
  have hc : L.length * δ < sz (U j \ D) := by
    linarith only [ht,h.tiny,(h.widths j).1,hb,Profile.eraseBound (U j) D]
  obtain ⟨x,hx,hm⟩ := h.pick Finset.sdiff_subset L hl hc
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,hx,fun e => hn (Finset.mem_filter.mpr ⟨hx,e⟩),hm⟩

end SixVertexEH.Last
end
end

-- Source HTwin.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

set_option maxHeartbeats 800000 in
theorem Frame.noTwinJ (h : Frame G Z U m δ θ) (hg : Avoids G domino)
    (ho : ∀ i, v ∉ U i) (f : twin ↪g Z) (hi : ∀ a, f a ∈ mixed Gᶜ U v) : False := by
  -- The labels 0,1,2,3,4,5,6 represent 4,b,a,2,3,5,1 respectively.
  obtain ⟨p,hp,vp⟩ := scarce (hi 3)
  obtain ⟨q,hq,vq⟩ := scarce (hi 0)
  have hpq := h.force (A:=f 3) (B:=f 2) (C:=f 1) (L:=f 0) (E:=f 5) hg
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (f.injective.ne (by decide : (3 : Fin 7) ≠ 1))
    (f.injective.ne (by decide : (3 : Fin 7) ≠ 0))
    (f.injective.ne (by decide : (3 : Fin 7) ≠ 5))
    (f.injective.ne (by decide : (2 : Fin 7) ≠ 0))
    (f.injective.ne (by decide : (2 : Fin 7) ≠ 5))
    (f.injective.ne (by decide : (1 : Fin 7) ≠ 5)) hp hq
  obtain ⟨u,hu,vu,pu,qu,_⟩ := h.plenty (hi 6)
    [(f 3,p),(f 0,q)]
    ⟨(f.injective.ne (by decide : (3 : Fin 7) ≠ 6)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 6)),hq,trivial⟩ (by simp)
  obtain ⟨b,hb,vb,pb,qb,ub,_⟩ := h.plenty (hi 4)
    [(f 3,p),(f 0,q),(f 6,u)]
    ⟨(f.injective.ne (by decide : (3 : Fin 7) ≠ 4)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 4)),hq,
     (f.injective.ne (by decide : (6 : Fin 7) ≠ 4)),hu,trivial⟩ (by simp)
  obtain ⟨d,hd,vd,pd,qd,ud,bd,_⟩ := h.plenty (hi 5)
    [(f 3,p),(f 0,q),(f 6,u),(f 4,b)]
    ⟨(f.injective.ne (by decide : (3 : Fin 7) ≠ 5)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 5)),hq,
     (f.injective.ne (by decide : (6 : Fin 7) ≠ 5)),hu,
     (f.injective.ne (by decide : (4 : Fin 7) ≠ 5)),hb,trivial⟩ (by simp)
  have edge {i} {x : V} (hx : x ∈ U i) (hn : ¬Gᶜ.Adj v x) : G.Adj v x := by
    by_contra h'
    exact hn ⟨fun e => ho i (e.symm ▸ hx),h'⟩
  exact Dom.forbidden hg (edge hu vu) vp.2 (edge hb vb) vq.2 (edge hd vd)
    (pu.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)).symm (by rw [ub,f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [adj_comm,qu,f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [ud,f.map_adj_iff]; unfold twin pentagonLeaf; decide) (pb.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)) hpq (by rw [pd,f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (qb.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)).symm (by rw [bd,f.map_adj_iff]; unfold twin pentagonLeaf; decide) (qd.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))

set_option maxHeartbeats 800000 in
theorem Frame.noTwinG (h : Frame G Z U m δ θ) (hg : Avoids G domino)
    (f : twin ↪g Z) (hi : ∀ a, f a ∈ mixed G U v) : False := by
  -- The labels 0,1,2,3,4,5,6 represent 2,3,0,a,b,c,4 respectively.
  obtain ⟨p,hp,vp⟩ := scarce (hi 2)
  obtain ⟨q,hq,vq⟩ := scarce (hi 0)
  have hpq := h.force (A:=f 2) (B:=f 3) (C:=f 4) (L:=f 0) (E:=f 5) hg
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (f.injective.ne (by decide : (2 : Fin 7) ≠ 4))
    (f.injective.ne (by decide : (2 : Fin 7) ≠ 0))
    (f.injective.ne (by decide : (2 : Fin 7) ≠ 5))
    (f.injective.ne (by decide : (3 : Fin 7) ≠ 0))
    (f.injective.ne (by decide : (3 : Fin 7) ≠ 5))
    (f.injective.ne (by decide : (4 : Fin 7) ≠ 5)) hp hq
  obtain ⟨b,hb,vb,pb,qb,_⟩ := h.plenty (hi 1)
    [(f 2,p),(f 0,q)]
    ⟨(f.injective.ne (by decide : (2 : Fin 7) ≠ 1)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 1)),hq,trivial⟩ (by simp)
  obtain ⟨c,hc,vc,pc,qc,bc,_⟩ := h.plenty (hi 6)
    [(f 2,p),(f 0,q),(f 1,b)]
    ⟨(f.injective.ne (by decide : (2 : Fin 7) ≠ 6)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 6)),hq,
     (f.injective.ne (by decide : (1 : Fin 7) ≠ 6)),hb,trivial⟩ (by simp)
  obtain ⟨d,hd,vd,pd,qd,bd,cd,_⟩ := h.plenty (hi 3)
    [(f 2,p),(f 0,q),(f 1,b),(f 6,c)]
    ⟨(f.injective.ne (by decide : (2 : Fin 7) ≠ 3)),hp,
     (f.injective.ne (by decide : (0 : Fin 7) ≠ 3)),hq,
     (f.injective.ne (by decide : (1 : Fin 7) ≠ 3)),hb,
     (f.injective.ne (by decide : (6 : Fin 7) ≠ 3)),hc,trivial⟩ (by simp)
  exact Dom.forbidden hg vp.symm hpq (pb.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))
    (by rw [pc,f.map_adj_iff]; unfold twin pentagonLeaf; decide) (pd.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))
    vq vb vc vd (qb.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))
    (by rw [qc,f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (by rw [qd,f.map_adj_iff]; unfold twin pentagonLeaf; decide)
    (bc.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))
    (by rw [bd,f.map_adj_iff]; unfold twin pentagonLeaf; decide) (cd.mpr (by rw [f.map_adj_iff]; unfold twin pentagonLeaf; decide))

end SixVertexEH.Last
end
end

-- Source HJoin.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

theorem Frame.join (h : Frame G Z U m δ θ) {I : Finset (Fin t)}
    (hi : 4 ≤ r^4 * sz I) (hw : w ≤ m/2) (he : 4*δ ≤ r^4*m)
    (hc : Z.IsClique I ∨ Z.IsIndepSet I) [Fintype V] :
    RestrictionIn G Finset.univ (r^4) w := by
  have hn : I.Nonempty := by
    by_contra! h'
    norm_num [h',sz] at hi
  have hu : sz I * (m/2) ≤ sz (I.biUnion U) := by
    unfold sz
    rw [Finset.card_biUnion (fun i _ j _ hij => h.disj hij),Nat.cast_sum]
    exact le_trans (by simp [sz] : sz I * (m/2) ≤ ∑ _i ∈ I, m/2)
      (Finset.sum_le_sum fun i _ => (h.widths i).1)
  have hsize : w ≤ sz (I.biUnion U) := by
    have hx : 1 ≤ sz I := by unfold sz; exact_mod_cast Finset.card_pos.mpr hn
    exact hw.trans ((le_mul_of_one_le_left (half_pos h.size).le hx).trans hu)
  have hb : m + sz I * δ ≤ r^4 * sz (I.biUnion U) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ r^4))
    linarith only [mul_le_mul_of_nonneg_right hi h.size.le,mul_le_mul_of_nonneg_left he (Count.nn I)]
  have aux (K : SimpleGraph V)
      (hk : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → errGraph G Z i j = K) : Sparse K (r^4) (I.biUnion U) := by
    intro v hv
    obtain ⟨i,hii,hv⟩ := Finset.mem_biUnion.mp hv
    refine (Count.degUnion K v U I).trans (le_trans ?_ hb)
    rw [← Finset.add_sum_erase _ _ hii]
    refine add_le_add ((Count.degBound ..).trans (h.widths i).2) ?_
    have hz (j) (hj : j ∈ I.erase i) : (degIn K v (U j):ℝ) ≤ δ := by
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      rw [← hk i hii j hj hne.symm]
      exact h.errors hne.symm v hv
    refine (Finset.sum_le_sum hz).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Count.mono (Finset.erase_subset i I)) h.pos.le
  refine ⟨_,Finset.subset_univ _,hsize,?_⟩
  rcases hc with hc|hc
  · right
    exact aux Gᶜ fun _ hi _ hj hij => ite_eq_left (hc hi hj hij)
  · left
    exact aux G fun _ hi _ hj hij => ite_eq_right (hc hi hj hij)

theorem Frame.hom (h : Frame G Z U m δ θ) (hg : Avoids G domino) (ho : ∀ i, v ∉ U i)
    (hs : S = G ∨ S = Gᶜ) {ρ : ℝ} (hr : Works twin ρ) (hp : 0 < sz (mixed S U v)) :
    ∃ I : Finset (Fin t), sz (mixed S U v) ^ ρ ≤ sz I ∧ (Z.IsClique I ∨ Z.IsIndepSet I) := by
  obtain ⟨K,e,he⟩ := Bootstrap.realise Z (mixed S U v)
  have hf : Avoids K twin := by
    rintro ⟨f⟩
    have hm (a) : e (f a) ∈ mixed S U v := by
      exact (congrArg (fun T => e (f a) ∈ T) he).mp (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    rcases hs with rfl|rfl
    · exact h.noTwinG hg (v:=v) (f.trans e) hm
    exact h.noTwinJ hg ho (f.trans e) hm
  obtain ⟨L,hl,hc⟩ := Draws.homWitness K _ (le_refl _)
  refine ⟨L.map e.toEmbedding,?_,?_⟩
  · unfold sz
    rw [Finset.card_map,hl]
    exact hr.2 _ (Nat.cast_pos.mp hp) K hf
  rcases hc with hc|hc
  · left
    intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact e.map_adj_iff.mpr (hc hi hj (fun h' => hne (congrArg _ h')))
  right
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  exact fun ha => hc hi hj (fun h' => hne (congrArg _ h')) (e.map_adj_iff.mp ha)

end SixVertexEH.Last
end
end

-- Source HCount.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

theorem few (X : Finset V) (F : V → Finset (Fin t)) (ht : 0 < (t:ℝ))
    (hh : ∀ v ∈ X, sz (F v) ≤ r*t) :
    ∃ i, sz (X.filter fun v => i ∈ F v) ≤ r*sz X := by
  have he : ∑ i : Fin t, sz (X.filter fun v => i ∈ F v) = ∑ v ∈ X, sz (F v) := by
    simp only [sz,Finset.card_filter,Nat.cast_sum]
    rw [Finset.sum_comm]
    simp
  by_contra! h
  have hn : Nonempty (Fin t) := ⟨⟨0,Nat.cast_pos.mp ht⟩⟩
  have h' := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [he] at h'
  have he' := h'.trans_le (Finset.sum_le_sum hh)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,sz] at he'
  linarith only [he']

theorem heavy [Fintype V] (hs : Sparse S r Finset.univ) (hp : 0 < sz X) :
    sz (Y.filter (fun v => sz X/2 ≤ sz (trace S v X))) ≤ 2*(r*sz (Finset.univ : Finset V)) := by
  let T := Y.filter (fun v => sz X/2 ≤ sz (trace S v X))
  have hc : sz T * (sz X/2) ≤ (cross S T X:ℝ) :=
    Count.lower (G:=S) (fun _ hv => (Finset.mem_filter.mp hv).2)
  rw [Count.swap] at hc
  have hb : (cross S X T:ℝ) ≤ sz X * (r*sz (Finset.univ : Finset V)) :=
    Count.upper (fun v _ => (Count.degMono S v (Finset.subset_univ _)).trans
      (hs v (Finset.mem_univ _)))
  apply le_of_mul_le_mul_right _ hp
  change sz T * sz X ≤ _
  linarith only [hc,hb]

theorem Frame.outside [Fintype V] (h : Frame G Z U m δ θ) (hs : Sparse S r Finset.univ)
    (ht : 0 < (t:ℝ)) (hr : 0 < r) (hw : w ≤ m/2)
    (hb : t*m ≤ r*sz (Finset.univ : Finset V))
    (hh : ∀ v, (∀ i, v ∉ U i) → sz (mixed S U v) ≤ r*t) :
    LargePair S Finset.univ w ((1-4*r)*sz (Finset.univ : Finset V)) := by
  let A := Finset.univ.biUnion U
  let D := Finset.univ \ A
  have ha : sz A ≤ t*m := by
    refine (Count.biBound ..).trans ((Finset.sum_le_sum (fun i _ => (h.widths i).2)).trans ?_)
    simp
  obtain ⟨i,hi⟩ := few D (mixed S U) ht fun v hv =>
    hh v fun i hu => (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)
  let C := D.filter fun v => i ∈ mixed S U v
  let T := D.filter fun v => sz (U i)/2 ≤ sz (trace S v (U i))
  have hC : sz C ≤ r*sz (Finset.univ : Finset V) :=
    hi.trans (mul_le_mul_of_nonneg_left (Count.mono (Finset.subset_univ _)) hr.le)
  have hT : sz T ≤ 2*(r*sz (Finset.univ : Finset V)) :=
    heavy hs ((half_pos h.size).trans_le (h.widths i).1)
  refine ⟨U i,D \ (C ∪ T),Finset.subset_univ _,Finset.subset_univ _,?_,hw.trans (h.widths i).1,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun v hv hv' =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv').1).2
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩)
  · have hd : sz D = sz (Finset.univ : Finset V) - sz A := Count.sub (Finset.subset_univ _)
    linarith only [Profile.eraseBound D (C ∪ T),Count.unionBound C T,hC,hT,hb,hd,ha]
  intro x hx v hv he
  obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
  have hp : 0 < sz (trace S v (U i)) := Count.pos ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm⟩⟩
  apply hn
  rcases lt_or_ge (sz (trace S v (U i))) (sz (U i)/2) with h'|h'
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,h'⟩⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h'⟩)

end SixVertexEH.Last
end
end

-- Source HTrim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

open Sample
variable {L : Fin t → Finset V} {d : ℝ}

theorem errSwap : errGraph G Z i j = errGraph G Z j i := by
  unfold errGraph
  rw [adj_comm]

theorem sliceBits (ht : 0 < (t:ℝ)) (hd : 0 < d) (hn : 0 < n)
    (hu : ∀ i, n ≤ (U i).card)
    (hh : ∀ i j, i ≠ j → density (errGraph G Z i j) (U i) (U j) ≤ d)
    (T : Finset (Fin t)) :
    ∃ L : Fin t → Finset V, (∀ i, L i ⊆ U i) ∧ (∀ i ∈ T, (L i).card = n) ∧
      (∀ i ∉ T, L i = U i) ∧
      ∀ i j, i ≠ j → density (errGraph G Z i j) (L i) (L j) ≤
        factor T i * (factor T j * d) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨U,fun _ => Finset.Subset.refl _,by simp,fun _ _ => rfl,?_⟩
    simpa [factor] using hh
  | @insert i T hi ih =>
    obtain ⟨L,hl,hc,he,hs⟩ := ih
    have hw (j) : n ≤ (L j).card := by
      by_cases h : j ∈ T
      · exact (hc _ h).ge
      rw [he j h]
      exact hu j
    have hp (j) : 0 < sz (L j) := Nat.cast_pos.mpr (hn.trans_le (hw j))
    have hm (j) : 0 < factor T j * d := by
      unfold factor
      split <;> positivity
    have hh' (j) (hj : i ≠ j) :
        density (errGraph G Z i j) (L i) (L j) ≤ factor T j * d := by
      simpa [factor,hi] using hs i j hj
    obtain ⟨Y,hy,hy',hY⟩ := sliceRow (H:=fun j => errGraph G Z i j)
      hm (hp i) hp hh' hn (hw i)
    let K : Fin t → Finset V := Function.update L i Y
    have hki : K i = Y := Function.update_self ..
    have hk {j} (hj : j ≠ i) : K j = L j := Function.update_of_ne hj ..
    have hf {j} (hj : j ≠ i) : factor (insert i T) j = factor T j := by simp [factor,hj]
    have hfi : factor (insert i T) i = t := by simp [factor]
    refine ⟨K,?_,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; rw [hki]; exact hy.trans (hl i)
      rw [hk hj]; exact hl _
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · subst j; rw [hki]; exact hy'
      rw [hk (fun h' => hi (h' ▸ h))]
      exact hc j h
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      rw [hk hj.1,he j hj.2]
    intro a b hab
    by_cases ha : a = i
    · subst a
      rw [hki,hk hab.symm,hfi,hf hab.symm]
      exact hY b hab
    by_cases hb : b = i
    · subst b
      rw [hki,hk ha,hfi,hf ha,errSwap,Count.densitySwap]
      linarith only [hY a hab.symm]
    rw [hk ha,hk hb,hf ha,hf hb]
    exact hs a b hab

theorem trim [Fintype V] (ht : 0 < (t:ℝ)) (hd : 0 < d) (hn : 0 < n)
    (hb : Blocks Finset.univ U w) (hn' : ∀ i, n ≤ (U i).card)
    (he : SmallError G U d) (he' : t*(t*d) ≤ r^2) :
    ∃ (Z : SimpleGraph (Fin t)) (P : Fin t → Finset V),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (∀ i, sz (P i) = n) ∧
      ∀ i j, i ≠ j → (cross (errGraph G Z i j) (P i) (P j) : ℝ) ≤ (r*n)^2 := by
  let Z := denseIndex G U d
  have hp (i) := Count.pos (hb.1 i).2.1
  have herr (i j) (h : i ≠ j) := ExactPairs.errors (Z:=Z) rfl hp hb.2 he h
  obtain ⟨P,hP,hc,_,h⟩ := sliceBits ht hd hn hn' herr Finset.univ
  have eq (i) : sz (P i) = n := by rw [sz,hc i (Finset.mem_univ _)]
  have pos (i) : 0 < sz (P i) := by rw [eq]; positivity
  refine ⟨Z,P,fun i j hij => (hb.2 hij).mono (hP i) (hP j),eq,?_⟩
  intro i j hij
  have hr : density (errGraph G Z i j) (P i) (P j) ≤ r^2 := by
    apply le_trans _ he'
    simpa [factor] using h i j hij
  rw [Count.densityIff (pos i) (pos j),eq,eq] at hr
  linarith only [hr]

end SixVertexEH.Last
end
end

-- Source HPeel.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

variable {γ : ℝ}

theorem peeled [Fintype V] (hp : 0 < θ) (hd : γ ≤ sz X)
    (hw : w ≤ γ/2) (hr : 8*θ ≤ r^4*γ) (hc : (cross Gᶜ X X:ℝ) ≤ 2*θ*sz X) :
    RestrictionIn G Finset.univ (r^4) w := by
  obtain ⟨Y,hy,hl,hdeg⟩ := Count.truncate (G:=Gᶜ) (X:=X) (Y:=X) (d:=sz X/2)
    (show 0 < 4*θ by positivity) (by linarith only [hc])
  refine ⟨Y,Finset.subset_univ _,by linarith only [hw,hd,hl],.inr ?_⟩
  intro v hv
  refine (Count.degMono Gᶜ v hy).trans ((hdeg v hv).trans ?_)
  linarith only [hr,mul_le_mul_of_nonneg_left (by linarith only [hd,hl] : γ ≤ 2*sz Y)
    (by positivity : 0 ≤ r^4)]

theorem clean [Fintype V] (hm : 0 < m) (he : 0 < δ) (hδ : 5*δ < m/4)
    (ht : δ < θ) (hs : t*δ + γ ≤ m/2)
    (hw : w ≤ γ/2) (hr : 8*θ ≤ r^4*γ)
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (hb : ∀ i, sz (B i) = m)
    (hc : ∀ i j, i ≠ j → (cross (errGraph G Z i j) (B i) (B j):ℝ) ≤ δ^2) :
    RestrictionIn G Finset.univ (r^4) w ∨ ∃ U, Frame G Z U m δ θ := by
  choose P hP hl hE using ExactPairs.purge he hc
  choose U hU hu hh using fun i => Dom.peel Gᶜ (P i) θ
  by_cases hh' : ∃ i, γ ≤ sz (P i \ U i)
  · obtain ⟨i,hi⟩ := hh'
    exact .inl (peeled (he.trans ht) hi hw hr (hh i))
  push Not at hh'
  have sub (i) := (hU i).trans (hP i)
  refine .inr ⟨U,hm,he,hδ,ht,?_,fun i j h => (hd h).mono (sub i) (sub j),hu,?_⟩
  · intro i
    refine ⟨?_,(Count.mono (sub i)).trans_eq (hb i)⟩
    linarith only [Count.sub (hU i),hh' i,hl i,hb i,hs]
  intro i j hij v hv
  exact (Count.mono (Count.traceMono _ _ (sub j))).trans (hE i j hij v (hU i hv))

end SixVertexEH.Last
end
end

-- Source HScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

variable {q T ρ d : ℝ} {a : ℕ}

theorem rates (hq : 0 < q) (hqr : q ≤ r) (hu : r ≤ Cut.cap) (hm : 0 < m)
    (ht : T*q = 1) :
    5*(q^16*m) < m/4 ∧ q^16*m < q^10*m ∧
    T*(q^16*m) + q^3*m ≤ m/2 ∧ 8*(q^10*m) ≤ r^4*(q^3*m) ∧
    4*(q^16*m) ≤ r^4*m ∧ q^3*m/2 ≤ m/2 := by
  have hs := hqr.trans hu
  have h₁ := hs.trans Cut.capSmall
  have a' (k : ℕ) (hk : 0 < k) : q^k ≤ 1/16 := by
    simpa using Probe.smaller hq hs hk
  have b' (j k : ℕ) (hjk : j < k) := mul_le_mul_of_nonneg_right (Probe.smaller hq hs hjk) hm.le
  have c' (k : ℕ) (hk : 0 < k) := mul_le_mul_of_nonneg_right (a' k hk) hm.le
  have hd : T*(q^16*m) = q^15*m := by rw [show q^16 = q*q^15 by ring,← mul_assoc,← mul_assoc,ht,one_mul]
  have hr := pow_le_pow_left₀ hq.le hqr 4
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [c' 15 (by decide),b' 15 16 (by decide),hm]
  · linarith only [b' 10 16 (by decide),show 0 < q^10*m by positivity]
  · linarith only [hd,c' 15 (by decide),c' 3 (by decide),hm]
  · linarith only [b' 7 10 (by decide),mul_le_mul_of_nonneg_right hr (show 0 ≤ q^3*m by positivity),
      show 0 < q^7*m by positivity]
  · linarith only [b' 4 16 (by decide),mul_le_mul_of_nonneg_right hr hm.le,
      show 0 < q^4*m by positivity]
  · linarith only [c' 3 (by decide),hm]

theorem accuracy (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : T*q = 1)
    (he : 0 < ε) (he' : ε ≤ 2*q) :
    T*(T*ε^40) ≤ (q^16)^2 ∧ ε^10 ≤ q^3/2 := by
  have hq' : q ≤ 1/2^20 := hu.trans (by unfold Cut.cap; norm_num)
  have hq₁ : q ≤ 1 := by linarith only [hq']
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
    have eq : T*(T*ε^40)*q^2 = ε^40 := by
      rw [show T*(T*ε^40)*q^2 = (T*q)^2*ε^40 by ring,ht,one_pow,one_mul]
    rw [eq]
    refine (pow_le_pow_left₀ he.le he' 40).trans ?_
    have hb : 2^40*q^6 ≤ 1 := by
      have h' := (pow_le_pow_of_le_one hq.le hq₁ (by decide : 2 ≤ 6)).trans
        (pow_le_pow_left₀ hq.le hq' 2)
      linarith only [h']
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ q^34)]
  · refine (pow_le_pow_left₀ he.le he' 10).trans ?_
    have hb : 2^10*q^7 ≤ 1/2 := by
      have h' := pow_le_pow_of_le_one hq.le hq₁ (by decide : 1 ≤ 7)
      linarith only [h',hq']
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ q^3)]

end SixVertexEH.Last
end
end

-- Source HWidth.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

variable {q T ρ d : ℝ} {a : ℕ}

theorem many (hr : 0 < r) (hu : r ≤ Cut.cap) (ha : 6 ≤ ((a:ℝ)-1)*ρ)
    (hp : 0 < ρ) (ht : 1/r^a ≤ T) : 4 ≤ r^4 * (r*T)^ρ := by
  have hr₁ := hu.trans Cut.capSmall
  have hb : r^(1-(a:ℝ)) ≤ r*T := by
    rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_natCast]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht hr.le
  have hx : r^(-6:ℝ) ≤ (r*T)^ρ := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hb hp.le)
    rw [← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (by linarith only [ha])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [Real.rpow_neg hr.le,Real.rpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [Probe.smaller hr hu (by decide : 4 < 6),show 0 < r^4 by positivity]

theorem ceilings (he : 0 < ε) (hu : ε ≤ 1) (ht : t = ⌈1/ε⌉₊) :
    0 < (t:ℝ) ∧ 1/ε ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2/ε ∧
    0 < 1/(t:ℝ) ∧ 1/(t:ℝ) ≤ ε ∧ ε ≤ 2*(1/(t:ℝ)) ∧ (t:ℝ)*(1/t) = 1 := by
  have hl : 1/ε ≤ (t:ℝ) := ht ▸ Nat.le_ceil _
  have hp : 0 < (t:ℝ) := (by positivity : 0 < 1/ε).trans_le hl
  have hh : (t:ℝ) ≤ 2/ε := by
    apply le_trans (show (t:ℝ) ≤ 1/ε + 1 by rw [ht]; exact (Nat.ceil_lt_add_one (by positivity)).le)
    field_simp
    linarith
  refine ⟨hp,hl,hh,by positivity,?_,?_,by field_simp⟩
  · rw [div_le_iff₀ hp]; linarith only [(div_le_iff₀ he).mp hl]
  · rw [mul_one_div,le_div_iff₀ hp]; linarith only [(le_div_iff₀ he).mp hh]

theorem width (he : 0 < ε) (her : ε ≤ r) (hu : r ≤ Cut.cap) (hd : 40 ≤ d)
    (ht : 0 < T) (ht' : T ≤ 2/ε) (hn : 1 ≤ ε^d*n) (hm : m = (⌈ε^d*n⌉₊:ℝ)) :
    0 < m ∧ ε^d*n ≤ m ∧ T*m ≤ r*n := by
  have hm' : ε^d*n ≤ m := by rw [hm];exact Nat.le_ceil _
  refine ⟨by linarith only [hm',hn],hm',?_⟩
  have hm₂ : m ≤ 2*(ε^d*n) := by
    rw [hm]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ ε^d*n),hn]
  refine (mul_le_mul_of_nonneg_left hm₂ ht.le).trans ?_
  refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 2*(ε^d*n))).trans ?_
  have hs := her.trans hu
  have hu' := hs.trans Cut.capSmall
  have hd' : ε^d ≤ ε^3 := by
    rw [← Real.rpow_natCast ε 3]
    exact Real.rpow_le_rpow_of_exponent_ge he (by linarith) (by norm_num; linarith)
  have hh : 4*ε^d ≤ r*ε := by
    linarith only [hd',Probe.smaller he hs (by decide : 2 < 3),
      mul_le_mul_of_nonneg_right her he.le,show 0 < ε^2 by positivity]
  rw [div_mul_eq_mul_div,div_le_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]

end SixVertexEH.Last
end
end

-- Source HApply.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Last
open ExactPairs
variable {V : Type} {G S : SimpleGraph V} {v x y p q : V} {t n : ℕ}
  {Z : SimpleGraph (Fin t)} {U B : Fin t → Finset V} {i j : Fin t}
  {X Y : Finset V} {m δ θ r ε w : ℝ}

variable {ρ d : ℝ} {a : ℕ}

theorem fromBlocks {G S : SimpleGraph (Fin n)} {B : Fin t → Finset (Fin n)}
    (hr : 0 < r) (hu : r ≤ Cut.cap) (he : 0 < ε) (her : ε ≤ r) (hd : 40 ≤ d)
    (ht : t = ⌈1/ε⌉₊) (hn : 1 ≤ ε^d*n)
    (hp : Works twin ρ) (hk : 4 ≤ r^4 * (r*t)^ρ) (hg : Avoids G domino)
    (hs : S = G ∨ S = Gᶜ) (hs' : Sparse S r Finset.univ)
    (hb : Blocks Finset.univ B (ε^d*n)) (he' : SmallError G B (ε^40)) :
    RestrictionIn G Finset.univ (r^4) (ε^10*(ε^d*n)) ∨
    LargePair S Finset.univ (ε^10*(ε^d*n)) ((1-4*r)*n) := by
  let q := 1/(t:ℝ)
  let M : ℕ := ⌈ε^d*n⌉₊
  have hu' := (her.trans hu).trans Cut.capSmall
  obtain ⟨ht₀,_,ht',hq,hq',hε,htq⟩ := ceilings he (by linarith) ht
  obtain ⟨hm,hm',hm₂⟩ := width he her hu hd ht₀ ht' hn (show (M:ℝ) = _ from rfl)
  obtain ⟨hacc,hw⟩ := accuracy hq (hq'.trans (her.trans hu)) htq he hε
  obtain ⟨hδ,hθ,hcount,hγ,hfour,hhalf⟩ := rates hq (hq'.trans her) hu hm htq
  have hM (i) : M ≤ (B i).card := Nat.ceil_le.mpr (hb.1 i).2.2
  obtain ⟨Z,P,hP,hsize,herr⟩ := trim ht₀ (by positivity) (Nat.cast_pos.mp hm) hb hM he' hacc
  have hw' : ε^10*(ε^d*n) ≤ q^3*M/2 := by
    linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ ε^d*n by positivity),
      mul_le_mul_of_nonneg_left hm' (show 0 ≤ (1/(t:ℝ))^3 by positivity),
      show q^3*(M:ℝ) = (1/(t:ℝ))^3*M from rfl]
  rcases clean hm (by positivity) hδ hθ hcount hw' hγ hP hsize herr with h|⟨U,h⟩
  · exact .inl h
  by_cases hbig : ∃ v, (∀ i, v ∉ U i) ∧ r*t ≤ sz (mixed S U v)
  · obtain ⟨v,ho,hv⟩ := hbig
    have hrt : 0 < r*t := by positivity
    obtain ⟨I,hI,hc⟩ := h.hom hg ho hs hp (hrt.trans_le hv)
    have hi := (Real.rpow_le_rpow hrt.le hv hp.1.le).trans hI
    exact .inl (h.join (hk.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
      (hw'.trans hhalf) hfour hc)
  push Not at hbig
  have hz : sz (Finset.univ : Finset (Fin n)) = n := by simp [sz]
  right
  simpa only [hz] using h.outside hs' ht₀ hr (hw'.trans hhalf) (by rw [hz]; exact hm₂)
    (fun v ho => (hbig v ho).le)

end SixVertexEH.Last
end
end

-- Source HEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Last

theorem Last.withExponent :
    ∃ D c : ℝ, 4 ≤ D ∧ 0 < c ∧ ∀ y : ℝ, 0 < y → y ≤ c →
    ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∀ S, (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
    RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
      LargePair S Finset.univ (y ^ D * n) ((1 - 4 * y) * n) := by
  obtain ⟨d,c,hd,hc,hg⟩ := thm_15_5
  obtain ⟨ρ,hρ⟩ := twinEH
  obtain ⟨a,ha⟩ := exists_nat_ge (max 8 (6/ρ + 1))
  obtain ⟨ha,ha'⟩ := max_le_iff.mp ha
  have hh : 6 ≤ ((a:ℝ)-1)*ρ := (div_le_iff₀ hρ.1).mp (by linarith only [ha'])
  refine ⟨a*(d+10),min c Cut.cap,by nlinarith,lt_min hc Cut.capPos,?_⟩
  intro y hy hu n hn G hG S hs hs'
  obtain ⟨hyc,hyu⟩ := le_min_iff.mp hu
  have hy₁ : y ≤ 1 := (hyu.trans Cut.capSmall).trans (by norm_num)
  have her : y^a ≤ y := by
    rw [← Real.rpow_natCast]
    simpa using Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by linarith : (1:ℝ) ≤ a)
  have he : 0 < y^a := by positivity
  have hn' : (y^a)^(-d) ≤ (n:ℝ) := by
    rw [← Real.rpow_natCast_mul hy.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hy hy₁ (by linarith only [ha])).trans hn
  have hz : 1 ≤ (y^a)^d*n := by
    rw [Real.rpow_neg he.le,← one_div,div_le_iff₀ (by positivity),mul_comm] at hn'
    exact hn'
  obtain ⟨B,hB,hE⟩ := hg _ he (her.trans hyc) n hn' G hG
  have hw : y^((a:ℝ)*(d+10))*n = (y^a)^10*((y^a)^d*n) := by
    rw [Real.rpow_natCast_mul hy.le,Real.rpow_add he,Real.rpow_ofNat]
    ring
  rw [hw]
  exact fromBlocks hy hyu he her hd rfl hz hρ (many hy hyu hh hρ.1 (Nat.le_ceil _)) hG hs hs' hB hE

/-- Lemma 16.1. The final two outcomes for a domino-free host. -/
theorem lem_16_1 :
    ∃ D c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → y ≤ c →
    ∀ n : ℕ, y ^ (-D) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G domino →
    ∀ S, (S = G ∨ S = Gᶜ) → Sparse S y Finset.univ →
    RestrictionIn G Finset.univ (y ^ 4) (y ^ D * n) ∨
      LargePair S Finset.univ (y ^ D * n) ((1 - 4 * y) * n) := by

  obtain ⟨D,c,_,hh⟩ := Last.withExponent
  exact ⟨D,c,hh⟩

/-- Theorem 12.1. The domino has the Erdős–Hajnal property. -/
theorem thm_12_1 : EH domino := by

  obtain ⟨D,c,hD,hc,hh⟩ := Last.withExponent
  apply lem_3_3 domino 4 D
  refine ⟨le_rfl,hD,c,hc,?_⟩
  intro y hy hu n hn G hg S hs hs'
  exact (hh y hy hu n hn G hg S hs hs').imp_right Or.inr

theorem classificationSufficient {V : Type} [Fintype V] (H : SimpleGraph V)
    (hn : Fintype.card V = 6)
    (ok : (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA))) : EH H :=
  Reduction.sufficientOfDomino H hn thm_12_1 ok

end SixVertexEH
end
end
