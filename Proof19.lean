import Proof18

-- Source TOverlap.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}

variable {R : Finset V} {t : ℕ}

theorem rowScale (hq : 0 < q) (hu : q ≤ cap) (ht : (t:ℝ) ≤ q^(-(1/8:ℝ)))
    (hs : 1 ≤ (q^(1/8:ℝ))^3*sz R) :
    q^(1/8:ℝ) ≤ 1/32 ∧ (t:ℝ)*(q^(1/8:ℝ))^2 ≤ 1 ∧ 2*t ≤ R.card := by
  let z := q^(1/8:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/32 := by
    have h : q^(1/8:ℝ) ≤ 1/16 * q^(1/16:ℝ) := decay hq hu (by norm_num)
    exact h.trans ((mul_le_mul_of_nonneg_left (tiny hq hu (by norm_num)) (by norm_num)).trans
      (by norm_num))
  have ht' : (t:ℝ)*z ≤ 1 := by
    rw [Real.rpow_neg hq.le,← one_div] at ht
    exact (le_div_iff₀ hz).mp ht
  have ht₂ : (t:ℝ)*z^2 ≤ 1 :=
    (show (t:ℝ)*z^2 ≤ z by linarith only [mul_le_mul_of_nonneg_right ht' hz.le]).trans
      (hz'.trans (by norm_num))
  refine ⟨hz',ht₂,?_⟩
  have ht₃ : 2*(t:ℝ) ≤ sz R := by
    apply le_of_mul_le_mul_left _ (show 0 < z^3 by positivity)
    apply le_trans _ hs
    linarith only [mul_le_mul_of_nonneg_right ht₂ hz.le,hz']
  unfold sz at ht₃
  exact_mod_cast ht₃

theorem privateRows (ha : 0 < sz A) (hb : 0 < sz B) (hq : 0 < q) (hu : q ≤ cap)
    (ht : 1 ≤ t) (ht' : (t:ℝ) ≤ q^(-(1/8:ℝ))) (hy : Y ⊆ B)
    (h : Rows G A B X Y q) : ∃ S ⊆ X, S.card = t ∧
      ∀ a ∈ S, q^2/2 * sz B ≤ sz (Cover.priv G Y S a) := by
  obtain ⟨R,hr,hs,hd,hf⟩ := h
  let z := q^(1/8:ℝ)
  have hrow (a) (h : a ∈ R) : 0 < (degIn G a Y:ℝ) :=
    lt_of_lt_of_le (by positivity) (hd a h).1
  have hcol (b) (hb : b ∈ Y) : (degIn G b R:ℝ) ≤ z^3 * sz R := by
    have hl : trace G b R ⊆ R.filter (fun a => b ∈ trace G a Y) := by
      intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,Finset.mem_filter.mpr ⟨hb,he.symm⟩⟩
    refine ((Count.mono hl).trans (hf b (hy hb))).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (show 0 ≤ z^3 by unfold z; positivity))
    unfold z
    rw [Real.sqrt_eq_rpow,← mul_assoc,← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq,
      show (1/8:ℝ) * ↑(3:ℕ) + 1/8 = 1/2 by norm_num]
  have hr' := Count.nonempty (lt_of_lt_of_le (by positivity) hs)
  obtain ⟨a,ha'⟩ := hr'
  obtain ⟨b,hb'⟩ := Count.nonempty (X:=trace G a Y) (hrow a ha')
  obtain ⟨hb',he⟩ := Finset.mem_filter.mp hb'
  have hs' : 1 ≤ z^3 * sz R := by
    have h₁ : 1 ≤ degIn G b R :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha',he.symm⟩⟩
    exact le_trans (by exact_mod_cast h₁ : (1:ℝ) ≤ degIn G b R) (hcol b hb')
  obtain ⟨hz,htz,htr⟩ := rowScale hq hu ht' hs'
  obtain ⟨S,hS,hc,hp⟩ := Peel.retain (by positivity) hz ht htz htr hcol hrow
  refine ⟨S,hS.trans hr,hc,?_⟩
  intro v hv
  refine le_trans ?_ (hp v hv)
  change q^2/2 * sz B ≤ sz (trace G v Y) / 2
  linarith only [(hd v (hS hv)).1]

end SixVertexEH.Cut
end
end

-- Source TPrivate.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}

variable {S : Finset V} {g : Fin k → V}

theorem privateBlocks (hd : Disjoint A B) (hs : S ⊆ A) (hy : Y ⊆ B)
    (hk : S.card = k) (hr : 0 < r) (hw : ∀ a ∈ S, r ≤ sz (Cover.priv G Y S a)) :
    ∃ (P : Fin k → Finset V) (g : Fin k → V),
      Blocks B P r ∧ Handles G P g ∧ ∀ i, g i ∈ A := by
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hk)).symm
  let g := fun i => (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hf (i) : g i ∈ S := (e i).property
  let P := fun i => Cover.priv G Y S (g i)
  have hp (i) : P i ⊆ B := (Finset.filter_subset _ _).trans hy
  refine ⟨P,g,⟨fun i => ⟨hp i,Count.nonempty (hr.trans_le (hw _ (hf i))),hw _ (hf i)⟩,
    fun i j hij => Cover.privDisjoint (hf j) (hg.ne hij)⟩,⟨hg,?_⟩,fun i => hs (hf i)⟩
  intro i j
  refine ⟨fun h => Finset.disjoint_left.mp hd (hs (hf i)) (hp j h),?_⟩
  intro v hv
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hv
  refine ⟨fun h => ?_,?_⟩
  · by_contra hne
    exact hb _ (hf i) (hg.ne hne) h
  rintro rfl
  exact ha

theorem privateComplete (hg : Avoids G domino) (hd : Distinguishes G A B u v)
    (huv : G.Adj u v) (hp : Blocks B P r) (hh : Handles G P g) (hf : ∀ i, g i ∈ A)
    (hij : i ≠ j) (hn : ¬ G.Adj (g i) (g j)) : CompleteTo G (P i) (P j) := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := hd
  intro a ha b hb
  have ha' := (hp.1 i).1 ha
  have hb' := (hp.1 j).1 hb
  have hia := ((hh.2 i i).2 a ha).mpr rfl
  have hjb := ((hh.2 j j).2 b hb).mpr rfl
  have hib : ¬ G.Adj (g i) b := fun h => hij (((hh.2 i j).2 b hb).mp h)
  have hja : ¬ G.Adj (g j) a := fun h => hij.symm (((hh.2 j i).2 a ha).mp h)
  by_contra hab
  exact Dom.forbidden hg (h₁ _ (hf i)) (h₂ _ ha') huv (h₂ _ hb') (h₁ _ (hf j)) hia
    (fun h => h₄ _ (hf i) h.symm) hib hn (h₃ _ ha').symm hab (fun h => hja h.symm)
    (h₃ _ hb') (h₄ _ (hf j)) hjb.symm

theorem privateError (hg : Avoids G domino) (hd : Distinguishes G A B u v)
    (huv : G.Adj u v) (hp : Blocks B P r) (hh : Handles G P g) (hf : ∀ i, g i ∈ A)
    (hx : 0 ≤ x) (hx' : (k:ℝ)^(1/1000:ℝ) ≤ (k:ℝ)^(3/10:ℝ))
    (hs : ∃ S : Finset (Fin k), (k:ℝ)^(3/10:ℝ) ≤ sz S ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj (g i) (g j) → Anticomplete G (P i) (P j)) :
    ErrorSub G P ((k:ℝ)^(1/1000:ℝ)) 1 x := by
  obtain ⟨S,hs,he⟩ := hs
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ι : Fin S.card ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hi (i) : ι i ∈ S := (e i).property
  refine ⟨S.card,hx'.trans hs,ι,P ∘ ι,fun i => ⟨by rfl,(hp.1 _).2.1,by simp⟩,?_⟩
  intro i j hij
  apply Dom.zeroBoth hx
  by_cases h : G.Adj (g (ι i)) (g (ι j))
  · exact Or.inr (he _ (hi i) _ (hi j) h)
  exact Or.inl (privateComplete (P:=P) hg hd huv hp hh hf (ι.injective.ne hij) h)

end SixVertexEH.Cut
end
end

-- Source TPresent.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


theorem privateWidth {L : ℕ} (hq : 0 < q) (hu : q ≤ cap) (hl : 10 ≤ L) :
    q^(312*L) ≤ (q^L)^3 * (q^2/2) := by
  have h₁ := hu.trans capSmall
  have h₂ : q^(312*L) ≤ q^(L*3+3) :=
    pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  rw [pow_add,pow_mul q L 3] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg q),sq_nonneg q]

set_option maxHeartbeats 600000 in
theorem present {L : ℕ} (hl : 10 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ c ≤ cap ∧ ∀ q : ℝ, 0 < q → q ≤ c →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B u v,
        Distinguishes G A B u v → G.Adj u v →
        ∀ X Y, X ⊆ A → Y ⊆ B → Rows G A B X Y q → Prize G A B L q := by
  obtain ⟨d,hd⟩ := cor_12_4
  obtain ⟨c,hc,hc',hd'⟩ := cutoff d
  refine ⟨c,hc,hc',?_⟩
  intro q hq hcq n G hg A B u v h hv X Y hx hy hr
  have hu := hcq.trans hc'
  have hq' := hd' q hq hcq
  let t := ⌊q^(-(1/8:ℝ))⌋₊
  obtain ⟨htd,htl,htu⟩ := floorBounds hq hu hq' (by norm_num : (1:ℝ)/50000 ≤ 1/8)
  have h₁ : (1:ℝ) ≤ t := by
    apply le_trans _ htl
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have ht : 1 ≤ t := by exact_mod_cast h₁
  have ht₀ : (0:ℝ) < t := by linarith
  have ha := Count.pos h.1
  have hb := Count.pos h.2.1
  obtain ⟨S,hs,hs',hs''⟩ := privateRows ha hb hq hu ht htu hy hr
  obtain ⟨P,g,hp,hh,hf⟩ := privateBlocks h.2.2.1 (hs.trans hx) hy hs' (by positivity) hs''
  have hz : q^L ≤ 1/(t:ℝ)^16 := by
    rw [← Real.rpow_natCast]
    apply reciprocal hq hu ht₀ htu
    have : (10:ℝ) ≤ L := by exact_mod_cast hl
    push_cast
    linarith
  have hh' := hd t htd (q^L) (by positivity) hz n G hg P g (univBlocks hp) hh
  have he : ErrorSub G P ((t:ℝ)^(1/1000:ℝ)) ((q^L)^3) (q^L) := by
    by_cases hbig : ∃ S : Finset (Fin t), (t:ℝ)^(1/10:ℝ) ≤ sz S ∧ G.IsClique (g '' (S : Set (Fin t)))
    · obtain ⟨k,hk,ι,U,hu',he⟩ := hh'.1 hbig
      refine ⟨k,hk,ι,U,hu',?_⟩
      intro i j hij
      rcases he with he|he
      · exact Dom.zeroBoth (by positivity) (Or.inl (he hij))
      exact (min_le_left _ _).trans (he hij)
    have h₂ : (t:ℝ)^(1/1000:ℝ) ≤ (t:ℝ)^(3/10:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    have h₃ : (q^L)^3 ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ hq.le ((hu.trans capSmall).trans (by norm_num)))
    exact Dom.weakenError (privateError hg h hv hp hh hf (by positivity : 0 ≤ q^L)
      h₂ (hh'.2 hbig)) le_rfl h₃ le_rfl
  have hw := privateWidth hq hu hl
  have hlen := lengthBound hq hu htl (by norm_num : (1:ℝ)/10^7 ≤ 1/1000)
  exact ⟨B,Or.inr rfl,Or.inl (toError hp (Dom.weakenError he hlen le_rfl le_rfl)
    (by positivity) hw)⟩

end SixVertexEH.Cut
end
end

-- Source TEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


theorem enlarge (h : TrimCut G A B p x) (hp : p ≤ q) : TrimCut G A B q x := by
  obtain ⟨X,Y,⟨hx,hy,hx',hy'⟩,he⟩ := h
  exact ⟨X,Y,⟨hx,hy,hx'.trans (mul_le_mul_of_nonneg_right hp (Count.nn A)),
    hy'.trans (mul_le_mul_of_nonneg_right hp (Count.nn B))⟩,he⟩

end SixVertexEH.Cut
namespace SixVertexEH

/-- Theorem 13.4. Low density in G for either adjacency of the distinguishing pair. -/
theorem thm_13_4 :
    let L : ℕ := 10 ^ 6
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B u v,
    Distinguishes G A B u v → density G A B ≤ p →
    TrimCut G A B (3 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧
      (ErrorIn G S (q ^ (-(1 : ℝ) / 10 ^ 13)) (q ^ (312 * L)) (q ^ L) ∨
        SparsePart Gᶜ S (q ^ (312 * L)) (q ^ L)) := by
  intro L
  have hl : 10 ≤ L := by norm_num [L]
  obtain ⟨c,hc,hc',h₁⟩ := Cut.absent hl
  obtain ⟨d,hd,_,h₂⟩ := Cut.present hl
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro p hp hp' x hx _ n G hg A B u v h he
  obtain ⟨hp₁,hp₂⟩ := le_min_iff.mp hp'
  have hp₃ := hp₁.trans hc'
  have ha := Count.pos h.1
  have hb := Count.pos h.2.1
  have he' := (Count.densityIff ha hb).mp he
  have hw : 2*p^(1/8:ℝ) ≤ 3*p^(1/8:ℝ) := by linarith [Real.rpow_nonneg hp.le (1/8:ℝ)]
  by_cases hv : G.Adj u v
  · obtain ⟨X,Y,ht,hout⟩ := Cut.descent (Cut.Rows G A B) ha hb hp₃ hx (by norm_num)
      he' (Cut.rowStep G ha hb)
    rcases hout with hcut|⟨q,hq,hq',hr⟩
    · exact Or.inl (Cut.enlarge ⟨X,Y,ht,hcut⟩ hw)
    exact Or.inr ⟨q,hq,hq',h₂ q (by linarith) (hq'.trans hp₂) n G hg A B u v h hv X Y
      ht.1 ht.2.1 hr⟩
  rcases Cut.extract L hp₃ hx hg h hv he' with hcut|⟨q,hq,hq',hr⟩
  · have ht : p^(1/4:ℝ) ≤ p^(1/8:ℝ) := Real.rpow_le_rpow_of_exponent_ge hp
      ((hp₃.trans Cut.capSmall).trans (by norm_num)) (by norm_num)
    exact Or.inl (Cut.enlarge hcut (by linarith only [ht,hw]))
  exact Or.inr ⟨q,hq,hq',h₁ q (by linarith) (hq'.trans hp₁) n G hg A B hr⟩

end SixVertexEH
end
end

-- Source MBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- A blockade of actual length k, with no edges between distinct blocks. -/
def AntiIn (G : SimpleGraph V) (A : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ X : Fin k → Finset V, Blocks A X w ∧ Pairwise (fun i j => Anticomplete G (X i) (X j))

/-- A blockade of actual length k with all pair densities bounded above. -/
def ThinIn (G : SimpleGraph V) (A : Finset V) (k : ℕ) (w x : ℝ) : Prop :=
  ∃ X : Fin k → Finset V, Blocks A X w ∧ Pairwise (fun i j => density G (X i) (X j) ≤ x)

namespace Low
open Cut
variable {q z : ℝ} {n : ℕ}

theorem rootSmall (hq : 0 < q) (hu : q ≤ cap) :
    q^(1/16:ℝ) ≤ 1/1000000 := by
  have ht := tiny hq hu (le_refl (1/160:ℝ))
  have hl := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) ht 10
  rw [← Real.rpow_mul_natCast hq.le,show (1/160:ℝ)*↑(10:ℕ) = 1/16 by norm_num] at hl
  exact hl.trans (by norm_num)

theorem rootEq (hq : 0 < q) :
    let z := q^(1/16:ℝ)
    q^(1/8:ℝ) = z^2 ∧ q^(1/4:ℝ) = z^4 ∧ Real.sqrt q = z^8 ∧ q = z^16 ∧
      q^(-(1:ℝ)/16) = 1/z := by
  dsimp only
  rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_mul_natCast hq.le,
    ← Real.rpow_mul_natCast hq.le,← Real.rpow_mul_natCast hq.le,Real.sqrt_eq_rpow,
    show -(1:ℝ)/16 = -(1/16:ℝ) by norm_num,Real.rpow_neg hq.le,one_div]
  norm_num

theorem ceilBound (hz : 0 < z) (hu : z ≤ 1/1000000) :
    1 ≤ ⌈1/z⌉₊ ∧ (⌈1/z⌉₊:ℝ) * z ≤ 2 := by
  have h := Nat.le_ceil (1/z)
  have hp : 0 < (⌈1/z⌉₊:ℝ) := lt_of_lt_of_le (by positivity) h
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 1/z by positivity)
  exact ⟨Nat.cast_pos.mp hp,by
    have h' := mul_le_mul_of_nonneg_right ht.le hz.le
    rw [add_mul,div_mul_cancel₀ _ hz.ne'] at h'
    linarith⟩

theorem intervals (hz : 0 < z) (hu : z ≤ 1/1000000) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) * z^2 ≤ 1 ∧ 1 ≤ z^32 * (101/100:ℝ)^K := by
  let j := ⌈100/z⌉₊
  have hj : 100/z ≤ (j:ℝ) := Nat.le_ceil _
  have hj' : 100 ≤ j*z := (div_le_iff₀ hz).mp hj
  have hj₀ : 0 < (j:ℝ) := lt_of_lt_of_le (by positivity) hj
  have h₀ : 0 < j := Nat.cast_pos.mp hj₀
  refine ⟨32*j,by omega,?_,?_⟩
  · have ht : (j:ℝ) * z ≤ 101 := by
      have ht := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (show 0 ≤ 100/z by positivity)).le hz.le
      rw [add_mul,div_mul_cancel₀ _ hz.ne'] at ht
      unfold j
      linarith only [ht,hu]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ht hz.le,hu]
  have hh : 1 + j*(1/100:ℝ) ≤ (101/100:ℝ)^j := by
    rw [show (101/100:ℝ) = 1/100 + 1 by norm_num]
    linarith only [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100) j]
  have h₁ : 1 ≤ z*(101/100:ℝ)^j := by
    linarith only [hj',hz,mul_le_mul_of_nonneg_left hh hz.le]
  rw [Nat.mul_comm 32 j,pow_mul,← mul_pow]
  exact one_le_pow₀ h₁

end Low
end SixVertexEH
end
end

-- Source MGroup.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


theorem coverIntervals {a b : ℝ} (hb : a ≤ b) (hk : 0 < k)
    (hh : b ≤ a*(101/100:ℝ)^k) :
    ∃ i < k, a*(101/100:ℝ)^i ≤ b ∧ b ≤ 101/100 * (a*(101/100:ℝ)^i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hl : a*(101/100:ℝ)^k ≤ b
    · exact ⟨k,by omega,hl,by rw [pow_succ] at hh; linarith only [hh]⟩
    have hk' : 0 < k := Nat.pos_of_ne_zero (fun he => hl (by simpa [he] using hb))
    obtain ⟨i,hi,h⟩ := ih hk' (le_of_not_ge hl)
    exact ⟨i,by omega,h⟩

theorem pigeon (F : V → ℝ) (hz : 0 < z) (hu : z ≤ 1/1000000)
    (hm : 0 < m) (hr : z^2 * sz A ≤ sz R)
    (h : ∀ a ∈ R, z^32 * m ≤ F a ∧ F a ≤ m) :
    ∃ S ⊆ R, z^4 * sz A ≤ sz S ∧ ∃ w : ℝ, z^32 * m ≤ w ∧
      ∀ a ∈ S, w ≤ F a ∧ F a ≤ 101/100 * w := by
  obtain ⟨k,hk,hk',hk''⟩ := intervals hz hu
  let w := fun i : ℕ => z^32 * m * (101/100:ℝ)^i
  let D := fun i => R.filter (fun a => w i ≤ F a ∧ F a ≤ 101/100 * w i)
  have hc : R ⊆ (Finset.range k).biUnion D := by
    intro a ha
    obtain ⟨hl,ht⟩ := h a ha
    obtain ⟨i,hi,hw⟩ := coverIntervals hl hk
      (by linarith only [ht,mul_le_mul_of_nonneg_right hk'' hm.le])
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨ha,hw⟩⟩
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image (Finset.range k) (fun i => sz (D i))
    ⟨0,Finset.mem_range.mpr hk⟩
  have hv : sz R ≤ k*sz (D i) := by
    refine ((Count.mono hc).trans (Count.biBound ..)).trans ((Finset.sum_le_sum hi').trans_eq ?_)
    simp
  refine ⟨D i,Finset.filter_subset _ _,?_,w i,?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  · have h₁ := mul_le_mul_of_nonneg_right hk' (Count.nn (D i))
    have h₂ := mul_le_mul_of_nonneg_left (hr.trans hv) (sq_nonneg z)
    linarith only [h₁,h₂]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

end SixVertexEH.Low
end
end

-- Source MGreedy.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


/-- Select ordered pairs. A diagonal pair represents a single center.
All four cross relations hold between different choices. -/
def Separated (E : V → V → Prop) (f g : Fin k → V) :=
  ∀ i j, i ≠ j → E (f i) (f j) ∧ E (f i) (g j) ∧ E (g i) (f j) ∧ E (g i) (g j)

set_option maxHeartbeats 500000 in
theorem greedy (P E : V → V → Prop) (sym : ∀ a b, E a b → E b a)
    (hm : 0 ≤ m) (step : ∀ S ⊆ R, ∀ a ∈ R, ∃ T ⊆ S, sz S - sz T ≤ m ∧ ∀ b ∈ T, E a b)
    (k : ℕ) (hs : S ⊆ R) :
    (∃ f g : Fin k → V, (∀ i, f i ∈ S ∧ g i ∈ S ∧ P (f i) (g i)) ∧ Separated E f g) ∨
    ∃ T ⊆ S, sz S - sz T ≤ 2*k*m ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ P a b := by
  induction k generalizing S with
  | zero => exact Or.inl ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, P a b
    case neg =>
      push Not at h
      exact Or.inr ⟨S,by rfl,by rw [sub_self]; positivity,h⟩
    obtain ⟨a,ha,b,hb,hp⟩ := h
    obtain ⟨U,hu,hl,he⟩ := step S hs a (hs ha)
    obtain ⟨W,hw,hl',he'⟩ := step U (hu.trans hs) b (hs hb)
    have hw' := hw.trans hu
    rcases ih (hw'.trans hs) with ⟨f,g,hf,hg⟩|⟨T,ht,hl'',ht'⟩
    · let F : Fin (k+1) → V := Fin.cons a f
      let G : Fin (k+1) → V := Fin.cons b g
      have hf₀ : F 0 = a := rfl
      have hg₀ : G 0 = b := rfl
      have hf₁ (i) : F (Fin.succ i) = f i := by simp [F]
      have hg₁ (i) : G (Fin.succ i) = g i := by simp [G]
      have e₁ (i) := he _ (hw (hf i).1)
      have e₂ (i) := he _ (hw (hf i).2.1)
      have e₃ (i) := he' _ (hf i).1
      have e₄ (i) := he' _ (hf i).2.1
      refine Or.inl ⟨F,G,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨ha,hb,hp⟩
        | succ i =>
          rw [hf₁,hg₁]
          exact ⟨hw' (hf i).1,hw' (hf i).2.1,(hf i).2.2⟩
      intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [hf₀,hg₀,hf₁,hg₁]
      · exact (hij rfl).elim
      · exact ⟨e₁ _,e₂ _,e₃ _,e₄ _⟩
      · exact ⟨sym _ _ (e₁ _),sym _ _ (e₃ _),sym _ _ (e₂ _),sym _ _ (e₄ _)⟩
      exact hg _ _ (fun h => hij (congrArg Fin.succ h))
    refine Or.inr ⟨T,ht.trans hw',?_,ht'⟩
    rw [Nat.cast_succ]
    linarith only [hl,hl',hl'']

end SixVertexEH.Low
end
end

-- Source MIncidence.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


structure Group (J : SimpleGraph V) (Y R : Finset V) (w z : ℝ) : Prop where
  pos : 0 < w
  lower : ∀ a ∈ R, w ≤ sz (trace J a Y)
  upper : ∀ a ∈ R, sz (trace J a Y) ≤ 101/100 * w
  col : ∀ b ∈ Y, (degIn J b R:ℝ) ≤ z^4 * sz R

theorem groupRows (hb : 0 < sz B) (hq : 0 < q) (hu : q ≤ cap)
    (hy : Y ⊆ B) (h : Rows J A B X Y q) :
    ∃ R ⊆ X, q^(1/4:ℝ) * sz A ≤ sz R ∧ ∃ w : ℝ, q^2 * sz B ≤ w ∧
      Group J Y R w (q^(1/16:ℝ)) := by
  obtain ⟨T,ht,hs,hd,hf⟩ := h
  let z := q^(1/16:ℝ)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := rootEq hq
  have he : z^32 = q^2 := by
    rw [h₄,← pow_mul]
  rw [h₁] at hs
  have hu' : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr ((hu.trans capSmall).trans (by norm_num))
  have aux (a) (ha : a ∈ T) : z^32 * sz B ≤ sz (trace J a Y) ∧ sz (trace J a Y) ≤ sz B := by
    rw [he]
    exact ⟨(hd a ha).1,(hd a ha).2.trans (mul_le_of_le_one_left hb.le hu')⟩
  obtain ⟨R,hr,hr',w,hw,hw'⟩ := pigeon _ hz (rootSmall hq hu) hb hs aux
  rw [he] at hw
  rw [h₂]
  refine ⟨R,hr.trans ht,hr',w,hw,lt_of_lt_of_le (by positivity) hw,fun a h => (hw' a h).1,
    fun a h => (hw' a h).2,?_⟩
  intro b hb'
  have hl : trace J b R ⊆ T.filter (fun a => b ∈ trace J a Y) := by
    intro a ha
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hr ha,Finset.mem_filter.mpr ⟨hb',he.symm⟩⟩
  refine ((Count.mono hl).trans (hf b (hy hb'))).trans ?_
  rw [h₃]
  exact (show z^8*sz A = z^4*(z^4*sz A) by ring).le.trans
    (mul_le_mul_of_nonneg_left hr' (by positivity))

def Light (J : SimpleGraph V) (Y : Finset V) (r : ℝ) (a b : V) :=
  sz (trace J a Y ∩ trace J b Y) ≤ r

theorem lightSym (h : Light J Y r a b) : Light J Y r b a := by
  unfold Light at *
  rwa [Finset.inter_comm]

theorem lightStep (hz : 0 < z) (h : Group J Y R w z) (hs : S ⊆ R) (ha : a ∈ R) :
    ∃ T ⊆ S, sz S - sz T ≤ 3000*z^3*sz R ∧ ∀ b ∈ T, Light J Y (z*w/2000) a b := by
  have hw := h.pos
  have he := Count.upperSubset (Count.traceSub J a Y) h.col
  rw [Count.swap] at he
  have h₁ : (cross J S (trace J a Y):ℝ) ≤ 3000*z^3*sz R * (z*w/2000) := by
    apply ((Count.crossMono J hs _).trans he).trans
    have hr := Count.nn R
    apply (mul_le_mul_of_nonneg_right (h.upper a ha) (by positivity : 0 ≤ z^4*sz R)).trans
    linarith only [show 0 ≤ z^4 * w * sz R by positivity]
  obtain ⟨T,ht,ht',hf⟩ := Count.truncate (by positivity) h₁
  refine ⟨T,ht,by linarith only [ht'],?_⟩
  intro b hb
  apply le_trans _ (hf b hb)
  apply Count.mono (Y:=trace J b (trace J a Y))
  intro c hc
  obtain ⟨hc,hc'⟩ := Finset.mem_inter.mp hc
  exact Finset.mem_filter.mpr ⟨hc,(Finset.mem_filter.mp hc').2⟩

theorem lightCost (hz : 0 < z) (hu : z ≤ 1/1000000) (hk : (k:ℝ)*z ≤ 2) (R : Finset V) :
    2*(k:ℝ)*(3000*z^3*sz R) ≤ sz R / 8 := by
  have hr := Count.nn R
  have h₁ : 12000*z^2 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_right hu hz.le]
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ z^2*sz R by positivity),
    mul_le_mul_of_nonneg_right h₁ hr]

end SixVertexEH.Low
end
end

-- Source MTriangle.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


theorem nc (h : J.Adj a b) : ¬Jᶜ.Adj a b := by
  rw [compl_adj]
  exact fun he => he.2 h

theorem cc (h : ¬ J.Adj a b) (h' : J.Adj c b) (hn : ¬ J.Adj c a) :
    Jᶜ.Adj a b := by
  rw [compl_adj]
  exact ⟨fun he => hn (he.symm ▸ h'),h⟩

/-- In the complement the cycle c,d,b,f,a,e,c has sole chord cf. -/
theorem triangles (hg : Avoids Jᶜ domino)
    (hab : J.Adj a b) (hac : J.Adj a c) (hbc : J.Adj b c)
    (hde : J.Adj d e) (hdf : J.Adj d f) (hef : J.Adj e f)
    (had : J.Adj a d) (hbe : J.Adj b e)
    (hae : ¬J.Adj a e) (haf : ¬J.Adj a f) (hbd : ¬J.Adj b d)
    (hbf : ¬J.Adj b f) (hcd : ¬J.Adj c d) (hce : ¬J.Adj c e) (hcf : ¬J.Adj c f) : False := by
  have h₁ : Jᶜ.Adj c d := cc hcd hde.symm (fun h => hce h.symm)
  have h₂ : Jᶜ.Adj c f := cc hcf hdf (fun h => hcd h.symm)
  have h₃ : Jᶜ.Adj c e := cc hce hde (fun h => hcd h.symm)
  have h₄ : Jᶜ.Adj d b := cc (fun h => hbd h.symm) hbc.symm hcd
  have h₅ : Jᶜ.Adj b f := (cc (fun h => hbf h.symm) hbc.symm hcf).symm
  have h₆ : Jᶜ.Adj f a := cc (fun h => haf h.symm) hac.symm hcf
  have h₇ : Jᶜ.Adj a e := (cc (fun h => hae h.symm) hac.symm hce).symm
  exact Dom.forbidden hg h₁ (nc hbc.symm) h₂ (nc hac.symm) h₃ h₄ (nc hdf)
    (nc had.symm) (nc hde) h₅ (nc hab.symm) (nc hbe) h₆ (nc hef.symm) h₇

theorem exclusive (hg : Avoids Jᶜ domino) (h : Distinguishes J A B u v)
    (hn : ¬J.Adj u v) (ha : a ∈ A) (hb : b ∈ A) (he : J.Adj a b) :
    Anticomplete J (trace J a B \ trace J b B) (trace J b B \ trace J a B) := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  intro c hc d hd hed
  obtain ⟨hc,hc'⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨hd,hd'⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨hc,hac⟩ := Finset.mem_filter.mp hc
  obtain ⟨hd,hbd⟩ := Finset.mem_filter.mp hd
  exact triangles hg he (h₁ _ ha).symm (h₁ _ hb).symm hed (h₃ _ hc).symm (h₃ _ hd).symm
    hac hbd (fun e => hd' (Finset.mem_filter.mpr ⟨hd,e⟩)) (fun e => h₄ _ ha e.symm)
    (fun e => hc' (Finset.mem_filter.mpr ⟨hc,e⟩)) (fun e => h₄ _ hb e.symm) (h₂ _ hc)
    (h₂ _ hd) hn

end SixVertexEH.Low
end
end

-- Source MUnique.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


def Good (J : SimpleGraph V) (Y : Finset V) (w : ℝ) (a b : V) :=
  J.Adj a b ∧ w/100 ≤ sz (trace J a Y \ trace J b Y) ∧
    w/100 ≤ sz (trace J b Y \ trace J a Y)

variable {F H : Fin k → V}

theorem uniqueColumns (hz : 0 < z) (hw : 0 < w) (hk : (k:ℝ)*z ≤ 2)
    (hp : ∀ i, Good J Y w (F i) (H i)) (he : Separated (Light J Y (z*w/2000)) F H)
    (i : Fin k) :
    ∃ U ⊆ Y, w/200 ≤ sz U ∧ ∀ b ∈ U, J.Adj (F i) b ∧ ¬J.Adj (H i) b ∧
      ∀ j, i ≠ j → ¬J.Adj (F j) b ∧ ¬J.Adj (H j) b := by
  let X := trace J (F i) Y
  let S := X \ trace J (H i) Y
  let T := Finset.univ.erase i
  let D := fun j => (X ∩ trace J (F j) Y) ∪ (X ∩ trace J (H j) Y)
  have hd (j) (hj : j ∈ T) : sz (D j) ≤ 2*(z*w/2000) := by
    have hh := he i j (Finset.mem_erase.mp hj).1.symm
    exact (Count.unionBound _ _).trans ((add_le_add hh.1 hh.2.1).trans_eq (by ring))
  have hc : sz (T.biUnion D) ≤ w/500 := by
    have ht : (T.card:ℝ) ≤ k := by
      exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin k)
    apply ((Count.biBound T D).trans (Finset.sum_le_sum hd)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(z*w/2000))).trans
    linarith only [mul_le_mul_of_nonneg_right hk hw.le]
  have hs : S ⊆ X := Finset.sdiff_subset
  refine ⟨S \ T.biUnion D,Finset.sdiff_subset.trans (hs.trans (Count.traceSub ..)),?_,?_⟩
  · have hh : S ⊆ (S \ T.biUnion D) ∪ T.biUnion D := by
      intro b hb
      by_cases h : b ∈ T.biUnion D
      · exact Finset.mem_union_right _ h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,h⟩)
    have h₁ := (Count.mono hh).trans (Count.unionBound _ _)
    have h₂ : w/100 ≤ sz S := (hp i).2.1
    linarith only [hc,h₁,h₂,hw]
  intro b hb
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hb
  refine ⟨hf,fun h => hb' (Finset.mem_filter.mpr ⟨hy,h⟩),?_⟩
  intro j hij
  have hj : j ∈ T := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hx : b ∈ X := Finset.mem_filter.mpr ⟨hy,hf⟩
  exact ⟨fun h => hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_left _
    (Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨hy,h⟩⟩)⟩),
    fun h => hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_right _
    (Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨hy,h⟩⟩)⟩)⟩

end SixVertexEH.Low
end
end

-- Source MAnti.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}

variable {F H : Fin k → V}

theorem antiColumns (hg : Avoids Jᶜ domino) (h : Distinguishes J A B u v) (huv : J.Adj u v)
    (hy : Y ⊆ B) (hz : 0 < z) (hw : 0 < w) (hk : (k:ℝ)*z ≤ 2)
    (hp : ∀ i, F i ∈ A ∧ H i ∈ A ∧ Good J Y w (F i) (H i))
    (he : Separated (Light J Y (z*w/2000)) F H)
    (hl : l ≤ w/200) : AntiIn J B k l := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  choose U hs hd hf using uniqueColumns hz hw hk (fun i => (hp i).2.2) he
  refine ⟨U,⟨fun i => ⟨(hs i).trans hy,Count.nonempty (lt_of_lt_of_le (by positivity) (hd i)),
    hl.trans (hd i)⟩,?_⟩,?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ ha hb => ((hf i _ ha).2.2 j hij).1 (hf j _ hb).1
  intro i j hij a ha b hb hab
  have ha' := hy (hs i ha)
  have hb' := hy (hs j hb)
  obtain ⟨hr,ht,hp'⟩ := hp i
  obtain ⟨hb₁,hb₂⟩ := (hf j b hb).2.2 i hij.symm
  exact triangles hg (h₁ _ hr) (h₁ _ ht) hp'.1 (h₃ _ ha') (h₃ _ hb') hab huv
    (hf i a ha).1 (h₂ _ ha') (h₂ _ hb') (fun e => h₄ _ hr e.symm) hb₁
    (fun e => h₄ _ ht e.symm) (hf i a ha).2.1 hb₂

theorem wideColumn (hq : 0 < q) (hu : q ≤ cap) (hw : q^2*sz B ≤ w) :
    q^20020*sz B ≤ w/200 := by
  have h₁ : q ≤ 1/200 := hu.trans (by
    unfold cap
    apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 2 ≤ 160)).trans
    norm_num)
  have h₂ : q^20020 ≤ q^3 := pow_le_pow_of_le_one hq.le (by linarith) (by decide)
  have h₃ : q^3 ≤ q^2/200 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg q)]
  linarith only [mul_le_mul_of_nonneg_right (h₂.trans h₃) (Count.nn B),hw]

end SixVertexEH.Low
end
end

-- Source MMetric.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


def gap (X Y : Finset V) := sz (X \ Y) + sz (Y \ X)

theorem gapSym (X Y : Finset V) : gap X Y = gap Y X := add_comm _ _

theorem diffTri (X Y Z : Finset V) : sz (X \ Z) ≤ sz (X \ Y) + sz (Y \ Z) := by
  have h : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro a ha
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
    by_cases hh : a ∈ Y
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hh,hn⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
  exact (Count.mono h).trans (Count.unionBound ..)

theorem gapTri (X Y Z : Finset V) : gap X Z ≤ gap X Y + gap Y Z := by
  unfold gap
  linarith only [diffTri X Y Z,diffTri Z Y X]

theorem balance (X Y : Finset V) : sz (X \ Y) = sz X - sz (X ∩ Y) := by
  have h : X \ Y = X \ (X ∩ Y) := by
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [h,Count.sub Finset.inter_subset_left]

theorem short (hx : w ≤ sz X) (hy : sz Y ≤ 101/100*w) (hs : sz (X \ Y) < w/100) :
    gap X Y ≤ 3*w/100 := by
  unfold gap
  rw [balance X Y,balance Y X,Finset.inter_comm Y X]
  rw [balance] at hs
  linarith only [hx,hy,hs]

theorem near (h : Group J Y R w z) (ha : a ∈ R) (hb : b ∈ R) (he : J.Adj a b)
    (hn : ¬ Good J Y w a b) : gap (trace J a Y) (trace J b Y) ≤ 3*w/100 := by
  by_cases hs : w/100 ≤ sz (trace J a Y \ trace J b Y)
  · rw [gapSym]
    exact short (h.lower b hb) (h.upper a ha) (lt_of_not_ge fun ht => hn ⟨he,hs,ht⟩)
  exact short (h.lower a ha) (h.upper b hb) (lt_of_not_ge hs)

theorem far (h : Group J Y R w z) (hu : z ≤ 1/1000000)
    (ha : a ∈ R) (he : Light J Y (z*w/2000) a b) :
    w/2 < gap (trace J a Y) (trace J b Y) := by
  unfold gap
  rw [balance]
  unfold Light at he
  linarith only [he,h.lower _ ha,Count.nn (trace J b Y \ trace J a Y),h.pos,
    mul_le_mul_of_nonneg_right hu h.pos.le]

def ball (J : SimpleGraph V) (Y S : Finset V) (w : ℝ) (a : V) :=
  S.filter (fun b => gap (trace J a Y) (trace J b Y) ≤ w/20)

theorem apart (hf : w/2 < gap (trace J a Y) (trace J b Y)) (hw : 0 < w)
    (hc : c ∈ ball J Y S w a) (hd : d ∈ ball J Y S w b) :
    3*w/100 < gap (trace J c Y) (trace J d Y) := by
  have hc' := (Finset.mem_filter.mp hc).2
  have hd' := (Finset.mem_filter.mp hd).2
  rw [gapSym] at hd'
  linarith only [hf,hw,hc',hd',gapTri (trace J a Y) (trace J c Y) (trace J b Y),
    gapTri (trace J c Y) (trace J d Y) (trace J b Y)]

end SixVertexEH.Low
end
end

-- Source MBalls.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


theorem centers (hz : 0 < z) (hu : z ≤ 1/1000000) (hk : (k:ℝ)*z ≤ 2)
    (h : Group J Y R w z) (hr : 0 < sz R) (ht : T ⊆ R) (hl : sz R/4 ≤ sz T) :
    ∃ F : Fin k → V, (∀ i, F i ∈ T) ∧
      Pairwise (fun i j => w/2 < gap (trace J (F i) Y) (trace J (F j) Y)) := by
  have h₁ := Count.nn R
  rcases greedy (fun a b => a = b) (Light J Y (z*w/2000)) (fun _ _ => lightSym)
    (by positivity : 0 ≤ 3000*z^3*sz R) (fun S hs _ ha => lightStep hz h hs ha) k ht with
    ⟨F,H,hf,he⟩|⟨U,hU,hcost,hno⟩
  · exact ⟨F,fun i => (hf i).1,fun i j hij => far h hu (ht (hf i).1) (he i j hij).1⟩
  have hh := hcost.trans (lightCost hz hu hk R)
  obtain ⟨a,ha⟩ := Count.nonempty (show 0 < sz U by linarith only [hr,hl,hh])
  exact (hno a ha a ha rfl).elim

theorem smallBalls (h : Group J Y R w z) (hs : S ⊆ R)
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬ Good J Y w a b) (ht : T ⊆ S)
    (hl : ∀ a ∈ T, sz (ball J Y S w a) ≤ r) (hm : r ≤ p*sz T) :
    Sparse J p T := by
    intro a ha
    apply le_trans _ ((hl a ha).trans hm)
    apply Count.mono (X:=trace J a T)
    intro b hb
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
    have hh := near h (hs (ht ha)) (hs (ht hb)) he (hn _ (ht ha) _ (ht hb))
    exact Finset.mem_filter.mpr ⟨ht hb,by linarith only [hh,h.pos]⟩

theorem largeBalls (hz : 0 < z) (hu : z ≤ 1/1000000) (hk : (k:ℝ)*z ≤ 2)
    (h : Group J Y R w z) (hr : 0 < sz R) (ha : R ⊆ A) (hs : S ⊆ R)
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬ Good J Y w a b)
    (ht : T ⊆ S) (hl : sz R/4 ≤ sz T) (hp : 0 < p)
    (hb : ∀ a ∈ T, p ≤ sz (ball J Y S w a)) : AntiIn J A k p := by
  obtain ⟨F,hf,he⟩ := centers hz hu hk h hr (ht.trans hs) hl
  let P := fun i => ball J Y S w (F i)
  have sub (i) : P i ⊆ S := Finset.filter_subset _ _
  refine ⟨P,⟨fun i => ⟨(sub i).trans (hs.trans ha),Count.nonempty (hp.trans_le (hb _ (hf i))),
    hb _ (hf i)⟩,?_⟩,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have h₁ := apart (he hij) h.pos ha ha'
    simp only [gap,Finset.sdiff_self,sz,Finset.card_empty,Nat.cast_zero] at h₁
    linarith only [h₁,h.pos]
  intro i j hij a ha b hb' he'
  exact (apart (he hij) h.pos ha hb').not_ge
    (near h (hs (sub i ha)) (hs (sub j hb')) he' (hn a (sub i ha) b (sub j hb')))

end SixVertexEH.Low
end
end

-- Source MEarly.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


theorem rowWidth (hq : 0 < q) (hu : q ≤ cap) (hr : q^(1/4:ℝ)*sz A ≤ sz R)
    (hs : sz R/2 ≤ sz S) :
    q^2*sz A ≤ sz S/2 ∧ q^20020*sz A ≤ q^20010*sz S ∧
      q^20010*sz S ≤ q^20000*(sz S/2) := by
  have h₁ := hu.trans capSmall
  have h₂ : q ≤ 1 := h₁.trans (by norm_num)
  have h₃ := Real.rpow_le_rpow_of_exponent_ge hq h₂ (by norm_num : (1:ℝ)/4 ≤ 1)
  rw [Real.rpow_one] at h₃
  have h₄ : q^2 ≤ (1/4:ℝ) * q^(1/4:ℝ) := by nlinarith
  have h₅ : q^2*sz A ≤ sz S/2 := by
    linarith only [hr,hs,mul_le_mul_of_nonneg_right h₄ (Count.nn A)]
  have h₆ : q^10*sz A ≤ sz S := by
    have h := pow_le_pow_of_le_one hq.le h₂ (by decide : 2 ≤ 10)
    linarith only [mul_le_mul_of_nonneg_right h (Count.nn A),h₅,Count.nn S]
  have h₇ : q^10*sz S ≤ sz S/2 := by
    have h : q^10 ≤ 1/2 := (pow_le_of_le_one hq.le h₂ (by decide : (10:ℕ) ≠ 0)).trans
      (h₁.trans (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right h (Count.nn S)]
  refine ⟨h₅,?_,?_⟩
  · rw [show 20020 = 20010 + 10 by decide,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₆ (by positivity)
  rw [show 20010 = 20000 + 10 by decide,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₇ (by positivity)

theorem early (ha : 0 < sz A) (hq : 0 < q) (hu : q ≤ cap)
    (hz : 0 < z) (hu' : z ≤ 1/1000000) (hk : (k:ℝ)*z ≤ 2)
    (h : Group J Y R w z) (hr : q^(1/4:ℝ)*sz A ≤ sz R) (hR : R ⊆ A)
    (hs : S ⊆ R) (hs' : sz R/2 ≤ sz S) (hn : ∀ a ∈ S, ∀ b ∈ S, ¬ Good J Y w a b) :
    AntiIn J A k (q^20020 * sz A) ∨ SparsePart J A (q^2) (q^20000) := by
  let T := S.filter (fun a => sz (ball J Y S w a) < q^20010*sz S)
  have ht : T ⊆ S := Finset.filter_subset _ _
  obtain ⟨hl,hl',hm⟩ := rowWidth hq hu hr hs'
  by_cases hT : sz S/2 ≤ sz T
  · refine Or.inr ⟨T,ht.trans (hs.trans hR),hl.trans hT,?_⟩
    exact smallBalls h hs hn ht (fun _ ha => (Finset.mem_filter.mp ha).2.le)
      (hm.trans (mul_le_mul_of_nonneg_left hT (by positivity)))
  have hr' : 0 < sz R := lt_of_lt_of_le (by positivity) hr
  have hl'' : sz R/4 ≤ sz (S \ T) := by rw [Count.sub ht]; linarith only [hT,hs']
  refine Or.inl (largeBalls hz hu' hk h hr' hR hs hn Finset.sdiff_subset hl'' (by positivity) ?_)
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  exact hl'.trans (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩))

end SixVertexEH.Low
end
end

-- Source MEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Low
open Cut
variable {V : Type} {J : SimpleGraph V} {A B C D X Y Z R S T : Finset V}
  {u v a b c d e f : V} {q p z r w m l : ℝ} {k t n : ℕ}


theorem adjacent (hq : 0 < q) (hu : q ≤ cap) (hg : Avoids Jᶜ domino)
    (h : Distinguishes J A B u v) (huv : J.Adj u v) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hr : Rows J A B X Y q) :
    (∃ S, (S = A ∨ S = B) ∧ AntiIn J S ⌈q ^ (-(1 : ℝ) / 16)⌉₊ (q ^ 20020 * sz S)) ∨
      SparsePart J A (q ^ 2) (q ^ 20000) := by
  let z := q^(1/16:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have hz' := rootSmall hq hu
  have hk := (ceilBound hz hz').2
  rw [(rootEq hq).2.2.2.2]
  obtain ⟨R,hR,hR',w,hw,ht⟩ := groupRows (Count.pos h.2.1) hq hu hy hr
  have ha := hR.trans hx
  have hn := Count.nn R
  rcases greedy (Good J Y w) (Light J Y (z*w/2000)) (fun _ _ => lightSym)
    (by positivity : 0 ≤ 3000*z^3*sz R) (fun S hs _ ha => lightStep hz ht hs ha)
    ⌈1/z⌉₊ (Finset.Subset.refl R) with ⟨F,H,hf,he⟩|⟨S,hs,hl,hno⟩
  · exact Or.inl ⟨B,Or.inr rfl,antiColumns hg h huv hy hz ht.pos hk
      (fun i => ⟨ha (hf i).1,ha (hf i).2.1,(hf i).2.2⟩) he (wideColumn hq hu hw)⟩
  have hs' : sz R/2 ≤ sz S := by linarith only [hn,hl.trans (lightCost hz hz' hk R)]
  exact (early (Count.pos h.1) hq hu hz hz' hk ht hR' ha hs hs' hno).imp_left
    (fun h => ⟨A,Or.inl rfl,h⟩)

end SixVertexEH.Low
namespace SixVertexEH

/-- Lemma 14.1. Adjacent distinguishing vertices in the complement. -/
theorem lem_14_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)), Avoids Jᶜ domino → ∀ A B u v,
    Distinguishes J A B u v → J.Adj u v → density J A B ≤ p →
    TrimCut J A B (2 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧
      ((∃ S, (S = A ∨ S = B) ∧ AntiIn J S ⌈q ^ (-(1 : ℝ) / 16)⌉₊ (q ^ 20020 * sz S)) ∨
        SparsePart J A (q ^ 2) (q ^ 20000)) := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro p _ hp x hx _ n J hg A B u v h huv he
  have ha := Count.pos h.1
  have hb := Count.pos h.2.1
  obtain ⟨X,Y,ht,hout⟩ := Cut.descent (Cut.Rows J A B) ha hb hp hx (by norm_num)
    ((Count.densityIff ha hb).mp he) (Cut.rowStep J ha hb)
  rcases hout with hcut|⟨q,hq,hq',hr⟩
  · exact Or.inl ⟨X,Y,ht,hcut⟩
  exact Or.inr ⟨q,hq,hq',Low.adjacent (by linarith) (hq'.trans hp) hg h huv ht.1 ht.2.1 hr⟩

end SixVertexEH
end
end

-- Source QCost.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- Incidence hypotheses after Lemma 14.1. M is exactly the size of A.
N is only an upper bound for the surviving column set. -/
structure ColumnSetting (J : SimpleGraph V) (A B R : Finset V) (N : ℕ) (q : ℝ) : Prop where
  excluded : Avoids Jᶜ domino
  positive : 0 < N
  nonempty : A.Nonempty
  apart : Disjoint A B
  bound : B.card ≤ N
  rows : R ⊆ A
  many : q ^ ((1 : ℝ) / 4) * sz A ≤ sz R
  row_degree : ∀ a ∈ R, q ^ 2 * N ≤ sz (trace J a B)
  col_degree : ∀ b ∈ B, sz (trace J b R) ≤ q ^ ((1 : ℝ) / 4) * sz R
  separated : ∀ a ∈ R, ∀ b ∈ R, J.Adj a b →
    Anticomplete J (trace J a B \ trace J b B) (trace J b B \ trace J a B)

/-- Length used repeatedly in Section 14, with reciprocal exponent 1/d. -/
def cutLength (q d : ℝ) : ℕ := ⌈q ^ (-(1 : ℝ) / d)⌉₊

namespace Marker
variable {I : Type} {k : ℕ} {S : Finset I} {μ : I → ℝ}

def mean (S : Finset I) (μ f : I → ℝ) := ∑ a ∈ S, μ a * f a

def both (S : Finset I) (μ : I → ℝ) (h : I → I → ℝ) :=
  mean S μ (fun a => mean S μ (h a))

theorem oneChoice (hp : ∀ a ∈ S, 0 ≤ μ a) (hs : mean S μ (fun _ => 1) = 1)
    (f : I → ℝ) : ∃ a ∈ S, f a ≤ mean S μ f := by
  have h : S.Nonempty := by
    by_contra hn
    simp [mean,Finset.not_nonempty_iff_eq_empty.mp hn] at hs
  obtain ⟨a,ha,hl⟩ := Finset.exists_min_image S f h
  refine ⟨a,ha,?_⟩
  have he : ∑ b ∈ S, μ b = 1 := by simpa [mean] using hs
  exact le_trans (by rw [← Finset.sum_mul,he,one_mul] :
    f a ≤ ∑ b ∈ S, μ b * f a)
    (Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left (hl b hb) (hp b hb)))

def price (g : I → ℝ) (h : I → I → ℝ) (f : Fin k → I) : ℝ :=
  (∑ i, g (f i)) + ∑ i, ∑ j, if i = j then 0 else h (f i) (f j)

def more (g : I → ℝ) (h : I → I → ℝ) (a b : I) := g b + h a b + h b a

theorem addHead (g : I → ℝ) (h : I → I → ℝ) (a : I) (f : Fin k → I) :
    price g h (Fin.cons a f : Fin (k+1) → I) = g a + price (more g h a) h f := by
  have hn (i : Fin k) : (0 : Fin (k+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  unfold price more
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,
    hn,Fin.succ_inj,ite_true,ite_false,Finset.sum_add_distrib]
  ring

theorem meanMore (g : I → ℝ) (h : I → I → ℝ) (a : I) :
    mean S μ (more g h a) = mean S μ g + mean S μ (h a) + mean S μ (fun b => h b a) := by
  simp only [mean,more,mul_add,Finset.sum_add_distrib]

theorem meanStep (hs : mean S μ (fun _ => 1) = 1) (g : I → ℝ) (h : I → I → ℝ) (t : ℝ) :
    mean S μ (fun a => g a + t * mean S μ (more g h a)) =
      mean S μ g + t * (mean S μ g + 2*both S μ h) := by
  have he : ∑ b ∈ S, μ b = 1 := by simpa [mean] using hs
  have ht (f : I → ℝ) : mean S μ (fun a => t*f a) = t*mean S μ f := by
    unfold mean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hf (f g : I → ℝ) : mean S μ (fun a => f a + g a) = mean S μ f + mean S μ g := by
    simp [mean,mul_add,Finset.sum_add_distrib]
  have hw : mean S μ (fun a => mean S μ (fun b => h b a)) = both S μ h := by
    unfold both mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [meanMore,hf,ht,hw]
  have hu : mean S μ (fun _ => mean S μ g) = mean S μ g := by
    unfold mean
    rw [← Finset.sum_mul,he,one_mul]
  rw [hu]
  unfold both
  ring

end Marker
end SixVertexEH
end
end

-- Source QDraw.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {S : Finset I} {μ : I → ℝ}

/-- Conditional expectation of the unary and ordered-pair costs of k independent draws. -/
theorem draw (hp : ∀ a ∈ S, 0 ≤ μ a) (hs : mean S μ (fun _ => 1) = 1)
    (h : I → I → ℝ) (k : ℕ) (g : I → ℝ) :
    ∃ f : Fin k → I, (∀ i, f i ∈ S) ∧ price g h f ≤
      k * mean S μ g + (k:ℝ)*((k:ℝ)-1)*both S μ h := by
  induction k generalizing g with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,by simp [price]⟩
  | succ k ih =>
    obtain ⟨a,ha,hl⟩ := oneChoice hp hs (fun a => g a + k*mean S μ (more g h a))
    rw [meanStep hs] at hl
    obtain ⟨f,hf,ht⟩ := ih (more g h a)
    refine ⟨Fin.cons a f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using hf i
    rw [addHead,Nat.cast_succ]
    linarith only [ht,hl]

theorem cheap (hp : ∀ a ∈ S, 0 ≤ μ a) (hs : mean S μ (fun _ => 1) = 1)
    (g : I → ℝ) (h : I → I → ℝ) (hg : ∀ a ∈ S, 0 ≤ g a)
    (hh : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ h a b)
    (ht : k*mean S μ g + (k:ℝ)^2*both S μ h < 1) :
    ∃ f : Fin k → I, (∀ i, f i ∈ S) ∧
      ∀ i, g (f i) < 1 ∧ (∑ j ∈ Finset.univ.erase i, h (f i) (f j)) < 1 := by
  obtain ⟨f,hf,hl⟩ := draw hp hs h k g
  have hb : 0 ≤ both S μ h := Finset.sum_nonneg fun a ha => mul_nonneg (hp _ ha)
    (Finset.sum_nonneg fun b h' => mul_nonneg (hp _ h') (hh _ ha _ h'))
  have hl' : price g h f < 1 := by
    linarith only [hl,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hb]
  let H := fun i j => if i = j then (0:ℝ) else h (f i) (f j)
  have hn (i j) : 0 ≤ H i j := by
    unfold H
    split
    · exact le_rfl
    exact hh _ (hf i) _ (hf j)
  have hu (i) : 0 ≤ ∑ j, H i j := Finset.sum_nonneg fun j _ => hn i j
  change (∑ i, g (f i)) + (∑ i, ∑ j, H i j) < 1 at hl'
  refine ⟨f,hf,?_⟩
  intro i
  have h₁ := Finset.single_le_sum (f:=fun i => g (f i)) (fun j _ => hg _ (hf j)) (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (f:=fun i => ∑ j, H i j) (fun j _ => hu j) (Finset.mem_univ i)
  refine ⟨by linarith only [h₁,h₂,hu i,hl'],?_⟩
  have he : (∑ j ∈ Finset.univ.erase i, h (f i) (f j)) = ∑ j, H i j := by
    rw [← Finset.sum_erase_add _ (H i) (Finset.mem_univ i),show H i i = 0 by simp [H],add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [H,(Finset.mem_erase.mp hj).1.symm]
  rw [he]
  linarith only [h₁,h₂,hg _ (hf i),hl']

end SixVertexEH.Marker
end
end

-- Source QMass.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}


abbrev Quad (V : Type) := Fin 4 → V
variable {M : V → Finset (Quad V)} {f g : Quad V}

def atom (M : V → Finset (Quad V)) (f : Quad V) (a : V) :=
  if f ∈ M a then 1 / sz (M a) else 0

def mass (M : V → Finset (Quad V)) (X : Finset V) (f : Quad V) :=
  ∑ a ∈ X, atom M f a

def prob (M : V → Finset (Quad V)) (T : Finset V) (f : Quad V) :=
  mass M T f / sz T

theorem atomNN (M : V → Finset (Quad V)) (f : Quad V) (a : V) : 0 ≤ atom M f a := by
  unfold atom
  split
  · exact div_nonneg (by norm_num) (Count.nn _)
  exact le_rfl

theorem massNN (M : V → Finset (Quad V)) (T : Finset V) (f : Quad V) :
    0 ≤ mass M T f := Finset.sum_nonneg fun _ _ => atomNN ..

theorem massPos (hf : f ∈ T.biUnion M) : 0 < mass M T f := by
  obtain ⟨a,ha,hf⟩ := Finset.mem_biUnion.mp hf
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=atom M f) (fun _ _ => atomNN ..) ha)
  rw [atom,ite_eq_left hf]
  exact one_div_pos.mpr (Count.pos ⟨_,hf⟩)

theorem probNN (M : V → Finset (Quad V)) (T : Finset V) (f : Quad V) :
    0 ≤ prob M T f := div_nonneg (massNN ..) (Count.nn _)

theorem sumMass (h : ∀ a ∈ T, 0 < sz (M a)) (hx : X ⊆ T) :
    (∑ f ∈ T.biUnion M, mass M X f) = sz X := by
  unfold mass
  rw [Finset.sum_comm]
  suffices hh : ∀ a ∈ X, (∑ f ∈ T.biUnion M, atom M f a) = 1 by
    rw [Finset.sum_congr rfl hh]
    simp [sz]
  intro a ha
  have he : (T.biUnion M).filter (fun f => f ∈ M a) = M a := by
    ext f
    exact Finset.mem_filter.trans ⟨And.right,fun hf =>
      ⟨Finset.mem_biUnion.mpr ⟨a,hx ha,hf⟩,hf⟩⟩
  unfold atom
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
  change sz (M a) * (1 / sz (M a)) = 1
  have := h a (hx ha)
  field_simp

theorem law (ht : 0 < sz T) (h : ∀ a ∈ T, 0 < sz (M a)) :
    mean (T.biUnion M) (prob M T) (fun _ => 1) = 1 := by
  simp only [mean,prob,mul_one,div_eq_mul_inv,← Finset.sum_mul,sumMass h (Finset.Subset.refl T),mul_inv_cancel₀ ht.ne']

theorem quadCount (h : B.card ≤ N) (hm : ∀ a ∈ T, ∀ f ∈ M a, ∀ i, f i ∈ B) :
    sz (T.biUnion M) ≤ (N:ℝ)^4 := by
  let S := T.biUnion M
  have hS (f : S) (i : Fin 4) : f.val i ∈ B := by
    obtain ⟨a,ha,hf⟩ := Finset.mem_biUnion.mp f.property
    exact hm _ ha _ hf i
  let g : S → (Fin 4 → B) := fun f i => ⟨f.val i,hS f i⟩
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i))
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hc
  unfold sz
  exact_mod_cast hc.trans (Nat.pow_le_pow_left h 4)

end SixVertexEH.Marker
end
end

-- Source QHit.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {M : V → Finset (Quad V)} {f g : Quad V}


def rare (M : V → Finset (Quad V)) (T : Finset V) (N : ℕ) (q : ℝ) (f : Quad V) : ℝ :=
  if prob M T f < q / (N:ℝ)^4 then 1 else 0

theorem rareMean (hq : 0 < q) (hn : 0 < N) (hs : sz (T.biUnion M) ≤ (N:ℝ)^4) :
    mean (T.biUnion M) (prob M T) (rare M T N q) ≤ q := by
  have h₁ (f : Quad V) : prob M T f * rare M T N q f ≤ q / (N:ℝ)^4 := by
    unfold rare
    split
    · rw [mul_one]
      exact le_of_lt (by assumption)
    rw [mul_zero]
    positivity
  apply (Finset.sum_le_sum (s:=T.biUnion M) (fun f _ => h₁ f)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ q/(N:ℝ)^4)).trans
  apply le_of_eq
  field_simp

def hits (J : SimpleGraph V) (B T : Finset V) (g : Quad V) :=
  T.filter (fun a => ∃ i, g i ∈ trace J a B)

def conflict (J : SimpleGraph V) (B T : Finset V) (M : V → Finset (Quad V)) (f g : Quad V) :=
  2 * mass M (hits J B T g) f / mass M T f

theorem hitSize (hj : ColumnSetting J A B R N q) (hq : 0 < q) (ht : T ⊆ R)
    (hl : q^(1/10:ℝ) * sz R ≤ sz T) (hg : ∀ i, g i ∈ B) :
    sz (hits J B T g) ≤ 4*q^(3/20:ℝ) * sz T := by
  let D := fun i => trace J (g i) R
  have hs : hits J B T g ⊆ Finset.univ.biUnion D := by
    intro a ha
    obtain ⟨ha,i,hi⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ht ha,(Finset.mem_filter.mp hi).2.symm⟩⟩
  have hm (i) : sz (D i) ≤ q^(3/20:ℝ)*sz T := by
    refine (hj.col_degree _ (hg i)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ q^(3/20:ℝ)))
    rw [← mul_assoc,← Real.rpow_add hq,show (3/20:ℝ)+1/10 = 1/4 by norm_num]
  refine ((Count.mono hs).trans (Count.biBound ..)).trans
    ((Finset.sum_le_sum (fun i _ => hm i)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  push_cast
  ring

theorem conflictMean (ht : 0 < sz T) (hm : ∀ a ∈ T, 0 < sz (M a)) (g : Quad V) :
    mean (T.biUnion M) (prob M T) (fun f => conflict J B T M f g) =
      2 * sz (hits J B T g) / sz T := by
  have he (f) (hf : f ∈ T.biUnion M) :
      prob M T f * conflict J B T M f g = 2 / sz T * mass M (hits J B T g) f := by
    have hp := massPos hf
    unfold prob conflict
    field_simp
  unfold mean
  rw [Finset.sum_congr rfl he,← Finset.mul_sum,sumMass (X:=hits J B T g) hm (Finset.filter_subset _ _)]
  ring

theorem conflicts (hj : ColumnSetting J A B R N q) (hq : 0 < q) (ht : T ⊆ R)
    (hl : q^(1/10:ℝ) * sz R ≤ sz T) (hp : 0 < sz T) (hm : ∀ a ∈ T, 0 < sz (M a))
    (hb : ∀ g ∈ T.biUnion M, ∀ i, g i ∈ B) :
    both (T.biUnion M) (prob M T) (conflict J B T M) ≤ 8*q^(3/20:ℝ) := by
  let S := T.biUnion M
  let μ := prob M T
  have h (g) (hg : g ∈ S) :
      mean S μ (fun f => conflict J B T M f g) ≤ 8*q^(3/20:ℝ) := by
    rw [conflictMean hp hm,div_le_iff₀ hp]
    linarith only [hitSize hj hq ht hl (hb g hg)]
  have he : ∑ g ∈ S, μ g = 1 := by simpa [mean,S,μ] using law hp hm
  have h₁ := Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (h g hg) (probNN M T g))
  change (∑ g ∈ S, μ g * mean S μ (fun f => conflict J B T M f g)) ≤
    ∑ g ∈ S, μ g * (8*q^(3/20:ℝ)) at h₁
  rw [← Finset.sum_mul,he,one_mul] at h₁
  apply le_trans _ h₁
  change both S μ _ ≤ _
  unfold both mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => le_of_eq (by ring)))

end SixVertexEH.Marker
end
end

-- Source QSave.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Marker
variable {I V : Type} {J : SimpleGraph V} {A B R T X Y : Finset V}
  {p y a b c d u v : V} {C q z r w l : ℝ} {k n N : ℕ}

variable {M : V → Finset (Quad V)} {f g : Quad V}

variable {F : Fin k → Quad V} {i j : Fin k}

def keep (J : SimpleGraph V) (B T : Finset V) (M : V → Finset (Quad V))
    (F : Fin k → Quad V) (i : Fin k) :=
  T.filter (fun a => F i ∈ M a ∧ ∀ j, i ≠ j → a ∉ hits J B T (F j))

theorem coverMass (J : SimpleGraph V) (B T : Finset V) (M : V → Finset (Quad V))
    (F : Fin k → Quad V) (i : Fin k) :
    mass M T (F i) ≤ mass M (keep J B T M F i) (F i) +
      ∑ j ∈ Finset.univ.erase i, mass M (hits J B T (F j)) (F i) := by
  let P := fun a => F i ∈ M a ∧ ∀ j, i ≠ j → a ∉ hits J B T (F j)
  let Q := fun j a => ∃ l, F j l ∈ trace J a B
  let h := atom M (F i)
  change (∑ a ∈ T, h a) ≤ (∑ a ∈ T.filter P, h a) +
    ∑ j ∈ Finset.univ.erase i, ∑ a ∈ T.filter (Q j), h a
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s:=Finset.univ.erase i),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have hn (j : Fin k) : 0 ≤ if Q j a then h a else 0 := by
    split
    · exact atomNN ..
    exact le_rfl
  by_cases hp : P a
  · rw [ite_eq_left hp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j)
  rw [ite_eq_right hp,zero_add]
  by_cases hf : F i ∈ M a
  · have hh : ¬ ∀ j, i ≠ j → a ∉ hits J B T (F j) := fun h => hp ⟨hf,h⟩
    push Not at hh
    obtain ⟨j,hij,hj⟩ := hh
    have hq : Q j a := (Finset.mem_filter.mp hj).2
    have hs := Finset.single_le_sum (f:=fun j => if Q j a then h a else 0) (fun j _ => hn j)
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
    rwa [ite_eq_left hq] at hs
  simp [h,atom,hf]

theorem keepHalf (hf : F i ∈ T.biUnion M)
    (hh : (∑ j ∈ Finset.univ.erase i, conflict J B T M (F i) (F j)) < 1) :
    mass M T (F i) / 2 ≤ mass M (keep J B T M F i) (F i) := by
  have hm := massPos hf
  have ht := mul_lt_mul_of_pos_right hh hm
  rw [Finset.sum_mul,one_mul] at ht
  simp only [conflict,div_mul_cancel₀ _ hm.ne',← Finset.mul_sum] at ht
  linarith only [ht,coverMass J B T M F i]

theorem keepSize (ht : 0 < sz T) (hn : 0 < N) (hq : 0 < q)
    (hm : ∀ a ∈ T, q^C*(N:ℝ)^4 ≤ sz (M a)) (hf : F i ∈ T.biUnion M)
    (hr : rare M T N q (F i) < 1)
    (hc : (∑ j ∈ Finset.univ.erase i, conflict J B T M (F i) (F j)) < 1) :
    q^(C+1)*sz T / 2 ≤ sz (keep J B T M F i) := by
  have hp : q/(N:ℝ)^4 ≤ prob M T (F i) := by
    by_contra! hh
    simp [rare,hh] at hr
  rw [prob,le_div_iff₀ ht] at hp
  let U := keep J B T M F i
  have h₀ : 0 < q^C*(N:ℝ)^4 := by positivity
  have hu : mass M U (F i) ≤ sz U * (1/(q^C*(N:ℝ)^4)) := by
    have hh (a) (ha : a ∈ U) : atom M (F i) a ≤ 1/(q^C*(N:ℝ)^4) := by
      obtain ⟨ha,hf,_⟩ := Finset.mem_filter.mp ha
      rw [atom,ite_eq_left hf]
      exact one_div_le_one_div_of_le h₀ (hm a ha)
    exact (Finset.sum_le_sum hh).trans_eq (by simp [sz])
  have hh : q/(N:ℝ)^4*sz T/2 ≤ sz U * (1/(q^C*(N:ℝ)^4)) :=
    (div_le_div_of_nonneg_right hp (by norm_num)).trans ((keepHalf hf hc).trans hu)
  rw [Real.rpow_add hq,Real.rpow_one]
  change q^C*q*sz T/2 ≤ sz U
  field_simp at hh
  linarith only [hh]

end SixVertexEH.Marker
end
end
