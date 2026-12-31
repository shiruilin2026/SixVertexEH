import Proof14

-- Source DTwo.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}


theorem twoMiss [Fintype V] (G H : SimpleGraph V) (x : V) :
    sz (misses (bare G ⊔ bare H)ᶜ Finset.univ x) ≤ 1 + sz (nbr G x) + sz (nbr H x) := by
  have h : misses (bare G ⊔ bare H)ᶜ Finset.univ x ⊆ ({x} ∪ nbr G x) ∪ nbr H x := by
    intro y hy
    have hn : ¬ (bare G ⊔ bare H)ᶜ.Adj x y := by
      have aux (J : SimpleGraph V) (h : y ∈ misses J Finset.univ x) : ¬ J.Adj x y :=
        (Finset.mem_filter.mp h).2
      exact aux _ hy
    rw [compl_adj] at hn
    simp only [Finset.mem_union,Finset.mem_singleton,memNbr]
    by_cases he : x = y
    · exact Or.inl (Or.inl he.symm)
    have he' : (bare G ⊔ bare H).Adj x y := Classical.byContradiction fun hh => hn ⟨he,hh⟩
    exact Or.imp_left Or.inr he'
  refine (Count.mono h).trans ((Count.unionBound _ _).trans
    (add_le_add ((Count.unionBound _ _).trans_eq ?_) le_rfl))
  simp [sz]

theorem stableTwo (G H : SimpleGraph (Fin t)) (ht : 1 ≤ t)
    {r : ℝ} (hg : (G.cliqueNum:ℝ) ≤ r) (hh : (H.cliqueNum:ℝ) ≤ r) :
    ∃ S : Finset (Fin t), (t:ℝ) ≤ sz S * (1 + 4*r*Real.sqrt t) ∧
      ∀ i ∈ S, ∀ j ∈ S, ¬(bare G).Adj i j ∧ ¬(bare H).Adj i j := by
  obtain ⟨S,_,hc,hs⟩ := randomClique (bare G ⊔ bare H)ᶜ Finset.univ
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => twoMiss G H i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,total,total,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  have h : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have bound (K : SimpleGraph (Fin t)) (hk : (K.cliqueNum:ℝ) ≤ r) :
      (unsquared K:ℝ) ≤ 2*r*Real.sqrt t*t :=
    ((div_le_iff₀ h).mp (lem_12_3 t ht K)).trans (by gcongr)
  refine ⟨S,?_,?_⟩
  · have hl := hs.trans (mul_le_mul_of_nonneg_left (hu.trans
      (add_le_add (add_le_add le_rfl (bound G hg)) (bound H hh))) (Count.nn _))
    rw [show sz (Finset.univ : Finset (Fin t)) = (t:ℝ) by simp [sz]] at hl
    apply le_of_mul_le_mul_right _ h
    linarith only [hl]
  intro i hi j hj
  have hn : ¬(bare G ⊔ bare H).Adj i j := by
    intro h
    have he := hc hi hj h.ne
    rw [compl_adj] at he
    exact he.2 h
  exact ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩

end SixVertexEH.Dom
end
end

-- Source DHandleCase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} [Fintype V] {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε : ℝ} {i j : I} {a b : V} {t k : ℕ}

omit [Fintype V] in
theorem errZero (ha : Anticomplete G X Y) : density G X Y = 0 := by
  have h : cross G X Y = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro a ha'
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    exact ha _ hx _ hy h'
  simp [density,h]

omit [Fintype V] in
theorem zeroBoth (he : 0 ≤ ε) (h : CompleteTo G X Y ∨ Anticomplete G X Y) :
    min (density G X Y) (density Gᶜ X Y) ≤ ε := by
  rcases h with h|h
  · have h' : Anticomplete Gᶜ X Y := by
      intro a ha b hb hab
      rw [compl_adj] at hab
      exact hab.2 (h a ha b hb)
    exact (min_le_right _ _).trans ((errZero h').le.trans he)
  exact (min_le_left _ _).trans ((errZero h).le.trans he)

omit [Fintype V] in
theorem halfError {A B : Fin t → Finset V} {ι : Fin k ↪ Fin t} {C : Fin k → Finset V}
    (he : 0 < ε) (hs : ∀ i, B i ⊆ A i) (hw : ∀ i, sz (A i)/2 ≤ sz (B i))
    (hl : p ≤ (k:ℝ)) (hc : Retained B ι C (ε^3)) (hu : CompleteOrThin G C ε) :
    ErrorSub G A p (ε^3/2) ε := by
  refine ⟨k,hl,ι,C,fun i => ⟨(hc i).1.trans (hs _),(hc i).2.1,?_⟩,?_⟩
  · linarith only [(hc i).2.2,mul_le_mul_of_nonneg_left (hw (ι i)) (show 0 ≤ ε^3 by positivity)]
  intro i j hij
  rcases hu with h|h
  · exact zeroBoth he.le (Or.inl (h hij))
  exact (min_le_left _ _).trans (h hij)

theorem furnish [Fintype I] (h : Paired G A B x)
    (hx : x ≤ p) (hp : 0 ≤ p) (hc : Fintype.card I * p ≤ (1/2:ℝ)) (hm : ∀ i, e i ∈ A i) :
    ∃ C : I → Finset V, (∀ i, C i ⊆ B i) ∧ (∀ i, sz (B i)/2 ≤ sz (C i)) ∧
      Blocks Finset.univ C 0 ∧ Handles G C e := by
  have hu : Fintype.card (I × Unit) * p ≤ (1/2:ℝ) := by simpa using hc
  choose C hs hw hn hd using strip (flip h) (fun i (_ : Unit) => e i)
    (fun i _ => hm i) hx hp hu
  refine ⟨C,hs,hw,⟨fun i => ⟨Finset.subset_univ _,hn i,Count.nn _⟩,
    fun i j hij => Disjoint.mono (hs i) (hs j) (h.second.2 hij)⟩,?_,?_⟩
  · intro i j he
    by_contra hh
    exact Finset.disjoint_left.mp (h.first.2 hh) (hm i) (he.symm ▸ hm j)
  intro i j
  refine ⟨fun h' => Finset.disjoint_left.mp (h.cross_disjoint i j) (hm i) (hs j h'),?_⟩
  intro v hv
  exact ⟨fun he => Classical.byContradiction fun hn => hd j v hv i (Ne.symm hn) () he.symm,
    fun he => by subst j; exact h.diagonal i _ (hm i) _ (hs _ hv)⟩

end SixVertexEH.Dom
end
end

-- Source DAlternative.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Dom
variable {I V : Type} {G H : SimpleGraph V} {A B S : Finset V}
  {a b c d u v w x y z : V} {t k : ℕ}


theorem alternative :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1/(t:ℝ)^16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1/(t:ℝ)^4 →
    (t:ℝ)*(1/(t:ℝ)^4) ≤ 1/2 →
    ¬ ErrorSub G B ((t:ℝ)^(1/1000:ℝ)) (ε^3/2) ε →
    ∀ e : Fin t → Fin n, (∀ i, e i ∈ A i) → ((G.comap e).cliqueNum:ℝ) ≤ (t:ℝ)^(1/10:ℝ) := by
  obtain ⟨m,hm⟩ := cor_12_4
  refine ⟨m,?_⟩
  intro t ht ε he he' n G hg A B x h hx hp hn e hu
  obtain ⟨C,hs,hw,hb,hh⟩ := furnish h hx (by positivity) (by simpa using hp) hu
  by_contra! hbig
  apply hn
  have H : ∃ S : Finset (Fin t), (t:ℝ)^(1/10:ℝ) ≤ sz S ∧
      G.IsClique (e '' (S : Set (Fin t))) := by
    obtain ⟨S,hS⟩ := (G.comap e).exists_isNClique_cliqueNum
    refine ⟨S,by rw [sz,hS.card_eq]; exact hbig.le,?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    exact hS.isClique hi hj (fun h => hij (congrArg e h))
  obtain ⟨k,hk,ι,D,hd,hd'⟩ := (hm t ht ε he he' n G hg C e hb hh).1 H
  exact halfError he hs hw hk hd hd'

theorem pureSample [Fintype V] {A : Fin t → Finset V} {l ε : ℝ} {C : Finset (Fin t)}
    (ha : Blocks Finset.univ A 0) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : l ≤ sz C)
    (h : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → CompleteTo G (A i) (A j) ∨ Anticomplete G (A i) (A j)) :
    ErrorSub G A l (ε^3/2) ε := by
  obtain ⟨e,hS⟩ := Band.indexSample (le_refl C.card)
  refine ⟨C.card,hl,e,fun i => A (e i),fun i =>
    ⟨Finset.Subset.refl _,(ha.1 _).2.1,?_⟩,?_⟩
  · have hh : ε^3 ≤ 1 := pow_le_one₀ he.le he'
    exact mul_le_of_le_one_left (Count.nn _) (by linarith)
  intro i j hij
  exact zeroBoth he.le (h _ (hS i) _ (hS j) (e.injective.ne hij))

end SixVertexEH.Dom
end
end

-- Source DCoverScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}

theorem coverScale (ht : 5^10 ≤ t) (h : t ≤ n*(1+4*t^(1/10:ℝ)*Real.sqrt t)) :
    t^(3/10:ℝ) ≤ n := by
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let x := t^(1/10:ℝ)
  have hx : 5 ≤ x := bigRoot (by norm_num) ht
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
  change t ≤ n*(1+4*x*x^5) at h
  apply le_of_mul_le_mul_right _ (show 0 < 1+4*x*x^5 by positivity)
  refine le_trans ?_ h
  rw [← he]
  have hu := pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 3 ≤ 9)
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^9 by positivity)]

theorem coverRates (ht : 5^10 ≤ t) :
    t * (1/t^4) ≤ 1/2 ∧ t*t*(1/t^4) ≤ 1/2 ∧ 1/t^16 ≤ 1 ∧
    t^(1/1000:ℝ) ≤ t^(3/10:ℝ) := by
  have h₁ : 2 ≤ t := le_trans (by norm_num) ht
  have h₂ : 1 ≤ t := by linarith
  have h₃ : 0 < t := by linarith
  refine ⟨?_,?_,?_,Real.rpow_le_rpow_of_exponent_le h₂ (by norm_num)⟩
  · field_simp
    exact h₁.trans (le_self_pow₀ h₂ (by decide))
  · field_simp
    exact h₁.trans (le_self_pow₀ h₂ (by decide))
  · exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h₂) |>.trans_eq (div_one _)

end SixVertexEH.Dom
end
end

-- Source DCover.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Lemma 12.5. Extraction when the complete pairs in the two sequences cover all pairs. -/
theorem lem_12_5 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (r : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin r → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1 / (r : ℝ) ^ 4 →
    (∀ i j, i ≠ j → CompleteTo G (A i) (A j) ∨ CompleteTo G (B i) (B j)) →
    ∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((r : ℝ) ^ ((1 : ℝ) / 1000)) (ε ^ 3 / 2) ε := by
  obtain ⟨m,hm⟩ := Dom.alternative
  refine ⟨max m (5^10),?_⟩
  intro r hr ε he he' n G hg A B x h hx hcover
  have hr₁ : m ≤ r := le_trans (le_max_left _ _) hr
  have hr₂ : (5:ℝ)^10 ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
  have hr₃ : 1 ≤ r := by
    have : (1:ℝ) ≤ r := le_trans (by norm_num) hr₂
    exact_mod_cast this
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Dom.coverRates hr₂
  let l := (r:ℝ)^(1/1000:ℝ)
  by_cases ha : ErrorSub G A l (ε^3/2) ε
  · exact ⟨A,Or.inl rfl,ha⟩
  by_cases hb : ErrorSub G B l (ε^3/2) ε
  · exact ⟨B,Or.inr rfl,hb⟩
  have hc : Fintype.card (Fin r × Fin r) * (1/(r:ℝ)^4) ≤ 1/2 := by simpa using h₂
  obtain ⟨a,ha',_⟩ := Dom.reps hg h hx (by positivity) hc
  obtain ⟨b,hb',hB⟩ := Dom.reps hg (Dom.flip h) hx (by positivity) hc
  have hga := hm _ hr₁ _ he he' n G hg _ _ x h hx h₁ hb a ha'
  have hgb := hm _ hr₁ _ he he' n G hg _ _ x (Dom.flip h) hx h₁ ha b hb'
  obtain ⟨C,hw,hs⟩ := Dom.stableTwo _ _ hr₃ hga hgb
  have hl := h₄.trans (Dom.coverScale hr₂ hw)
  refine ⟨A,Or.inl rfl,Dom.pureSample h.first he (he'.trans h₃) hl ?_⟩
  intro i hi j hj hij
  rcases hcover i j hij with h₅|h₅
  · exact Or.inl h₅
  exact Or.inr (Classical.byContradiction fun hn => (hs i hi j hj).2 (hB _ _ hij h₅ hn))

end SixVertexEH
end
end

-- Source DLists.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

def high (G : SimpleGraph V) (X Y : Finset V) (ε : ℝ) :=
  X.filter fun a => ε^2 * sz Y ≤ (degIn G a Y:ℝ)

def both [Fintype I] (G : SimpleGraph V) (A B : I → Finset V) (ε : ℝ) (i : I) (a b : V) :=
  Finset.univ.filter fun j => i ≠ j ∧
    a ∈ high G (A i) (A j) ε ∧ b ∈ high G (B i) (B j) ε

def slice (G : SimpleGraph V) (X : Finset V) (a b : V) :=
  trace G a X \ trace G b X

theorem inSlice {e₀ : V} : b ∈ slice G X a e₀ ↔ b ∈ X ∧ G.Adj a b ∧ ¬G.Adj e₀ b := by
  simp only [slice,trace,Finset.mem_sdiff,Finset.mem_filter]
  tauto

theorem sliceSize [Fintype V] (h : Paired G A B x) (hx : x ≤ ε^2/2)
    (hb : b ∈ B i) (hij : i ≠ j) (hh : a ∈ high G (A i) (A j) ε) :
    ε^2/2 * sz (A j) ≤ sz (slice G (A j) a b) := by
  have hs : trace G a (A j) ⊆ slice G (A j) a b ∪ trace G b (A j) := by
    intro v hv
    by_cases hh : v ∈ trace G b (A j)
    · exact Finset.mem_union_right _ hh
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hh⟩)
  have h₁ : ε^2 * sz (A j) ≤ sz (trace G a (A j)) := (Finset.mem_filter.mp hh).2
  have h₂ : sz (trace G b (A j)) ≤ x * sz (A j) := (h.off _ _ hij.symm).2 _ hb
  linarith only [h₁,h₂,(Count.mono hs).trans (Count.unionBound _ _),
    mul_le_mul_of_nonneg_right hx (Count.nn (A j))]

theorem coverSlices [Fintype V] (hg : Avoids G domino) (h : Paired G A B x)
    (ho : OffDiagonal G A B) (ha : a ∈ A i) (hb : b ∈ B i)
    {u v : I} (huv : u ≠ v) :
    CompleteTo G (slice G (A u) a b) (slice G (A v) a b) ∨
    CompleteTo G (slice G (B u) b a) (slice G (B v) b a) := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := hn
  unfold CompleteTo Full at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨c,hc,d,hd,hcd⟩ := h₁
  obtain ⟨w,hw,y,hy,hwy⟩ := h₂
  obtain ⟨hc,hac,hbc⟩ := inSlice.mp hc
  obtain ⟨hd,had,hbd⟩ := inSlice.mp hd
  obtain ⟨hw,hbw,haw⟩ := inSlice.mp hw
  obtain ⟨hy,hby,hay⟩ := inSlice.mp hy
  have hcy : ¬G.Adj c y := fun he => hcd ((ho u v huv c hc y hy he).1 _ hd)
  have hwd : ¬G.Adj w d := fun he =>
    hcd ((ho v u huv.symm d hd w hw he.symm).1 _ hc).symm
  exact forbidden hg hac haw (h.diagonal _ _ ha _ hb) hay had (h.diagonal _ _ hc _ hw)
    (fun he => hbc he.symm) hcy hcd hbw.symm hwy hwd hby hbd (h.diagonal _ _ hd _ hy).symm

end SixVertexEH.Dom
end
end

-- Source DKeep.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem shrinkDeg (hx : x ≤ p*q) (hp : 0 ≤ p)
    (hu : X ⊆ Y) (hw : q*sz Y ≤ sz X) (hh : (degIn G a Y:ℝ) ≤ x*sz Y) :
    (degIn G a X:ℝ) ≤ p*sz X := by
  refine (Count.degMono _ _ hu).trans (hh.trans ?_)
  exact (mul_le_mul_of_nonneg_right hx (Count.nn _)).trans
    ((mul_assoc p q _).le.trans (mul_le_mul_of_nonneg_left hw hp))

theorem keepPair [Fintype V] {A B : Fin t → Finset V} {X Y : Fin k → Finset V}
    {ι : Fin k ↪ Fin t} (h : Paired G A B x) (hx : x ≤ p*q) (hp : 0 ≤ p)
    (ha : Retained A ι X q) (hb : Retained B ι Y q) : Paired G X Y p where
  first := ⟨fun i => ⟨Finset.subset_univ _,(ha i).2.1,Count.nn _⟩,
    fun i j hij => Disjoint.mono (ha i).1 (ha j).1 (h.first.2 (ι.injective.ne hij))⟩
  second := ⟨fun i => ⟨Finset.subset_univ _,(hb i).2.1,Count.nn _⟩,
    fun i j hij => Disjoint.mono (hb i).1 (hb j).1 (h.second.2 (ι.injective.ne hij))⟩
  cross_disjoint i j := Disjoint.mono (ha i).1 (hb j).1 (h.cross_disjoint _ _)
  diagonal i _ hu _ hv := h.diagonal _ _ ((ha i).1 hu) _ ((hb i).1 hv)
  off i j hij := ⟨fun a ha' => shrinkDeg hx hp (hb j).1 (hb j).2.2
      ((h.off _ _ (ι.injective.ne hij)).1 a ((ha i).1 ha')),
    fun b hb' => shrinkDeg hx hp (ha i).1 (ha i).2.2
      ((h.off _ _ (ι.injective.ne hij)).2 b ((hb j).1 hb'))⟩

theorem liftError {A : Fin t → Finset V} {X : Fin k → Finset V} {ι : Fin k ↪ Fin t}
    {u v w : ℝ} (h : Retained A ι X q) (hl : u ≤ v) (hw : w ≤ p*q) (hp : 0 ≤ p)
    (he : ErrorSub G X v p z) : ErrorSub G A u w z := by
  obtain ⟨l,hs,g,Y,hy,he⟩ := he
  refine ⟨l,hl.trans hs,g.trans ι,Y,fun i =>
    ⟨(hy i).1.trans (h _).1,(hy i).2.1,?_⟩,he⟩
  exact (mul_le_mul_of_nonneg_right hw (Count.nn _)).trans
    ((mul_assoc p q _).le.trans ((mul_le_mul_of_nonneg_left (h _).2.2 hp).trans (hy i).2.2))

theorem sliceKeep [Fintype V] {A B : Fin t → Finset V} {ι : Fin k ↪ Fin t} {u : Fin t}
    (h : Paired G A B x) (hx : x ≤ ε^2/2) (he : 0 < ε) (hb : b ∈ B u)
    (hs : ∀ i, u ≠ ι i ∧ a ∈ high G (A u) (A (ι i)) ε) :
    Retained A ι (fun i => slice G (A (ι i)) a b) (ε^2/2) := by
  intro i
  have hh := sliceSize h hx hb (hs i).1 (hs i).2
  have h₀ := Count.pos (h.first.1 (ι i)).2.1
  exact ⟨fun _ hu => (inSlice.mp hu).1,
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh)),hh⟩

end SixVertexEH.Dom
end
end

-- Source DLong.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem inBoth [Fintype I] : j ∈ both G A B ε i a b ↔ i ≠ j ∧
    a ∈ high G (A i) (A j) ε ∧ b ∈ high G (B i) (B j) ε := by simp [both]

/-- Use the common list of a and b to obtain the first outcome. -/
theorem longList {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Fin t → Finset (Fin n)}
    {u : Fin t} {a b : Fin n} {l : ℝ}
    (cover : ∀ C D : Fin k → Finset (Fin n), Paired G C D p →
      (∀ i j, i ≠ j → CompleteTo G (C i) (C j) ∨ CompleteTo G (D i) (D j)) →
      ∃ E, (E = C ∨ E = D) ∧ ErrorSub G E ((k:ℝ)^(1/1000:ℝ)) (z^3/2) z)
    (hg : Avoids G domino) (h : Paired G A B x) (ho : OffDiagonal G A B)
    (he : 0 < ε) (hz : 0 < z) (hx : x ≤ ε^2/2) (hp : 0 ≤ p)
    (hx' : x ≤ p*(ε^2/2)) (hl : l ≤ (k:ℝ)^(1/1000:ℝ)) (hw : z^6 ≤ z^3/2*(ε^2/2))
    (ha : a ∈ A u) (hb : b ∈ B u) (hh : k ≤ (both G A B ε u a b).card) :
    ∃ C, (C = A ∨ C = B) ∧ ErrorSub G C l (z^6) z := by
  obtain ⟨ι,hι⟩ := Band.indexSample hh
  have hs (i) := inBoth.mp (hι i)
  have hA := sliceKeep (ι:=ι) (a:=a) h hx he hb (fun i => ⟨(hs i).1,(hs i).2.1⟩)
  have hB := sliceKeep (ι:=ι) (a:=b) (flip h) hx he ha (fun i => ⟨(hs i).1,(hs i).2.2⟩)
  obtain ⟨C,hC,hu⟩ := cover _ _ (keepPair h hx' hp hA hB)
    (fun _ _ hij => coverSlices hg h ho ha hb (ι.injective.ne hij))
  rcases hC with rfl|rfl
  · exact ⟨A,Or.inl rfl,liftError hA hl hw (by positivity) hu⟩
  · exact ⟨B,Or.inr rfl,liftError hB hl hw (by positivity) hu⟩

end SixVertexEH.Dom
end
end

-- Source DListSum.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

def cheap (G : SimpleGraph V) (X Y : Finset V) (ε p : ℝ) :=
  sz (high G X Y ε) ≤ p*sz X

def costly (G : SimpleGraph V) (A B : I → Finset V) (ε p : ℝ) (i j : I) :=
  i ≠ j ∧ ¬ cheap G (A i) (A j) ε p ∧ ¬ cheap G (B i) (B j) ε p

theorem listProduct [Fintype I] (hij : i ≠ j) :
    sz (high G (A i) (A j) ε) * sz (high G (B i) (B j) ε) =
    ∑ a ∈ A i, ∑ b ∈ B i, if j ∈ both G A B ε i a b then (1:ℝ) else 0 := by
  have expand (X Y : Finset V) : sz (high G X Y ε) =
      ∑ a ∈ X, if a ∈ high G X Y ε then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have he : (X.filter fun a => a ∈ high G X Y ε) = high G X Y ε := by
      ext a
      simp [high]
    simp [he,sz]
  rw [expand,expand,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a ∈ high G (A i) (A j) ε <;> simp [inBoth,ne_eq,hij,h]

theorem shortRow [Fintype I] {T : Finset I}
    (ha : (A i).Nonempty) (hb : (B i).Nonempty)
    (hs : ∀ a ∈ A i, ∀ b ∈ B i, sz (both G A B ε i a b) ≤ m)
    (ht : ∀ j ∈ T, costly G A B ε p i j) (hp : 0 < p) : sz T * p^2 ≤ m := by
  have h₁ := Count.pos ha
  have h₂ := Count.pos hb
  have h (j) (hj : j ∈ T) :
      p^2 * (sz (A i)*sz (B i)) ≤ ∑ a ∈ A i, ∑ b ∈ B i,
        if j ∈ both G A B ε i a b then (1:ℝ) else 0 := by
    obtain ⟨hij,hA,hB⟩ := ht _ hj
    have hA' : p*sz (A i) ≤ sz (high G (A i) (A j) ε) := le_of_not_ge hA
    have hB' : p*sz (B i) ≤ sz (high G (B i) (B j) ε) := le_of_not_ge hB
    rw [← listProduct hij]
    exact (show p^2*(sz (A i)*sz (B i)) = p*sz (A i)*(p*sz (B i)) by ring).le.trans
      (mul_le_mul hA' hB' (by positivity) (Count.nn _))
  have hv := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at hv
  apply le_of_mul_le_mul_right _ (show 0 < sz (A i)*sz (B i) by positivity)
  rw [mul_assoc]
  refine hv.trans (le_trans (b:=∑ _a ∈ A i, ∑ _b ∈ B i, m) ?_ ?_)
  · refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact (Count.mono (show T.filter (fun j => j ∈ both G A B ε i a b) ⊆
      both G A B ε i a b from fun _ hh => (Finset.mem_filter.mp hh).2)).trans (hs a ha b hb)
  · simp only [Finset.sum_const,nsmul_eq_mul,sz]
    exact le_of_eq (by ring)

end SixVertexEH.Dom
end
end

-- Source DRare.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}
variable [Fintype I]

def goodPairs (R : I → I → Prop) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ¬R i j ∧ ¬R j i
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def row (R : I → I → Prop) (i : I) := Finset.univ.filter (R i)

theorem sumRows (R : I → I → Prop) :
    ∑ i, sz (row (fun i j => R j i) i) = ∑ i, sz (row R i) := by
  unfold sz row
  simp only [Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_comm

theorem missRow (R : I → I → Prop) (i : I) (_ : i ∈ Finset.univ) :
      sz (misses (goodPairs R) Finset.univ i) ≤ 1 + sz (row R i) + sz (row (fun i j => R j i) i) := by
    let P := fun i j => R j i
    have hs : misses (goodPairs R) Finset.univ i ⊆ ({i} ∪ row R i) ∪ row P i := by
      intro j hj
      have hn := (Finset.mem_filter.mp hj).2
      change ¬(i ≠ j ∧ ¬R i j ∧ ¬R j i) at hn
      simp only [Finset.mem_union,Finset.mem_singleton,row,Finset.mem_filter,
        Finset.mem_univ,true_and,P]
      by_cases hij : i = j
      · exact Or.inl (Or.inl hij.symm)
      by_cases hr : R i j
      · exact Or.inl (Or.inr hr)
      exact Or.inr (Classical.byContradiction fun hh => hn ⟨hij,hr,hh⟩)
    refine (Count.mono hs).trans ((Count.unionBound ({i} ∪ row R i) (row P i)).trans
      (add_le_add ((Count.unionBound {i} (row R i)).trans_eq ?_) le_rfl))
    simp [sz]

theorem rare [LinearOrder I] (R : I → I → Prop) (ht : 0 < (Fintype.card I:ℝ))
    (h : ∀ i, sz (row R i) ≤ m) :
    ∃ S : Finset I, (Fintype.card I:ℝ) ≤ sz S * (1+2*m) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬R i j := by
  obtain ⟨S,_,hc,hs⟩ := randomClique (goodPairs R) Finset.univ
  refine ⟨S,?_,fun i hi j hj hij => (hc hi hj hij).2.1⟩
  have hu := Finset.sum_le_sum (missRow R)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumRows R,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at hu
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hm
  have hl := hs.trans (mul_le_mul_of_nonneg_left
    (hu.trans (add_le_add (add_le_add le_rfl hm) hm)) (Count.nn _))
  rw [show sz (Finset.univ : Finset I) = Fintype.card I by simp [sz]] at hl
  apply le_of_mul_le_mul_right _ ht
  linarith only [hl]

end SixVertexEH.Dom
end
end

-- Source DPairTrim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

def localDegree (G : SimpleGraph V) (X Y U W : Finset V) (ε : ℝ) :=
  (∀ a ∈ U, (degIn G a W:ℝ) ≤ ε/2 * sz Y) ∧
  (∀ b ∈ W, (degIn G b U:ℝ) ≤ ε/2 * sz X)

theorem pairTrim (hx : X.Nonempty) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hp : 0 ≤ p) (G : SimpleGraph V) (Y : Finset V) :
    ∃ U ⊆ X, ∃ W ⊆ Y, sz X - p*sz X ≤ sz U ∧ sz Y - 2*ε*sz Y ≤ sz W ∧
      (cheap G X Y ε p → localDegree G X Y U W ε) := by
  by_cases h : cheap G X Y ε p
  · let U := X \ high G X Y ε
    have hs : U ⊆ X := Finset.sdiff_subset
    have hd (a) (ha : a ∈ U) : (degIn G a Y:ℝ) ≤ ε^2*sz Y :=
      le_of_not_ge fun hh => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,hh⟩)
    have hc : (cross G Y U:ℝ) ≤ 2*ε*sz Y * (ε/2*sz X) := by
      rw [Count.swap]
      exact (Count.upper hd).trans ((mul_le_mul_of_nonneg_right
        (Count.mono hs) (mul_nonneg (sq_nonneg _) (Count.nn _))).trans_eq (by ring))
    have hpos := Count.pos hx
    obtain ⟨W,hw,hl,hu⟩ := Count.truncate (by positivity) hc
    refine ⟨U,hs,W,hw,?_,hl,fun _ => ⟨?_,hu⟩⟩
    · unfold U
      rw [Count.sub (show high G X Y ε ⊆ X from Finset.filter_subset ..)]
      exact sub_le_sub_left h _
    intro a ha
    exact (Count.degMono _ _ hw).trans ((hd a ha).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Count.nn _)))
  refine ⟨X,Finset.Subset.refl _,Y,Finset.Subset.refl _,?_,?_,fun hh => (h hh).elim⟩
  · exact sub_le_self _ (mul_nonneg hp (Count.nn _))
  · exact sub_le_self _ (mul_nonneg (by positivity) (Count.nn _))

end SixVertexEH.Dom
end
end

-- Source DSimul.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem poolCuts {U W : Fin k → Finset V}
    (hu : ∀ i, U i ⊆ X) (hw : ∀ i, W i ⊆ X)
    (hu' : ∀ i, sz X - p*sz X ≤ sz (U i)) (hw' : ∀ i, sz X - q*sz X ≤ sz (W i))
    (hk : k*(p+q) ≤ 1/2) :
    ∃ Y ⊆ X, 1/2 * sz X ≤ sz Y ∧ (∀ i, Y ⊆ U i) ∧ (∀ i, Y ⊆ W i) := by
  let D := fun i => (X \ U i) ∪ (X \ W i)
  let S := Finset.univ.biUnion D
  have sub : S ⊆ X := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset hi
  have charge (i) (_ : i ∈ Finset.univ) : sz (D i) ≤ (p+q)*sz X := by
    refine (Count.unionBound (X \ U i) (X \ W i)).trans ?_
    rw [Count.sub (hu i),Count.sub (hw i)]
    linarith [hu' i,hw' i]
  have loss := (Count.biBound _ D).trans (Finset.sum_le_sum charge)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at loss
  refine ⟨X \ S,Finset.sdiff_subset,?_,?_,?_⟩
  · rw [Count.sub sub]
    unfold S
    linarith [mul_le_mul_of_nonneg_right hk (Count.nn X)]
  · intro i v hv
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
    by_contra hh
    exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hh⟩)⟩)
  intro i v hv
  obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
  by_contra hh
  exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv,hh⟩)⟩)

theorem simultaneous {A : Fin t → Finset V}
    (G : SimpleGraph V) (ha : ∀ i, (A i).Nonempty) (ι : Fin k ↪ Fin t)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hp : 0 ≤ p) (hk : k*(p+2*ε) ≤ 1/2) :
    ∃ C : Fin k → Finset V, Retained A ι C (1/2) ∧
      ∀ i j, cheap G (A (ι i)) (A (ι j)) ε p → LowDegreePair G (C i) (C j) ε := by
  choose U hU W hW h₁ h₂ h₃ using fun i j => pairTrim (ha (ι i)) he he' hp G (A (ι j))
  choose C hc hs hu hw using fun i => poolCuts (hU i) (fun j => hW j i)
    (h₁ i) (fun j => h₂ j i) hk
  have hn (i) : (C i).Nonempty := by
    have h₀ := Count.pos (ha (ι i))
    exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hs i)))
  refine ⟨C,fun i => ⟨hc i,hn i,hs i⟩,?_⟩
  intro i j h
  obtain ⟨hij,hji⟩ := h₃ i j h
  constructor
  · intro a ha
    refine (Count.degMono _ _ (hw j i)).trans ((hij a (hu i j ha)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (hs j) he.le]
  · intro b hb
    refine (Count.degMono _ _ (hu i j)).trans ((hji b (hw j i hb)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (hs i) he.le]

end SixVertexEH.Dom
end
end

-- Source DShort.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {I J V : Type} {G : SimpleGraph V} {A B : I → Finset V}
  {X Y : Finset V} {e : I → V} {x p ε q m z : ℝ} {i j : I} {a b : V} {t k : ℕ}

theorem shortLists [Fintype V] {A B : Fin t → Finset V} {n : ℝ}
    (h : Paired G A B x) (ht : 0 < (t:ℝ)) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hp : 0 < p) (hk : k*(p+2*ε) ≤ 1/2) (hm : 0 ≤ m)
    (hm' : n ≤ m*p^2) (hl : k*(1+2*m) ≤ t)
    (hs : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, sz (both G A B ε i a b) ≤ n) :
    ∃ (ι : Fin k ↪ Fin t) (X Y : Fin k → Finset V), Retained A ι X (1/2) ∧
       Retained B ι Y (1/2) ∧ ∀ i j, i ≠ j →
       LowDegreePair G (X i) (X j) ε ∨ LowDegreePair G (Y i) (Y j) ε := by
  let R := costly G A B ε p
  have hrow (i) : sz (row R i) ≤ m := by
    apply le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    exact (shortRow (h.first.1 i).2.1 (h.second.1 i).2.1 (hs i)
      (fun j hj => (Finset.mem_filter.mp hj).2) hp).trans hm'
  obtain ⟨S,hw,hu⟩ := rare R (by simpa using ht) hrow
  rw [Fintype.card_fin] at hw
  have h₁ : (k:ℝ) ≤ S.card := le_of_mul_le_mul_right (hl.trans hw) (by positivity)
  obtain ⟨ι,hι⟩ := Band.indexSample (show k ≤ S.card by exact_mod_cast h₁)
  obtain ⟨X,hX,hA⟩ := simultaneous G (fun i => (h.first.1 i).2.1) ι he he' hp.le hk
  obtain ⟨Y,hY,hB⟩ := simultaneous G (fun i => (h.second.1 i).2.1) ι he he' hp.le hk
  refine ⟨ι,X,Y,hX,hY,?_⟩
  intro i j hij
  by_cases hq : cheap G (A (ι i)) (A (ι j)) ε p
  · exact Or.inl (hA i j hq)
  have hn := hu _ (hι i) _ (hι j) (ι.injective.ne hij)
  exact Or.inr (hB i j (Classical.byContradiction fun h =>
    hn ⟨ι.injective.ne hij,hq,h⟩))

end SixVertexEH.Dom
end
end

-- Source DPairScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {n ε t k : ℝ}
variable {x z : ℝ}

theorem pairScale (hn : 256 ≤ n) (ht : n^10 = t) (hk : n ≤ k) (hu : k ≤ 2*n)
    (he : ε ≤ 1/t^16) :
    k ≤ t ∧ k*(1/n^2 + 2*ε) ≤ 1/2 ∧ n ≤ n^5*(1/n^2)^2 ∧ k*(1+2*n^5) ≤ t := by
  have h : 0 < n := by linarith
  have h' : 1 ≤ n := by linarith
  have hk' : 0 ≤ k := by linarith
  have he' : ε ≤ 1/n^2 := by
    rw [← ht,← pow_mul] at he
    exact he.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h' (by decide)))
  rw [← ht]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [gap hn 1 10 (by decide)]
  · have hh : 1/n^2 + 2*ε ≤ 3/n^2 := by
      rw [show (3:ℝ)/n^2 = 3*(1/n^2) by ring]
      linarith
    refine (mul_le_mul_of_nonneg_left hh hk').trans
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_)
    field_simp
    linarith
  · field_simp
    exact le_rfl
  · apply le_trans (b:=2*n*(1+2*n^5)) (by gcongr)
    linarith [gap hn 1 10 (by decide),gap hn 6 10 (by decide),show 0 < n^6 by positivity]

theorem pairWidth (ht : 2 ≤ t) (hk : 0 < k) (hu : k ≤ t)
    (he : 0 < ε) (he' : ε ≤ 1/t^16) (hx : x ≤ ε^4) (hz : 0 < z) (hz' : z ≤ ε) :
    ε ≤ 1/2 ∧ z ≤ 1/k^16 ∧ x ≤ ε^2/2 ∧ x ≤ 1/k^4*(ε^2/2) ∧
    z^6 ≤ z^3/2*(ε^2/2) := by
  have ht' : 1 ≤ t := by linarith
  have h₀ : 0 < t := by linarith
  have h₁ : ε ≤ 1/t^4 := he'.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht' (by decide)))
  have h₂ : ε ≤ 1/4 := h₁.trans (one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (4:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) ht _)))
  have h₃ : ε ≤ 1/k^4 := h₁.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hk.le hu _))
  have h₄ : ε^2 ≤ 1/2 := by nlinarith
  have h₅ : ε^2 ≤ 1/k^4/2 := by nlinarith
  refine ⟨by linarith,hz'.trans (he'.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ hk.le hu _))),hx.trans ?_,hx.trans ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ε)]
  · nlinarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg ε)]
  · have h : z^3 ≤ (1/4)*ε^2 := by
      rw [show z^3 = z*z^2 by ring]
      exact mul_le_mul (hz'.trans h₂) (pow_le_pow_left₀ hz.le hz' _) (sq_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ z^3 by positivity)]

end SixVertexEH.Dom
end
end

-- Source DPaired.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Theorem 12.6. A small-error subblockade or synchronous retention in both sequences. -/
theorem thm_12_6 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → OffDiagonal G A B → x ≤ ε ^ 4 →
    ∀ z : ℝ, 0 < z → z ≤ ε →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((t : ℝ) ^ ((1 : ℝ) / 10000)) (z ^ 6) z) ∨
    (let r := ⌈(t : ℝ) ^ ((1 : ℝ) / 10)⌉₊
     ∃ (ι : Fin r ↪ Fin t) (X Y : Fin r → Finset (Fin n)), Retained A ι X (1 / 2) ∧
       Retained B ι Y (1 / 2) ∧ ∀ i j, i ≠ j →
       LowDegreePair G (X i) (X j) ε ∨ LowDegreePair G (Y i) (Y j) ε) := by
  obtain ⟨m,hm⟩ := lem_12_5
  refine ⟨max (m^10) (256^10),?_⟩
  intro t ht ε he he' n G hg A B x h ho hx z hz hz'
  let u := (t:ℝ)^(1/10:ℝ)
  let r := ⌈u⌉₊
  have ht' : (256:ℝ)^10 ≤ t := by exact_mod_cast (le_trans (le_max_right _ _) ht)
  have ht₀ : 2 ≤ (t:ℝ) := le_trans (by norm_num) ht'
  have ht₁ : 0 < (t:ℝ) := by linarith
  have hu : 256 ≤ u := Dom.bigRoot (by norm_num) ht'
  have hu₀ : 0 < u := by linarith
  have hr : u ≤ r := Nat.le_ceil u
  have hr₀ : 0 < (r:ℝ) := hu₀.trans_le hr
  have hm' : m ≤ r := by
    have h₁ : (m:ℝ)^10 ≤ t := by exact_mod_cast (le_trans (le_max_left _ _) ht)
    have h₂ : (m:ℝ) ≤ r := (Dom.bigRoot (by positivity) h₁).trans hr
    exact_mod_cast h₂
  have hr' : (r:ℝ) ≤ 2*u := by unfold r; linarith [Nat.ceil_lt_add_one hu₀.le]
  obtain ⟨hlt,hcost,hgap,hcard⟩ := Dom.pairScale hu (Dom.ten ht₁.le) hr hr' he'
  obtain ⟨hhe,hz₀,hx₁,hx₂,hw⟩ := Dom.pairWidth ht₀ hr₀ hlt he he' hx hz hz'
  by_cases hl : ∃ i, ∃ a ∈ A i, ∃ b ∈ B i, r ≤ (Dom.both G A B ε i a b).card
  · obtain ⟨i,a,ha,b,hb,hl⟩ := hl
    have he₁ := Real.rpow_le_rpow hu₀.le hr (by norm_num : (0:ℝ) ≤ 1/1000)
    unfold u at he₁
    rw [← Real.rpow_mul ht₁.le,show (1/10:ℝ)*(1/1000) = 1/10000 by norm_num] at he₁
    have hc := fun C D (hh : Paired G C D (1/(r:ℝ)^4)) =>
      hm r hm' z hz hz₀ n G hg C D _ hh le_rfl
    exact Or.inl (Dom.longList hc hg h ho he hz hx₁ (by positivity) hx₂ he₁ hw ha hb hl)
  right
  refine Dom.shortLists h ht₁ he hhe (by positivity) hcost (by positivity) hgap hcard ?_
  intro i a ha b hb
  exact le_of_not_gt fun hn => hl ⟨i,a,ha,b,hb,Nat.ceil_le.mpr hn.le⟩

end SixVertexEH
end
end

-- Source DPeel.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y W D U : Finset V} {v : V} {d p θ s : ℝ}

theorem addOne (G : SimpleGraph V) (Y : Finset V) (hv : v ∉ X) :
    (cross G (insert v X) Y:ℝ) = degIn G v Y + (cross G X Y:ℝ) := by
  rw [Count.sumDegree,Finset.sum_insert hv,Count.sumDegree]

theorem addBoth (G : SimpleGraph V) (hv : v ∉ X) :
    (cross G (insert v X) (insert v X):ℝ) = 2*degIn G v X + (cross G X X:ℝ) := by
  have he : trace G v (insert v X) = trace G v X := by
    ext y
    by_cases hy : v = y
    · subst y; simp [trace]
    · simp [trace,Ne.symm hy]
  have he' : degIn G v (insert v X) = degIn G v X := by rw [degIn,degIn,he]
  rw [addOne G _ hv,he',Count.swap G X (insert v X),addOne G _ hv]
  ring

/-- Repeatedly remove a vertex of small current degree, charging every
edge of the removed graph to its earlier endpoint. -/
theorem peel (G : SimpleGraph V) (W : Finset V) (d : ℝ) :
    ∃ X ⊆ W, (∀ v ∈ X, d ≤ (degIn G v X:ℝ)) ∧ (cross G (W \ X) (W \ X):ℝ) ≤
      2*d*sz (W \ X) := by
  induction W using Finset.eraseInduction with
  | _ W ih =>
    by_cases h : ∀ v ∈ W, d ≤ (degIn G v W:ℝ)
    · exact ⟨W,Finset.Subset.refl _,h,by simp [sz,cross]⟩
    push Not at h
    obtain ⟨v,hv,hl⟩ := h
    obtain ⟨X,hX,hu,hh⟩ := ih v hv
    have hn : v ∉ X := fun he => Finset.notMem_erase _ _ (hX he)
    have hy : v ∉ W.erase v \ X := fun he =>
      Finset.notMem_erase _ _ (Finset.mem_sdiff.mp he).1
    have he : W \ X = insert v (W.erase v \ X) := by
      ext a
      by_cases ha : a = v
      · subst a; simp [hv,hn]
      · simp [ha]
    have hm := Count.degMono G v (show W.erase v \ X ⊆ W from
      Finset.sdiff_subset.trans (Finset.erase_subset ..))
    refine ⟨X,hX.trans (Finset.erase_subset ..),hu,?_⟩
    have hs : sz (insert v (W.erase v \ X)) = sz (W.erase v \ X)+1 := by
      simp [sz,Finset.card_insert_of_notMem hy]
    rw [he,addBoth G hy,hs]
    linarith

end SixVertexEH.Dom
end
end

-- Source DGuard.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y W D U : Finset V} {v : V} {d p θ s : ℝ}

/-- A surviving vertex loses at most the number of vertices deleted. -/
theorem lose (G : SimpleGraph V) (v : V) (X D : Finset V) :
    (degIn G v X:ℝ) ≤ (degIn G v (X \ D):ℝ) + sz D := by
  have hs : trace G v X ⊆ trace G v (X \ D) ∪ D := by
    intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    by_cases hh : y ∈ D
    · exact Finset.mem_union_right _ hh
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy,hh⟩,he⟩)
  exact (Count.mono hs).trans (Count.unionBound _ _)

theorem smallerPart (hx : X.Nonempty) (hn : ¬ (subgraphOn G X).Connected) :
    ∃ A ⊆ X, A.Nonempty ∧ (X \ A).Nonempty ∧ Anticomplete G A (X \ A) := by
  have h : ¬ Transfer.HasChunk G X X.card := by
    rintro ⟨Y,hy,he,hc⟩
    have he' := Finset.eq_of_subset_of_card_le hy he.ge
    exact hn (he' ▸ hc)
  obtain ⟨A,ha,hA,hs,hu⟩ := Transfer.piece (Finset.card_pos.mpr hx) hx h
  exact ⟨A,ha,hA,Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset ha];omega),hu⟩

theorem sameDegree (h : Anticomplete G Y (X \ Y)) (hv : v ∈ Y) :
    (degIn G v X:ℝ) ≤ degIn G v Y := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨Classical.byContradiction fun hn =>
    h _ hv _ (Finset.mem_sdiff.mpr ⟨hw,hn⟩) he,he⟩

theorem outsideDegree (h : Anticomplete G Y (X \ Y)) (hv : v ∈ X \ Y) :
    (degIn G v X:ℝ) ≤ sz (X \ Y) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_sdiff.mpr ⟨hw,fun hn => h _ hn _ hv he.symm⟩

end SixVertexEH.Dom
end
end

-- Source DRobust.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y W D U : Finset V} {v : V} {d p θ s : ℝ}

/-- Along one branch of the splitting process, a split leaves at least
d vertices on the other side. The term p times the current order
therefore pays for a loss at most p*d at each split. -/
theorem robust (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < 1) (hw : W.Nonempty)
    (h : ∀ v ∈ W, d+p*sz W ≤ (degIn G v W:ℝ)) :
    ∃ T ⊆ W, d ≤ sz T ∧ ∀ D ⊆ T, sz D ≤ p*d → (subgraphOn G (T \ D)).Connected := by
  let S := W.powerset.filter fun T => T.Nonempty ∧
    ∀ v ∈ T, d+p*sz T ≤ (degIn G v T:ℝ)
  have hs : W ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.refl _),hw,h⟩
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image S Finset.card ⟨_,hs⟩
  obtain ⟨ht,⟨v,hv⟩,hg⟩ := Finset.mem_filter.mp ht
  have ht' := Finset.mem_powerset.mp ht
  have hl : d ≤ sz T := (le_add_of_nonneg_right (mul_nonneg hp (Count.nn _))).trans
    ((hg v hv).trans (Count.mono (Count.traceSub ..)))
  refine ⟨T,ht',hl,?_⟩
  intro D hD hs
  by_contra hn
  have hs' : sz D < d := hs.trans_lt (by nlinarith)
  have he : (T \ D).Nonempty := Count.nonempty (by rw [Count.sub hD];linarith)
  obtain ⟨A,ha,hA,⟨b,hb⟩,hac⟩ := smallerPart he hn
  have hd' : d ≤ sz ((T \ D) \ A) := by
    have hb' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
    apply le_trans _ (outsideDegree hac hb)
    linarith only [hg b hb',lose G b T D,mul_le_mul_of_nonneg_left hl hp,hs]
  rw [Count.sub ha,Count.sub hD] at hd'
  have hsub : A ⊆ T := ha.trans Finset.sdiff_subset
  have hdiff : d ≤ sz T - sz A := by linarith [Count.nn D]
  have hmem : A ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans ht'),hA,?_⟩
    intro a h₁
    refine le_trans ?_ (sameDegree hac h₁)
    linarith only [hg _ (hsub h₁),lose G a T D,mul_le_mul_of_nonneg_left hdiff hp,hs]
  have hmin : sz T ≤ sz A := Nat.cast_le.mpr (hm _ hmem)
  linarith

end SixVertexEH.Dom
end
end

-- Source DConnect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y W D U : Finset V} {v : V} {d p θ s : ℝ}

theorem robustScale (he : 0 < θ) (he' : θ ≤ 1/32) :
    θ^100/2 < 1 ∧ θ^101 ≤ θ^100/2 ∧ θ^500 ≤ θ^100/2*(θ^100/2) ∧
    4*θ^100 ≤ θ^70/8 := by
  have he₁ : θ ≤ 1 := by linarith
  have le (n : ℕ) : θ^(n+1) ≤ θ^n*(1/32) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left he' (by positivity)
  refine ⟨by linarith [pow_le_one₀ he.le he₁ (n:=100)],?_,?_,?_⟩
  · linarith [le 100,show 0 < θ^100 by positivity]
  · have h := (pow_le_pow_of_le_one he.le he₁ (by decide : 201 ≤ 500)).trans (le 200)
    rw [show θ^200 = θ^100*θ^100 by ring] at h
    linarith [show 0 ≤ θ^100*θ^100 by positivity]
  · linarith [(pow_le_pow_of_le_one he.le he₁ (by decide : 71 ≤ 100)).trans (le 70)]

theorem connect (G : SimpleGraph V) (hw : W.Nonempty) (he : 0 < θ) (he' : θ ≤ 1/32) :
    SparsePart G W (1/8) (θ^70) ∨ ∃ T ⊆ W, θ^101 * sz W ≤ sz T ∧
      ∀ D ⊆ T, sz D ≤ θ^500 * sz W → (subgraphOn G (T \ D)).Connected := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := robustScale he he'
  have hw' := Count.pos hw
  obtain ⟨X,hx,hd,hc⟩ := peel G W (θ^100 * sz W)
  by_cases h : sz W / 4 ≤ sz (W \ X)
  · left
    have hb : (cross G (W \ X) (W \ X):ℝ) ≤ sz (W \ X)/2 * (4*θ^100*sz W) :=
      hc.trans_eq (by ring)
    obtain ⟨Y,hy,hl,hu⟩ := Count.truncate (by positivity) hb
    have hsize : 1/8 * sz W ≤ sz Y := by linarith
    refine ⟨Y,hy.trans Finset.sdiff_subset,hsize,?_⟩
    intro v hv
    refine (Count.degMono G v hy).trans ((hu v hv).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right h₄ hw'.le,
      mul_le_mul_of_nonneg_left hsize (show 0 ≤ θ^70 by positivity)]
  right
  rw [Count.sub hx] at h
  have hn : X.Nonempty := Count.nonempty (by linarith)
  have hg (v) (hv : v ∈ X) :
      θ^100/2 * sz W + θ^100/2 * sz X ≤ (degIn G v X:ℝ) := by
    linarith only [hd v hv,mul_le_mul_of_nonneg_left (Count.mono hx)
      (show 0 ≤ θ^100 by positivity)]
  obtain ⟨T,ht,hu,hv⟩ := robust (by positivity) (by positivity) h₁ hn hg
  refine ⟨T,ht.trans hx,(mul_le_mul_of_nonneg_right h₂ hw'.le).trans hu,?_⟩
  intro D hD hs
  exact hv D hD (hs.trans ((mul_le_mul_of_nonneg_right h₃ hw'.le).trans_eq (by ring)))

theorem transport {S T : Finset V} (h : (subgraphOn G S).Connected) (he : S = T) :
    (subgraphOn G T).Connected := he ▸ h

end SixVertexEH.Dom
namespace SixVertexEH

/-- Lemma 12.7. Robust complement connectivity after vertex deletion. -/
theorem lem_12_7 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / (r : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)), W.Nonempty →
    SparsePart Gᶜ W (1 / 8) (θ ^ 70) ∨ ∃ T ⊆ W, θ ^ 101 * sz W ≤ sz T ∧
      ∀ D ⊆ T, sz D ≤ θ ^ 500 * sz W → (subgraphOn Gᶜ (T \ D)).Connected := by
  refine ⟨32,?_⟩
  intro r hr θ he he' n G W hw
  rcases Dom.connect Gᶜ hw he (he'.trans (one_div_le_one_div_of_le
    (by norm_num) (by exact_mod_cast hr))) with h|⟨T,ht,hh,hu⟩
  · exact Or.inl h
  right
  refine ⟨T,ht,hh,fun D hd hd' => ?_⟩
  have h := hu D hd hd'
  apply Dom.transport h
  ext y
  simp only [Finset.mem_sdiff]

end SixVertexEH
end
end

-- Source DSig.lean
section
open SimpleGraph SixVertexEH
open scoped Classical

example :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Fin t → Finset (Fin n)), Blocks Finset.univ A 0 →
    (¬ ∃ (f : cycleGraph 4 ↪g G) (ι : Fin 4 ↪ Fin t), ∀ i, f i ∈ A (ι i)) →
    let k := ⌈(t : ℝ) ^ ((1 : ℝ) / 100)⌉₊
    ∃ (ι : Fin k ↪ Fin t) (B : Fin k → Finset (Fin n)), Retained A ι B (ε ^ 3) ∧
      CompleteOrThin G B ε :=
  lem_12_2

example (r : ℕ) (hr : 1 ≤ r) (G : SimpleGraph (Fin r)) :
    (unsquared G : ℝ) / r ≤ 2 * G.cliqueNum * Real.sqrt r :=
  lem_12_3 r hr G

example :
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
      ∀ i ∈ S, ∀ j ∈ S, G.Adj (b i) (b j) → Anticomplete G (A i) (A j)) :=
  cor_12_4

example :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (r : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin r → Finset (Fin n)) (x : ℝ), Paired G A B x → x ≤ 1 / (r : ℝ) ^ 4 →
    (∀ i j, i ≠ j → CompleteTo G (A i) (A j) ∨ CompleteTo G (B i) (B j)) →
    ∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((r : ℝ) ^ ((1 : ℝ) / 1000)) (ε ^ 3 / 2) ε :=
  lem_12_5

example :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (t : ℝ) ^ 16 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → OffDiagonal G A B → x ≤ ε ^ 4 →
    ∀ z : ℝ, 0 < z → z ≤ ε →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((t : ℝ) ^ ((1 : ℝ) / 10000)) (z ^ 6) z) ∨
    (let r := ⌈(t : ℝ) ^ ((1 : ℝ) / 10)⌉₊
     ∃ (ι : Fin r ↪ Fin t) (X Y : Fin r → Finset (Fin n)), Retained A ι X (1 / 2) ∧
       Retained B ι Y (1 / 2) ∧ ∀ i j, i ≠ j →
       LowDegreePair G (X i) (X j) ε ∨ LowDegreePair G (Y i) (Y j) ε) :=
  thm_12_6

example :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / (r : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)), W.Nonempty →
    SparsePart Gᶜ W (1 / 8) (θ ^ 70) ∨ ∃ T ⊆ W, θ ^ 101 * sz W ≤ sz T ∧
      ∀ D ⊆ T, sz D ≤ θ ^ 500 * sz W → (subgraphOn Gᶜ (T \ D)).Connected :=
  lem_12_7
end
