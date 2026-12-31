import Proof23

-- Source LReady.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

structure Ready (G : SimpleGraph V) (Z : SimpleGraph (Fin t)) (P : Fin t → Finset V)
    (w δ ε : ℝ) : Prop where
  pos : 0 < w
  budget : 4*ε ≤ w
  small : ε ≤ δ
  large : ∀ i, 6*w ≤ sz (P i)
  solid : ∀ i, Solid G (P i) w δ
  yes : ∀ i j, Z.Adj i j → ∀ a ∈ P i, sz (P j) ≤ sz (trace G a (P j)) + ε
  no : ∀ i j, i ≠ j → ¬Z.Adj i j → ∀ a ∈ P i, sz (trace G a (P j)) ≤ ε

theorem sparseHard (h : Ready G Z P w δ ε) (hne : i ≠ j) (hn : ¬Z.Adj i j) :
    Hard G (P i) (P j) w := by
  rintro ⟨X,hx,Y,hy,h₁,h₂,hc⟩
  obtain ⟨a,ha⟩ := Count.nonempty (by linarith only [h.large i,h₁,h.pos] : 0 < sz X)
  have hs : Y ⊆ trace G a (P j) := fun b hb => Finset.mem_filter.mpr ⟨hy hb,hc _ ha _ hb⟩
  linarith only [h.large j,h₂,h.budget,h.pos,(Count.mono hs).trans (h.no i j hne hn a (hx ha))]

theorem outside (h₁ : sz X ≤ sz (trace G a X) + ε)
    (h₂ : sz X ≤ sz (trace G b X) + ε)
    (h₃ : sz (trace G c X) ≤ ε) (h₄ : sz (trace G d X) ≤ ε) :
    ∃ Y ⊆ X, sz X ≤ sz Y + 4*ε ∧
      ∀ v ∈ Y, G.Adj a v ∧ G.Adj b v ∧ ¬G.Adj c v ∧ ¬G.Adj d v := by
  let T := trace G a X ∩ trace G b X
  let U := trace G c X ∪ trace G d X
  refine ⟨T \ U,Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (Count.traceSub ..)),?_,?_⟩
  · have hs : sz X - sz T ≤ 2*ε := by
      unfold T
      linarith only [Count.overlap (Count.traceSub G a X) (Count.traceSub G b X),h₁,h₂]
    have hu : sz U ≤ 2*ε := by
      unfold U
      linarith only [Count.unionBound (trace G c X) (trace G d X),h₃,h₄]
    linarith only [Profile.eraseBound T U,hs,hu]
  intro v hv
  obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hv₁,hv₂⟩ := Finset.mem_inter.mp hv
  obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hv₁
  exact ⟨ha,(Finset.mem_filter.mp hv₂).2,
    fun he => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,he⟩)),
    fun he => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,he⟩))⟩

theorem obstruction (hg : Avoids G domino) (h : Ready G Z P w δ ε)
    (hli : Z.Adj l i) (hij : Z.Adj i j) (hjo : Z.Adj j o)
    (hlj : l ≠ j) (hlj' : ¬Z.Adj l j) (hio : i ≠ o) (hio' : ¬Z.Adj i o)
    (hk : Hard G (P i) (P j) w) (he : Hard G (P l) (P o) w) : False := by
  have hf := four (h.solid i) (h.solid j) h.pos (h.large i) (h.large j) h.small
    (by linarith only [h.budget,h.pos]) (h.yes i j hij) (h.yes j i hij.symm) hk
  unfold Cut.Three at hf
  push Not at hf
  obtain ⟨a,ha,c,hc,b,hb,d,hd,hac,hbd,hab,hcb,had,hcd⟩ := hf
  have h₁ := h.yes i l hli.symm
  have h₂ := h.no j l hlj.symm (fun he => hlj' he.symm)
  obtain ⟨X,hx,hx',hh⟩ := outside (h₁ a ha) (h₁ c hc) (h₂ b hb) (h₂ d hd)
  have h₃ := h.yes j o hjo
  have h₄ := h.no i o hio hio'
  obtain ⟨Y,hy,hy',hh'⟩ := outside (h₃ b hb) (h₃ d hd) (h₄ a ha) (h₄ c hc)
  refine he ⟨X,hx,Y,hy,by linarith only [hx',h.budget,h.pos],
    by linarith only [hy',h.budget,h.pos],?_⟩
  intro x hx y hy
  obtain ⟨hax,hcx,hbx,hdx⟩ := hh x hx
  obtain ⟨hby,hdy,hay,hcy⟩ := hh' y hy
  by_contra hxy
  exact Dom.forbidden hg hax hac hab hay had hcx.symm (fun e => hbx e.symm) hxy
    (fun e => hdx e.symm) hcb hcy hcd hby hbd hdy.symm

end SixVertexEH.ExactPairs
end
end

-- Source LIndex.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

def directs (G : SimpleGraph V) (Z : SimpleGraph (Fin t)) (P : Fin t → Finset V)
    (w : ℝ) (i j : Fin t) :=
  Z.Adj i j ∧ Hard G (P i) (P j) w ∧
    ∀ l, Z.Adj l i → Hard G (P l) (P i) w → l ≠ j → Z.Adj l j

theorem orient (hg : Avoids G domino) (h : Ready G Z P w δ ε)
    (hij : Z.Adj i j) (hh : Hard G (P i) (P j) w) :
    directs G Z P w i j ∨ directs G Z P w j i := by
  by_contra hn
  have hl : ¬ ∀ l, Z.Adj l i → Hard G (P l) (P i) w → l ≠ j → Z.Adj l j :=
    fun h => hn (Or.inl ⟨hij,hh,h⟩)
  have ho : ¬ ∀ o, Z.Adj o j → Hard G (P o) (P j) w → o ≠ i → Z.Adj o i :=
    fun h => hn (Or.inr ⟨hij.symm,flip hh,h⟩)
  push Not at hl ho
  obtain ⟨l,hli,hli',hlj,hlj'⟩ := hl
  obtain ⟨o,hoj,hoj',hoi,hoi'⟩ := ho
  have hlo : l ≠ o := fun e => hlj' (e ▸ hoj)
  by_cases he : Z.Adj l o
  · exact obstruction hg h hij.symm hli.symm he hlj.symm (fun hh => hlj' hh.symm)
      hoi.symm (fun hh => hoi' hh.symm) (flip hli') (flip hoj')
  exact obstruction hg h hli hij hoj.symm hlj hlj' hoi.symm (fun hh => hoi' hh.symm) hh
    (sparseHard h hlo he)

theorem independent (hg : Avoids G domino) (h : Ready G Z P w δ ε) :
    ∃ T : Finset (Fin t), t ≤ (2*Z.cliqueNum+1)*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, Z.Adj i j → ¬ Hard G (P i) (P j) w := by
  have hc (i : Fin t) (_ : i ∈ Finset.univ) :
      (Finset.univ.filter (directs G Z P w i)).card ≤ Z.cliqueNum := by
    apply SimpleGraph.IsClique.card_le_cliqueNum
    intro a ha b hb hab
    obtain ⟨h₁,h₂,_⟩ := (Finset.mem_filter.mp ha).2
    exact (Finset.mem_filter.mp hb).2.2.2 _ h₁.symm (flip h₂) hab
  obtain ⟨T,_,ht,hs⟩ := thinRelation _ Finset.univ hc
  refine ⟨T,by simpa using ht,?_⟩
  intro i hi j hj hij hh
  exact (orient hg h hij hh).elim (hs i hi j hj hij.ne) (hs j hj i hi hij.ne.symm)

theorem sizeBound (ht : (1000:ℝ) ≤ t) (hc : (Z.cliqueNum:ℝ) < Real.sqrt t)
    (hk : t ≤ (2*Z.cliqueNum+1)*k) : (t:ℝ)^((1:ℝ)/3) ≤ k := by
  have hp : 0 < (t:ℝ) := by linarith
  have hr : (3:ℝ) ≤ (t:ℝ)^((1:ℝ)/6) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3^6)
      (by linarith : (3:ℝ)^6 ≤ (t:ℝ)) (by norm_num : (0:ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),
      show ↑(6:ℕ)*((1:ℝ)/6) = 1 by norm_num,Real.rpow_one] at hh
    exact hh
  have hs : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by linarith)
  have hc' : 2*(Z.cliqueNum:ℝ)+1 ≤ (t:ℝ)^((2:ℝ)/3) := by
    have hh := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg t)
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp,show (1:ℝ)/6+1/2 = 2/3 by norm_num] at hh
    rw [Real.sqrt_eq_rpow] at hs hc
    linarith
  have hn : (t:ℝ) ≤ (2*(Z.cliqueNum:ℝ)+1)*k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^((2:ℝ)/3) by positivity)
  rw [← Real.rpow_add hp,show (2:ℝ)/3+1/3 = 1 by norm_num,Real.rpow_one]
  exact hn.trans (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _))

end SixVertexEH.ExactPairs
end
end

-- Source LSync.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

/-- Choose the two requests for each unordered pair together, then intersect at each index. -/
theorem sync (P : Fin t → Finset V) (g : Fin t → ℝ)
    (F : Fin t → Fin t → Finset V → Finset V → Prop)
    (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i j, i < j → ∃ X ⊆ P i, ∃ Y ⊆ P j,
      sz (P i) ≤ sz X + g i ∧ sz (P j) ≤ sz Y + g j ∧
        ∀ A ⊆ X, ∀ B ⊆ Y, F i j A B ∧ F j i B A) :
    ∃ U : Fin t → Finset V, (∀ i, U i ⊆ P i ∧ sz (P i) ≤ sz (U i) + t*g i) ∧
      ∀ i j, i ≠ j → F i j (U i) (U j) := by
  have he (i j) : ∃ X Y, X ⊆ P i ∧ Y ⊆ P j ∧
      sz (P i) ≤ sz X + g i ∧ sz (P j) ≤ sz Y + g j ∧
        (i < j → ∀ A ⊆ X, ∀ B ⊆ Y, F i j A B ∧ F j i B A) := by
    by_cases hh : i < j
    · obtain ⟨X,hx,Y,hy,hx',hy',hc⟩ := h i j hh
      exact ⟨X,Y,hx,hy,hx',hy',fun _ => hc⟩
    exact ⟨_,_,Finset.Subset.refl _,Finset.Subset.refl _,le_add_of_nonneg_right (hg i),
      le_add_of_nonneg_right (hg j),fun h => (hh h).elim⟩
  choose X Y hx hy hx' hy' hf using he
  let D := fun i j => if i < j then P i \ X i j else P i \ Y j i
  let T := fun i => Finset.univ.biUnion (D i)
  let U := fun i => P i \ T i
  have hs (i) : U i ⊆ P i := Finset.sdiff_subset
  have hp (i j) (hij : i < j) : F i j (U i) (U j) ∧ F j i (U j) (U i) := by
    refine hf i j hij _ ?_ _ ?_
    · intro a ha
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
      by_contra h
      apply hn
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp [D,hij,ha,h]⟩
    intro b hb
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
    by_contra h
    apply hn
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [D,hij.not_gt,hb,h]⟩
  refine ⟨U,?_,?_⟩
  · intro i
    refine ⟨hs i,?_⟩
    have hd (j) (_ : j ∈ Finset.univ) : sz (D i j) ≤ g i := by
      unfold D
      split
      · rw [Count.sub (hx i j)]; linarith only [hx' i j]
      rw [Count.sub (hy j i)]; linarith only [hy' j i]
    have ht : sz (T i) ≤ t*g i :=
      (Count.biBound ..).trans ((Finset.sum_le_sum hd).trans_eq (by simp))
    unfold U
    linarith only [Profile.eraseBound (P i) (T i),ht]
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (fun h => (hp i j h).1) (fun h => (hp j i h).2)

theorem persist {U : Fin t → Finset V} {A : Fin k → Finset V}
    {e : Fin t → V} {ι : Fin k ↪ Fin t}
    (hu : ∀ i, A i ⊆ U (ι i)) (he : Handles G U e) : Handles G A (e ∘ ι) := by
  refine ⟨he.1.comp ι.injective,?_⟩
  intro i j
  obtain ⟨hn,hh⟩ := he.2 (ι i) (ι j)
  exact ⟨fun h => hn (hu j h),fun x hx => (hh x (hu j hx)).trans ι.injective.eq_iff⟩

end SixVertexEH.ExactPairs
end
end

-- Source LRemove.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

theorem simultaneous (h : Ready G Z P w δ ε) {ι : Fin k ↪ Fin t}
    (hi : ∀ i j, Z.Adj (ι i) (ι j) → ¬Hard G (P (ι i)) (P (ι j)) w) :
    ∃ X : Fin k → Finset V,
      (∀ i, X i ⊆ P (ι i) ∧ sz (P (ι i)) ≤ sz (X i) + k*(3*w)) ∧
      ∀ i j, i ≠ j → Z.Adj (ι i) (ι j) → CompleteTo G (X i) (X j) := by
  have hw := h.pos
  apply sync (P ∘ ι) (fun _ => 3*w)
    (fun i j A B => Z.Adj (ι i) (ι j) → CompleteTo G A B) (fun _ => by positivity)
  intro i j _
  by_cases he : Z.Adj (ι i) (ι j)
  · have hh := hi i j he
    unfold Hard at hh
    obtain ⟨A,ha,B,hb,ha',hb',hc⟩ := not_not.mp hh
    exact ⟨A,ha,B,hb,ha',hb',fun _ hx _ hy =>
      ⟨fun _ _ hu _ hv => hc _ (hx hu) _ (hy hv),fun _ _ hu _ hv => (hc _ (hx hv) _ (hy hu)).symm⟩⟩
  exact ⟨_,Finset.Subset.refl _,_,Finset.Subset.refl _,le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_right (by positivity),fun _ _ _ _ =>
    ⟨fun he' => (he he').elim,fun he' => (he he'.symm).elim⟩⟩

theorem exactLayout (h : Ready G Z P w δ ε) (hg : Avoids G domino)
    (ht : (1000:ℝ) ≤ t) (hc : (Z.cliqueNum:ℝ) < Real.sqrt t)
    (hr : 0 < r) (hs : ∀ i, r + t*(3*w) ≤ sz (P i))
    (hd : 0 ≤ p) (he : ε ≤ p*r) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin t) (X : Fin k → Finset V),
      (t:ℝ)^((1:ℝ)/3) ≤ k ∧ (∀ i, X i ⊆ P (ι i) ∧ r ≤ sz (X i)) ∧ Layout G p X := by
  obtain ⟨T,hT,hf⟩ := independent hg h
  let ι := (Finset.equivFin T).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hi (i : Fin T.card) : ι i ∈ T := ((Finset.equivFin T).symm i).property
  obtain ⟨X,hx,hg'⟩ := simultaneous (ι:=ι) h (fun i j => hf _ (hi i) _ (hi j))
  have hk : sz T ≤ (t:ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_univ T)
  have hw := h.pos
  have hl (i) : r ≤ sz (X i) := by
    unfold sz at hk
    linarith only [(hx i).2,hs (ι i),mul_le_mul_of_nonneg_right hk hw.le]
  refine ⟨_,ι,X,sizeBound ht hc hT,fun i => ⟨(hx i).1,hl i⟩,?_⟩
  intro i j hij
  by_cases hn : Z.Adj (ι i) (ι j)
  · exact Or.inl (hg' i j hij hn)
  right
  have hm := h.no _ _ (ι.injective.ne hij) hn
  have hh (a) (ha : a ∈ X i) : (degIn G a (X j):ℝ) ≤ ε :=
    (Count.degMono G a (hx j).1).trans (hm _ ((hx i).1 ha))
  rw [Count.densityIff (hr.trans_le (hl i)) (hr.trans_le (hl j))]
  refine (Count.upper hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (hl j) hd)) (Count.nn (X i))]

end SixVertexEH.ExactPairs
end
end

-- Source LBad.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

def errGraph (G : SimpleGraph V) (Z : SimpleGraph (Fin t)) (i j : Fin t) :=
  if Z.Adj i j then Gᶜ else G

theorem majority (ht : 0 < sz X) (hu : 0 < sz Y) (hd : Disjoint X Y)
    (hh : density Gᶜ X Y ≤ ε) : 1-ε ≤ density G X Y := by
  rw [Count.densityIff ht hu] at hh
  rw [density,le_div_iff₀ (by positivity)]
  linarith only [Count.crossCompl G hd,hh]

theorem errors {Z : SimpleGraph (Fin t)} (hz : Z = denseIndex G P ε)
    (hp : ∀ i, 0 < sz (P i)) (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (he : SmallError G P ε) (hne : i ≠ j) :
    density (errGraph G Z i j) (P i) (P j) ≤ ε := by
  unfold errGraph
  subst Z
  split
  next h => exact Count.denseCompl (hd hne) (hp i) (hp j) h.2.1
  next h =>
    rcases min_le_iff.mp (he hne) with h'|h'
    · exact h'
    have h₁ := majority (hp i) (hp j) (hd hne) h'
    exact (h ⟨hne,h₁,by rw [Count.densitySwap]; exact h₁⟩).elim

def bad (G : SimpleGraph V) (X Y : Finset V) (ε : ℝ) :=
  X.filter (fun a => ε < sz (trace G a Y))

theorem badBound (hh : (cross G X Y:ℝ) ≤ ε^2) (he : 0 < ε) :
    sz (bad G X Y ε) ≤ ε := by
  have hs : bad G X Y ε ⊆ X := Finset.filter_subset _ _
  apply le_of_mul_le_mul_right _ he
  exact (Count.lower (G:=G) (Y:=Y) (fun _ ha => (Finset.mem_filter.mp ha).2.le)).trans
    ((Count.crossMono G hs Y).trans (hh.trans_eq (sq ε)))

theorem purge (he : 0 < ε)
    (h : ∀ i j, i ≠ j → (cross (errGraph G Z i j) (P i) (P j):ℝ) ≤ ε^2) (i : Fin t) :
    ∃ X ⊆ P i, sz (P i) ≤ sz X + t*ε ∧ ∀ j, i ≠ j → ∀ a ∈ X,
      sz (trace (errGraph G Z i j) a (P j)) ≤ ε := by
  let T := Finset.univ.erase i
  let F := fun j => bad (errGraph G Z i j) (P i) (P j) ε
  let D := T.biUnion F
  have hh (j) (hj : j ∈ T) : sz (F j) ≤ ε := badBound (h i j (Finset.mem_erase.mp hj).1.symm) he
  have hc : sz D ≤ t*ε := by
    refine (Count.biBound ..).trans ((Finset.sum_le_sum hh).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using Finset.card_le_univ T)) he.le
  refine ⟨P i \ D,Finset.sdiff_subset,?_,?_⟩
  · linarith only [hc,Profile.eraseBound (P i) D]
  intro j hij a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  by_contra! hh
  exact hn (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩,
    Finset.mem_filter.mpr ⟨ha,hh⟩⟩)

theorem hit {J : SimpleGraph V} (hv : v ∈ Y) (hh : J.Adj x v) : v ∈ trace J x Y :=
  Finset.mem_filter.mpr ⟨hv,hh⟩

theorem almost (hx : x ∉ X) (hs : X ⊆ Y) (hh : sz (trace Gᶜ x Y) ≤ ε) :
    sz X ≤ sz (trace G x X) + ε := by
  have ht : X ⊆ trace G x X ∪ trace Gᶜ x Y := by
    intro v hv
    by_cases ha : G.Adj x v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,ha⟩)
    exact Finset.mem_union_right _ (hit (hs hv) (by rw [compl_adj]; exact ⟨fun e => hx (e ▸ hv),ha⟩))
  exact (Count.mono ht).trans ((Count.unionBound ..).trans (add_le_add le_rfl hh))

end SixVertexEH.ExactPairs
end
end

-- Source LScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

structure Budget (t m w δ ε h r s p : ℝ) : Prop where
  pos : 0 < w
  err : 0 < ε
  size : 0 < r
  tiny : s ≤ w
  small : ε ≤ δ
  budget : 4*ε ≤ w
  width : 6*w ≤ h
  base : w+t*ε ≤ m
  cost : t*(h+δ)+t*ε ≤ m
  loss : r+t*(3*w) ≤ h
  sparse : ε ≤ p*r

theorem budget (ht : (1000:ℝ) ≤ τ) (hm : 0 < r) :
    Budget τ r (r/τ^5) (r/τ^20) (r/τ^100) (r/(2*τ))
      (r/(5*τ)) (r/τ^6) (1/τ^90) := by
  have h₀ : 0 < τ := by linarith
  have h₁ : 1 ≤ τ := by linarith
  have hp {n k : ℕ} (hn : n < k) : 1000 * (r/τ^k) ≤ r/τ^n := by
    have he : 1000 * τ^n ≤ τ^k := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ h₁ hn
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left he hm.le,he]
  have h₂ : τ*(r/τ^5) = r/τ^4 := by field_simp
  have h₃ : τ*(r/τ^20) = r/τ^19 := by field_simp
  have h₄ : τ*(r/τ^100) = r/τ^99 := by field_simp
  have h₅ : τ*(r/(2*τ)) = r/2 := by field_simp
  have h₆ : r/(2*τ) = (r/τ^1)/2 := by field_simp
  have h₇ : r/(5*τ) = (r/τ^1)/5 := by field_simp
  have h₈ {n : ℕ} (hn : 0 < n) : 1000*(r/τ^n) ≤ r := by simpa using hp hn
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hp (by decide : 5 < 6),show 0 < r/τ^6 by positivity]
  · linarith only [hp (by decide : 20 < 100),show 0 < r/τ^100 by positivity]
  · linarith only [hp (by decide : 5 < 100),show 0 < r/τ^100 by positivity]
  · linarith only [hp (by decide : 1 < 5),h₆,show 0 < r/τ^5 by positivity]
  · linarith only [h₄,h₈ (by decide : 0 < 99),h₈ (by decide : 0 < 5),hm]
  · linarith only [h₃,h₄,h₅,h₈ (by decide : 0 < 99),h₈ (by decide : 0 < 19),hm]
  · linarith only [h₂,h₆,h₇,hp (by decide : 1 < 4),show 0 < r/τ^4 by positivity]
  · rw [show 1/τ^90 * (r/(5*τ)) = (r/τ^91)/5 by field_simp]
    linarith only [hp (by decide : 91 < 100),show 0 < r/τ^100 by positivity]

end SixVertexEH.ExactPairs
end
end

-- Source LPrepare.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}
variable {Z : SimpleGraph (Fin t)} {P : Fin t → Finset V} {i j l o : Fin t}

theorem prepare (hP : ∀ i, P i ⊆ B) (hb : Budget t m w δ ε h r s p)
    (ha : ¬ AntiIn Gᶜ B t s)
    (hs : ∀ i, sz (P i) = m)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (he : ∀ i j, i ≠ j → (cross (errGraph G Z i j) (P i) (P j):ℝ) ≤ ε^2) :
    ∃ U : Fin t → Finset V, (∀ i, U i ⊆ P i ∧ h ≤ sz (U i)) ∧ Ready G Z U w δ ε := by
  choose W hw hw' hn using purge hb.err he
  have hh (i) : ∃ U ⊆ W i, h ≤ sz U ∧ Solid G U w δ := by
    have hcost := hw' i
    rw [hs i] at hcost
    apply solid ((hw i).trans (hP i)) ha hb.tiny hb.pos (hb.err.le.trans hb.small)
    · linarith only [hcost,hb.base]
    linarith only [hcost,hb.cost]
  choose U hu hu' hf using hh
  have hU (i) := (hu i).trans (hw i)
  refine ⟨U,fun i => ⟨hU i,hu' i⟩,hb.pos,hb.budget,hb.small,fun i => hb.width.trans (hu' i),hf,?_,?_⟩
  · intro i j hij a ha
    have hh := hn i j hij.ne a (hu i ha)
    rw [errGraph,ite_eq_left hij] at hh
    exact almost (fun ha' => Finset.disjoint_left.mp (hd hij.ne) (hU i ha) (hU j ha')) (hU j) hh
  intro i j hij h' a ha
  have hh := hn i j hij a (hu i ha)
  rw [errGraph,ite_eq_right h'] at hh
  exact (Count.mono (Count.traceMono G a (hU j))).trans hh

theorem clean (ht : (1000:ℝ) ≤ t) (hg : Avoids G domino)
    (hp : Blocks B P m) (hm : ∀ i, (P i).card = m)
    (he : SmallError G P (1/(t:ℝ)^200))
    (hc : ((denseIndex G P (1/(t:ℝ)^200)).cliqueNum:ℝ) < Real.sqrt t)
    (ha : ¬AntiIn Gᶜ B t ((m:ℝ)/(t:ℝ)^6)) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin t) (X : Fin k → Finset V),
      (t:ℝ)^((1:ℝ)/3) ≤ k ∧ Retained P ι X (1/(5*t)) ∧ Layout G (1/(t:ℝ)^90) X ∧
      ∀ (F : SimpleGraph V), (F = G ∨ F = Gᶜ) → ∀ e, Handles F P e → Handles F X (e ∘ ι) := by
  let Z := denseIndex G P (1/(t:ℝ)^200)
  have ht₀ : 0 < (t:ℝ) := by linarith
  have hs (i) : sz (P i) = (m:ℝ) := by rw [sz,hm]
  have hn (i) := Count.pos (hp.1 i).2.1
  have hm₀ : 0 < (m:ℝ) := (hn ⟨0,Nat.cast_pos.mp ht₀⟩).trans_eq (hs _)
  have hb := budget ht hm₀
  have herr (i j) (hij : i ≠ j) :
      (cross (errGraph G Z i j) (P i) (P j):ℝ) ≤ ((m:ℝ)/(t:ℝ)^100)^2 := by
    have hh := (Count.densityIff (hn i) (hn j)).mp (errors rfl hn hp.2 he hij)
    rw [hs,hs] at hh
    exact hh.trans_eq (by rw [div_pow,← pow_mul]; ring)
  obtain ⟨U,hu,hr⟩ := prepare (fun i => (hp.1 i).1) hb ha hs hp.2 herr
  obtain ⟨k,ι,X,hk,hx,hl⟩ := exactLayout hr hg ht hc hb.size
    (fun i => hb.loss.trans (hu i).2) (by positivity) hb.sparse
  have hsub (i) := (hx i).1.trans (hu (ι i)).1
  refine ⟨k,ι,X,hk,?_,hl,fun F _ e hf => persist hsub hf⟩
  intro i
  refine ⟨hsub i,Count.nonempty (hb.size.trans_le (hx i).2),?_⟩
  rw [hs]
  exact le_trans (le_of_eq (by ring)) (hx i).2

end SixVertexEH.ExactPairs
end
end

-- Source LEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- Lemma 14.11. Make almost complete pairs exact, preserving the original handles.
All the retained blocks occupy distinct original indices. -/
theorem lem_14_11 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (m : ℕ) (U : Fin t → Finset (Fin n)), Blocks Finset.univ U m → (∀ i, (U i).card = m) →
    SmallError G U (1 / (t : ℝ) ^ 200) →
    ((denseIndex G U (1 / (t : ℝ) ^ 200)).cliqueNum : ℝ) < Real.sqrt t →
    AntiIn Gᶜ Finset.univ t ((m : ℝ) / (t : ℝ) ^ 6) ∨
    ∃ (k : ℕ) (ι : Fin k ↪ Fin t) (X : Fin k → Finset (Fin n)),
      (t : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧ Retained U ι X (1 / (5 * t)) ∧
      Layout G (1 / (t : ℝ) ^ 90) X ∧
      ∀ (F : SimpleGraph (Fin n)), (F = G ∨ F = Gᶜ) → ∀ e, Handles F U e → Handles F X (e ∘ ι) := by
  refine ⟨1000,?_⟩
  intro t ht n G hg m U hu hm he hc
  apply or_iff_not_imp_left.mpr
  exact ExactPairs.clean (by exact_mod_cast ht) hg hu hm he hc

end SixVertexEH
end
end

-- Source NBase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

def goal (J : SimpleGraph V) (A B : Finset V) (N : ℕ) (q : ℝ) :=
  (∃ k : ℕ, q ^ (-(1 : ℝ) / 10 ^ 20) ≤ (k : ℝ) ∧ ∃ U : Fin k → Finset V,
    (Blocks A U (q ^ (10 ^ 12 : ℕ) * sz A) ∨ Blocks B U (q ^ (10 ^ 12 : ℕ) * N)) ∧
    SmallError J U (q ^ 100)) ∨
  ∃ S ⊆ B, S.Nonempty ∧ q ^ (10 ^ 12 : ℕ) * N ≤ sz S ∧ Sparse J (q ^ 100) S

theorem relax (hb : Blocks X U w) (hx : X ⊆ Y) (hs : r ≤ w) : Blocks Y U r :=
  ⟨fun i => ⟨(hb.1 i).1.trans hx,(hb.1 i).2.1,hs.trans (hb.1 i).2.2⟩,hb.2⟩

theorem flip (h : SmallError J U d) (hd : d ≤ z) : SmallError Jᶜ U z := by
  intro i j hij
  rw [compl_compl,min_comm]
  exact (h hij).trans hd

theorem anti (h : AntiIn J X t w)
    (hl : q ^ (-(1:ℝ)/10^20) ≤ t) (hq : 0 < q)
    (hc : (X = A ∧ q^(10^12:ℕ) * sz A ≤ w) ∨ (X = B ∧ q^(10^12:ℕ) * N ≤ w)) :
    goal J A B N q := by
  obtain ⟨U,hu,ha⟩ := h
  refine Or.inl ⟨t,hl,U,?_,?_⟩
  · rcases hc with ⟨rfl,hc⟩ | ⟨rfl,hc⟩
    · exact Or.inl (relax hu (Finset.Subset.refl _) hc)
    exact Or.inr (relax hu (Finset.Subset.refl _) hc)
  intro i j hij
  exact Dom.zeroBoth (by positivity) (Or.inr (ha hij))

theorem thin (h : ThinIn J B t w (q^100)) (hl : q ^ (-(1:ℝ)/10^20) ≤ t)
    (hw : q^(10^12:ℕ)*N ≤ w) : goal J A B N q := by
  obtain ⟨U,hu,ha⟩ := h
  exact Or.inl ⟨t,hl,U,Or.inr (relax hu (Finset.Subset.refl _) hw),
    fun _ _ hij => (min_le_left _ _).trans (ha hij)⟩

theorem distinguish (hh : Handles J U e) (hb : Blocks B U w)
    {i j : Fin t} (hij : i ≠ j) : Distinguishes Jᶜ (U i) (U j) (e j) (e i) := by
  have yes (i j) (hij : i ≠ j) : Full Jᶜ (e i) (U j) := by
    intro a ha
    rw [compl_adj]
    exact ⟨fun he => (hh.2 i j).1 (he ▸ ha),fun he => hij (((hh.2 i j).2 a ha).mp he)⟩
  have no (i) : EmptyTo Jᶜ (e i) (U i) :=
    fun a ha he => he.2 (((hh.2 i i).2 a ha).mpr rfl)
  exact ⟨(hb.1 i).2.1,(hb.1 j).2.1,hb.2 hij,hh.1.ne hij.symm,
    (hh.2 j i).1,(hh.2 j j).1,(hh.2 i i).1,(hh.2 i j).1,yes _ _ hij.symm,no j,yes _ _ hij,no i⟩

end SixVertexEH.Columns
end
end

-- Source NTrim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

def Test (G : SimpleGraph V) (x : ℝ) (X Y A B : Finset V) :=
  CompleteTo G A B ∨ (cross G A B:ℝ) ≤ x * sz X * sz Y / 4

theorem reverseTest (h : Test G x X Y A B) : Test G x Y X B A := by
  rcases h with h|h
  · exact Or.inl (ExactPairs.reverse h)
  right
  rw [Count.swap]
  linarith only [h]

theorem coordinate (U : Fin t → Finset V) (hd : 0 ≤ d)
    (hh : ∀ i j, i ≠ j → CompleteTo G (U i) (U j) ∨ TrimCut G (U i) (U j) d x) :
    ∃ P : Fin t → Finset V, (∀ i, P i ⊆ U i ∧ sz (U i) ≤ sz (P i) + t*(d*sz (U i))) ∧
      ∀ i j, i ≠ j → Test G x (U i) (U j) (P i) (P j) := by
  apply ExactPairs.sync U (fun i => d*sz (U i)) (fun i j => Test G x (U i) (U j))
    (fun _ => mul_nonneg hd (Count.nn _))
  intro i j hij
  rcases hh i j hij.ne with h|⟨X,Y,⟨hx,hy,hx',hy'⟩,he⟩
  · refine ⟨_,Finset.Subset.refl _,_,Finset.Subset.refl _,
      le_add_of_nonneg_right (mul_nonneg hd (Count.nn _)),
      le_add_of_nonneg_right (mul_nonneg hd (Count.nn _)),?_⟩
    intro A ha B hb
    have hc : CompleteTo G A B := fun _ hu _ hv => h _ (ha hu) _ (hb hv)
    exact ⟨Or.inl hc,Or.inl (ExactPairs.reverse hc)⟩
  rw [Count.sub hx] at hx'
  rw [Count.sub hy] at hy'
  refine ⟨X,hx,Y,hy,by linarith only [hx'],by linarith only [hy'],?_⟩
  intro A ha B hb
  have ht : Test G x (U i) (U j) A B := Or.inr ((Count.shrink G ha hb).trans he)
  exact ⟨ht,reverseTest ht⟩

theorem applyTrims (hb : Blocks B U w) (hd : 0 ≤ d) (ht : t*d ≤ 1/2) (hx : 0 ≤ x)
    (hh : ∀ i j, i ≠ j → CompleteTo G (U i) (U j) ∨ TrimCut G (U i) (U j) d x) :
    ∃ P : Fin t → Finset V, Blocks B P (w/2) ∧ SmallError G P x := by
  obtain ⟨P,hp,hf⟩ := coordinate U hd hh
  have hl (i) : sz (U i)/2 ≤ sz (P i) := by
    linarith only [(hp i).2,mul_le_mul_of_nonneg_right ht (Count.nn (U i))]
  have hn (i) : 0 < sz (P i) :=
    (half_pos (Count.pos (hb.1 i).2.1)).trans_le (hl i)
  refine ⟨P,⟨fun i => ⟨(hp i).1.trans (hb.1 i).1,Count.nonempty (hn i),?_⟩,
    fun i j hij => Disjoint.mono (hp i).1 (hp j).1 (hb.2 hij)⟩,?_⟩
  · linarith only [hl i,(hb.1 i).2.2]
  intro i j hij
  rcases hf i j hij with hh|hh
  · exact Dom.zeroBoth hx (Or.inl hh)
  apply (min_le_left _ _).trans
  rw [Count.densityIff (hn i) (hn j)]
  linarith only [hh,mul_le_mul_of_nonneg_left (mul_le_mul (hl i) (hl j)
    (div_nonneg (Count.nn _) (by norm_num)) (hn i).le) hx]

end SixVertexEH.Columns
end
end

-- Source NScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

theorem unit (hu : q ≤ Cut.cap) : q ≤ 1 :=
  (hu.trans Cut.capSmall).trans (by norm_num)

theorem length (hq : 0 < q) (hu : q ≤ Cut.cap) (hd : 0 < d) (hd' : d ≤ 10^20) :
    q^(-(1:ℝ)/10^20) ≤ cutLength q d := by
  refine le_trans ?_ (Nat.le_ceil _)
  exact Real.rpow_le_rpow_of_exponent_ge hq (unit hu) (by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact one_div_le_one_div_of_le hd hd')

theorem lengthT (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : t = cutLength q 200000)
    (hr : 1/40 ≤ r) :
    q^(-(1:ℝ)/10^20) ≤ (t:ℝ)^r := by
  have hh : q^(-(1:ℝ)/200000) ≤ (t:ℝ) := by rw [ht]; exact Nat.le_ceil _
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh (by linarith))
  rw [← Real.rpow_mul hq.le]
  exact Real.rpow_le_rpow_of_exponent_ge hq (unit hu) (by linarith)

theorem precision (hq : 0 < q) (ht : t = cutLength q 200000) :
    1/(t:ℝ)^90 ≤ q^((90:ℝ)/200000) := by
  have hh : q^(-(1:ℝ)/200000) ≤ (t:ℝ) := by rw [ht]; exact Nat.le_ceil _
  refine (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) hh 90)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hq.le,one_div,← Real.rpow_neg hq.le]
  norm_num

theorem successRates (hq : 0 < q) (hu : q ≤ Cut.cap) (hs : q^100/4 ≤ r)
    (hs' : r ≤ q^((90:ℝ)/200000)) :
    q^(-(1:ℝ)/10^20) ≤ r^(-(1:ℝ)/10^13) ∧
      r^(10^6:ℕ) ≤ q^100 ∧ q^(10^12:ℕ) ≤ r^(312*10^6:ℕ)*q^14 := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hs
  have hl : q^101 ≤ r := by
    rw [pow_succ q 100]
    linarith only [hs,mul_le_mul_of_nonneg_left (hu.trans Cut.capSmall) (pow_nonneg hq.le 100),
      show 0 < q^100 by positivity]
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hr hs' (by norm_num))
    rw [← Real.rpow_mul hq.le]
    exact Real.rpow_le_rpow_of_exponent_ge hq (unit hu) (by norm_num)
  · refine (pow_le_pow_left₀ hr.le hs' _).trans ?_
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_natCast q 100]
    exact Real.rpow_le_rpow_of_exponent_ge hq (unit hu) (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (pow_nonneg hq.le _) hl _) (pow_nonneg hq.le _))
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one hq.le (unit hu) (by decide)

theorem cheap (ht : 1000 ≤ τ) : τ*(3*(1/τ^90)^((1:ℝ)/8)) ≤ 1/2 := by
  have ht₀ : 0 < τ := by linarith
  have ht₁ : 1 ≤ τ := by linarith
  have hh : (1/τ^90)^((1:ℝ)/8) ≤ 1/τ^2 := by
    rw [one_div,Real.inv_rpow (by positivity),one_div,← Real.rpow_natCast_mul ht₀.le]
    rw [one_div (τ^2),inv_le_inv₀ (by positivity) (by positivity)]
    rw [← Real.rpow_natCast τ 2]
    exact Real.rpow_le_rpow_of_exponent_le ht₁ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3))
    ht₀.le).trans ?_
  field_simp
  linarith

end SixVertexEH.Columns
end
end

-- Source NWidth.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

theorem widths (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : 1000 ≤ τ)
    (ht' : τ ≤ q^(-(1/100000:ℝ))) (hm : q^12*N ≤ r) :
    q^(10^12:ℕ)*N ≤ r/τ^6 ∧ q^14*N ≤ 1/(5*τ)*r := by
  have ht₀ : 0 < τ := by linarith
  have ht₁ : 1 ≤ τ := by linarith
  have hh : q ≤ 1/τ^6 := by
    simpa using (Cut.reciprocal hq hu ht₀ ht'
      (by norm_num : (1:ℝ)/100000*↑(6:ℕ) ≤ 1))
  have hs : q^13*N ≤ r/τ^6 := by
    rw [pow_succ' q 12]
    rw [mul_assoc]
    exact (mul_le_mul hh hm (by positivity) (by positivity)).trans_eq (by ring)
  have h₁ : q^14*N ≤ q^13*N := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.le (unit hu) (by decide)) (Nat.cast_nonneg _)
  have h₂ : 5*τ ≤ τ^6 := by
    rw [pow_succ τ 5]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith : 5 ≤ τ)
      (le_self_pow₀ ht₁ (by decide : (5:ℕ) ≠ 0))) ht₀.le
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le (unit hu)
    (by decide : 13 ≤ (10^12:ℕ))) (Nat.cast_nonneg _)) hs,?_⟩
  have hr : 0 ≤ r := le_trans (by positivity) hm
  exact (h₁.trans hs).trans ((div_le_div_of_nonneg_left hr (by positivity) h₂).trans_eq (by ring))

theorem finalHalf (hq : 0 < q) (hu : q ≤ Cut.cap) (N : ℕ) :
    q^(10^12:ℕ)*N ≤ (q^14*N)/2 := by
  have he := Profile.dim hq hu (by norm_num : (0:ℝ) < 1)
    (by decide : 14 < (10^12:ℕ))
  have hb : q^(10^12:ℕ) ≤ q^14/2 :=
    by linarith only [he,show 0 < q^14 by positivity]
  exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)).trans_eq (by ring)

theorem success (hq : 0 < q) (hu : q ≤ Cut.cap) (hs : q^100/4 ≤ r)
    (hs' : r ≤ q^((90:ℝ)/200000)) (hb : S ⊆ B) (hw : q^14*N ≤ sz S) (hn : 0 < N)
    (h : ErrorIn Jᶜ S (r^(-(1:ℝ)/10^13)) (r^(312*10^6:ℕ)) (r^(10^6:ℕ)) ∨
        SparsePart J S (r^(312*10^6:ℕ)) (r^(10^6:ℕ))) : goal J A B N q := by
  obtain ⟨hl,he,hb'⟩ := successRates hq hu hs hs'
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hs
  have ht : q^(10^12:ℕ)*N ≤ r^(312*10^6:ℕ)*sz S := by
    refine (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  rcases h with ⟨k,hk,U,hU,hU'⟩|⟨X,hx,hx',hf⟩
  · have herr := flip hU' he
    rw [compl_compl] at herr
    exact Or.inl ⟨k,hl.trans hk,U,Or.inr (relax hU hb ht),herr⟩
  have hz := ht.trans hx'
  refine Or.inr ⟨X,hx.trans hb,Count.nonempty (lt_of_lt_of_le (by positivity) hz),hz,?_⟩
  exact fun v hv => (hf v hv).trans (mul_le_mul_of_nonneg_right he (Count.nn X))

end SixVertexEH.Columns
end
end

-- Source NApply.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

def CutAt (G : SimpleGraph V) (p x : ℝ) :=
  ∀ A B u v, Distinguishes G A B u v → density G A B ≤ p →
    TrimCut G A B (3 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ r : ℝ, x / 4 ≤ r ∧ r ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧
      (ErrorIn G S (r ^ (-(1 : ℝ) / 10 ^ 13)) (r ^ (312 * 10^6 : ℕ)) (r ^ (10^6:ℕ)) ∨
        SparsePart Gᶜ S (r ^ (312 * 10^6 : ℕ)) (r ^ (10^6:ℕ)))

theorem finishCuts {X : Fin k → Finset V} {f : Fin k → V}
    (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : t = cutLength q 200000) (ht₀ : (1000:ℝ) ≤ t)
    (hk : (t:ℝ)^((1:ℝ)/3) ≤ k) (hk' : k ≤ t)
    (hb : Blocks B X (q^14*N)) (hf : Handles J X f)
    (hl : Layout Jᶜ (1/(t:ℝ)^90) X)
    (hc : CutAt Jᶜ (1/(t:ℝ)^90) (q^100)) : goal J A B N q := by
  have ht' : 0 < (t:ℝ) := by linarith
  let d := 3*(1/(t:ℝ)^90)^((1:ℝ)/8)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : k*d ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hd).trans (cheap ht₀)
  by_cases hh : ∀ i j, i ≠ j → CompleteTo Jᶜ (X i) (X j) ∨ TrimCut Jᶜ (X i) (X j) d (q^100)
  · obtain ⟨Y,hy,he⟩ := applyTrims hb hd hd' (by positivity) hh
    have he' := flip he le_rfl
    rw [compl_compl] at he'
    exact Or.inl ⟨k,(lengthT hq hu ht (by norm_num : (1:ℝ)/40 ≤ 1/3)).trans hk,Y,
      Or.inr (relax hy (Finset.Subset.refl _) (finalHalf hq hu _)),he'⟩
  push Not at hh
  obtain ⟨i,j,hij,hn,hn'⟩ := hh
  have he := (hl hij).resolve_left hn
  obtain ⟨r,hr,hr',S,hs,hh⟩ :=
    (hc _ _ _ _ (distinguish hf hb hij) he).resolve_left hn'
  rw [compl_compl] at hh
  have hs' : S ⊆ B ∧ q^14*N ≤ sz S := by
    rcases hs with rfl|rfl
    · exact ⟨(hb.1 i).1,(hb.1 i).2.2⟩
    exact ⟨(hb.1 j).1,(hb.1 j).2.2⟩
  exact success hq hu hr (hr'.trans (precision hq ht)) hs'.1 hs'.2 h.positive hh

theorem finishSample (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : t = cutLength q 200000) (ht₀ : (1000:ℝ) ≤ t)
    (ht' : (t:ℝ) ≤ q^(-(1/100000:ℝ))) (hc : CutAt Jᶜ (1/(t:ℝ)^90) (q^100))
    (hs : Sample.Output J B R N t q) : goal J A B N q := by
  obtain ⟨m,U,e,hm,hb,hm',hh,_,he,hz⟩ := hs
  obtain ⟨hw,hw'⟩ := widths hq hu ht₀ ht' hm
  by_cases ha : AntiIn J B t ((m:ℝ)/(t:ℝ)^6)
  · exact anti ha (ht.symm ▸ length hq hu (by norm_num : (0:ℝ) < 200000) (by norm_num))
      hq (Or.inr ⟨rfl,hw⟩)
  have ha' : ¬ AntiIn Jᶜᶜ B t ((m:ℝ)/(t:ℝ)^6) := by rwa [compl_compl]
  obtain ⟨k,ι,X,hk,hr,hl,hf⟩ := ExactPairs.clean ht₀ h.excluded hb hm' (flip he le_rfl) hz ha'
  have hh' := hf J (Or.inr (compl_compl J).symm) e hh
  have hX : Blocks B X (q^14*N) := by
    refine ⟨fun i => ⟨(hr i).1.trans (hb.1 _).1,(hr i).2.1,?_⟩,
      fun i j hij => Disjoint.mono (hr i).1 (hr j).1 (hb.2 (ι.injective.ne hij))⟩
    refine le_trans ?_ (hr i).2.2
    rw [sz,hm']
    exact hw'
  have hk' : k ≤ t := by simpa using Fintype.card_le_of_injective ι ι.injective
  exact finishCuts h hq hu ht ht₀ hk hk' hX hh' hl hc

end SixVertexEH.Columns
end
end

-- Source NBefore.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Columns
variable {V : Type} {J G : SimpleGraph V} {A B R X Y S : Finset V} {a b : V}
  {q p d x z r w ℓ τ : ℝ} {t k m N n : ℕ} {U P : Fin t → Finset V} {e : Fin t → V}

theorem compare (hq : 0 < q) (hu : q ≤ Cut.cap) (hn : n ≤ 10^12)
    {w : ℝ} (hw : 0 ≤ w) : q^(10^12:ℕ)*w ≤ q^n*w :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le (unit hu) hn) hw

theorem exclusions (hq : 0 < q) (hu : q ≤ Cut.cap) (h : ¬goal J A B N q) :
    ProfileExclusions J A B N q := by
  have hl := length hq hu (by norm_num : (0:ℝ) < 1000) (by norm_num)
  exact ⟨fun ha => h (anti ha hl hq (Or.inl ⟨rfl,compare hq hu (by decide) (Count.nn _)⟩)),
    fun hb => h (thin hb hl (compare hq hu (by decide) (Nat.cast_nonneg _)))⟩

theorem sparseCase (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : t = cutLength q 200000)
    (hc : AntiIn J A (cutLength q 32) (q ^ 4803 * sz A) ∨
      ∃ k : ℕ, ⌈(t : ℝ) ^ ((1 : ℝ) / 40)⌉₊ ≤ k ∧ ThinIn J B k (q ^ 600 * N) (q ^ 100)) :
    goal J A B N q := by
  rcases hc with ha|⟨k,hk,hb⟩
  · exact anti ha (length hq hu (by norm_num) (by norm_num)) hq
      (Or.inl ⟨rfl,compare hq hu (by decide) (Count.nn _)⟩)
  exact thin hb ((lengthT hq hu ht le_rfl).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)))
    (compare hq hu (by decide) (Nat.cast_nonneg _))

theorem range {c : ℝ} (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b ≤ Cut.cap ∧ ∀ q, 0 < q → q ≤ b →
      let t := cutLength q 200000
      (1000:ℝ) ≤ t ∧ (t:ℝ) ≤ q^(-(1/100000:ℝ)) ∧ 1/(t:ℝ)^90 ≤ c := by
  obtain ⟨b,hb,hb',hh⟩ := Inc.threshold (by norm_num : (0:ℝ) < 1/200000)
    (by positivity : (0:ℝ) < 128^40 + 1/c)
  refine ⟨b,hb,hb',?_⟩
  intro q hq hu t
  have he : (128:ℝ)^40+1/c ≤ q^(-(1/200000:ℝ)) := hh q hq hu
  have h₁ : q^(-(1/200000:ℝ)) ≤ (t:ℝ) := by
    unfold t cutLength
    rw [neg_div]
    exact Nat.le_ceil _
  have h₂ := Inc.tRange hq (hu.trans hb') (by linarith only [he,show 0 < 1/c by positivity])
    (show t = cutLength q 200000 from rfl)
  have ht : (1000:ℝ) ≤ t := (by norm_num : (1000:ℝ) ≤ 128^40).trans h₂.1
  have h₃ : 1/c ≤ (t:ℝ)^90 := le_trans (by linarith only [he,h₁] : 1/c ≤ (t:ℝ))
    (le_self_pow₀ (by linarith) (by decide))
  exact ⟨ht,h₂.2.1,(one_div_le_one_div_of_le (by positivity) h₃).trans_eq (by simp)⟩

end SixVertexEH.Columns
end
end

-- Source NEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Columns

/-- Theorem 14.2. The bounds on B use the possibly larger N. -/
theorem thm_14_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
      ColumnSetting J A B R N q →
      (∃ k : ℕ, q ^ (-(1 : ℝ) / 10 ^ 20) ≤ (k : ℝ) ∧ ∃ U : Fin k → Finset (Fin n),
        (Blocks A U (q ^ (10 ^ 12 : ℕ) * sz A) ∨ Blocks B U (q ^ (10 ^ 12 : ℕ) * N)) ∧
        SmallError J U (q ^ 100)) ∨
      ∃ S ⊆ B, S.Nonempty ∧ q ^ (10 ^ 12 : ℕ) * N ≤ sz S ∧ Sparse J (q ^ 100) S := by
  obtain ⟨c,hc,hcut⟩ := thm_13_4
  obtain ⟨b,hb,hb',hr⟩ := Columns.range hc
  obtain ⟨d,hd,hs⟩ := cor_14_6
  obtain ⟨z,hz,hp⟩ := lem_14_10
  refine ⟨min b (min d z),lt_min hb (lt_min hd hz),?_⟩
  intro q hq hu n J A B R N h
  change goal J A B N q
  by_contra hn
  obtain ⟨hu,h₁⟩ := le_min_iff.mp hu
  have hu' := hu.trans hb'
  have he := exclusions hq hu' hn
  let t := cutLength q 200000
  let μ := incidence J R B
  have hg : ∀ X ⊆ B, 1/(t:ℝ)^4 ≤ ∑ x ∈ X, μ x →
      (t:ℝ)^(-(1:ℝ)/10) < conditionalDensity J μ X := by
    intro X hx hw
    by_contra! hh
    exact hn (sparseCase hq hu' (show t = cutLength q 200000 from rfl)
      (hs q hq (le_min_iff.mp h₁).1 n J A B R N h ⟨X,hx,hw,hh⟩))
  have ht : t = cutLength q 200000 := rfl
  obtain ⟨ht₀,ht',hpr⟩ := hr q hq hu
  have ht₁ : 0 < (t:ℝ) := lt_of_lt_of_le (by norm_num) ht₀
  have hx : q^100 < 1/4 :=
    (pow_le_of_le_one hq.le (unit hu') (by decide : (100:ℕ) ≠ 0)).trans_lt
      ((hu'.trans Cut.capSmall).trans_lt (by norm_num))
  have hca : CutAt Jᶜ (1/(t:ℝ)^90) (q^100) :=
    hcut _ (by positivity) hpr _ (by positivity) hx n Jᶜ h.excluded
  exact hn (finishSample h hq hu' ht ht₀ ht' hca (hp q hq (le_min_iff.mp h₁).2 n J A B R N h he hg))

end SixVertexEH
end
end

-- Source VCase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.BothCuts
variable {V : Type} {G J : SimpleGraph V} {A B R X Y S W T : Finset V}
  {a b c u v x y : V} {q p z r w d m l : ℝ} {n t N k : ℕ}

def Prize (G : SimpleGraph V) (S : Finset V) (q : ℝ) :=
  ErrorIn G S (q^(-(1:ℝ)/10^20)) (q^(10^12:ℕ)) (q^100) ∨
    RestrictionIn G S (q^100) (q^(10^12:ℕ)*sz S)

def Result (G : SimpleGraph V) (A B : Finset V) (p z : ℝ) :=
  TrimCut G A B (3*p^((1:ℝ)/8)) z ∨
    ∃ q : ℝ, z/4 ≤ q ∧ q ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧ Prize G S q

theorem sparsePrize (h : SparsePart J S w d) (hw : q^(10^12:ℕ) ≤ w) (hd : d ≤ q^100)
    (hs : J = G ∨ J = Gᶜ) : Prize G S q := by
  obtain ⟨Y,hy,hz,hf⟩ := h
  have he : Sparse J (q^100) Y := fun v hv =>
    (hf _ hv).trans (mul_le_mul_of_nonneg_right hd (Count.nn Y))
  refine Or.inr ⟨Y,hy,(mul_le_mul_of_nonneg_right hw (Count.nn S)).trans hz,?_⟩
  exact hs.elim (fun h => Or.inl (h ▸ he)) (fun h => Or.inr (h ▸ he))

theorem positive (hq : 0 < q) (hu : q ≤ Cut.cap)
    (hh : ErrorIn G S (q^(-(1:ℝ)/10^13)) (q^(312*10^6:ℕ)) (q^(10^6:ℕ)) ∨
      SparsePart Gᶜ S (q^(312*10^6:ℕ)) (q^(10^6:ℕ))) : Prize G S q := by
  have hw := pow_le_pow_of_le_one hq.le (Columns.unit hu) (by decide : 312*10^6 ≤ (10^12:ℕ))
  have he := pow_le_pow_of_le_one hq.le (Columns.unit hu) (by decide : 100 ≤ (10^6:ℕ))
  rcases hh with ⟨k,hk,U,hU,hf⟩|hs
  · exact Or.inl ⟨k,(Real.rpow_le_rpow_of_exponent_ge hq (Columns.unit hu) (by norm_num)).trans hk,
      U,Columns.relax hU (Finset.Subset.refl _) (mul_le_mul_of_nonneg_right hw (Count.nn _)),
      fun _ _ hij => (hf hij).trans he⟩
  exact sparsePrize hs hw he (Or.inr rfl)

theorem adjacent (hq : 0 < q) (hu : q ≤ Cut.cap)
    (hh : (∃ S, (S = A ∨ S = B) ∧ AntiIn J S ⌈q^(-(1:ℝ)/16)⌉₊ (q^20020*sz S)) ∨
      SparsePart J A (q^2) (q^20000)) : ∃ S, (S = A ∨ S = B) ∧ Prize J S q := by
  rcases hh with ⟨S,hs,U,hU,hf⟩|h
  · exact ⟨S,hs,Or.inl ⟨_,Columns.length hq hu (by norm_num : (0:ℝ) < 16) (by norm_num),U,
      Columns.relax hU (Finset.Subset.refl _) (Columns.compare hq hu (by decide) (Count.nn _)),
      fun _ _ hij => Dom.zeroBoth (by positivity) (Or.inr (hf hij))⟩⟩
  exact ⟨A,Or.inl rfl,sparsePrize h
    (pow_le_pow_of_le_one hq.le (Columns.unit hu) (by decide))
    (pow_le_pow_of_le_one hq.le (Columns.unit hu) (by decide)) (Or.inl rfl)⟩

theorem away (h : Columns.goal J A Y B.card q) (hy : Y ⊆ B) :
    ∃ S, (S = A ∨ S = B) ∧ Prize J S q := by
  rcases h with ⟨k,hk,U,hU,he⟩|⟨X,hx,_,hw,hs⟩
  · rcases hU with hh|hh
    · exact ⟨A,Or.inl rfl,Or.inl ⟨k,hk,U,hh,he⟩⟩
    exact ⟨B,Or.inr rfl,Or.inl ⟨k,hk,U,Columns.relax hh hy le_rfl,he⟩⟩
  exact ⟨B,Or.inr rfl,Or.inr ⟨X,hx.trans hy,hw,Or.inl hs⟩⟩

end SixVertexEH.BothCuts
end
end

-- Source VSeparate.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.BothCuts
variable {V : Type} {G J : SimpleGraph V} {A B R X Y S W T : Finset V}
  {a b c u v x y : V} {q p z r w d m l : ℝ} {n t N k : ℕ}

theorem separate (hg : Avoids Jᶜ domino) (h : Distinguishes J A B u v) (hn : ¬J.Adj u v)
    (hy : Y ⊆ B) (ha : a ∈ A) (hb : b ∈ A) (he : J.Adj a b) :
    Anticomplete J (trace J a Y \ trace J b Y) (trace J b Y \ trace J a Y) := by
  intro x hx y hy' hxy
  obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy',hy''⟩ := Finset.mem_sdiff.mp hy'
  obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy',hby⟩ := Finset.mem_filter.mp hy'
  obtain ⟨_,_,_,_,_,_,_,_,hu,hu',hv,hv'⟩ := h
  exact Low.triangles hg he (hu _ ha).symm (hu _ hb).symm hxy
    (hv _ (hy hx)).symm (hv _ (hy hy')).symm hax hby
    (fun e => hy'' (Finset.mem_filter.mpr ⟨hy',e⟩)) (fun e => hv' _ ha e.symm)
    (fun e => hx' (Finset.mem_filter.mpr ⟨hx,e⟩)) (fun e => hv' _ hb e.symm)
    (hu' _ (hy hx)) (hu' _ (hy hy')) hn

theorem setting (hg : Avoids Jᶜ domino) (h : Distinguishes J A B u v) (hn : ¬J.Adj u v)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (hy : Y ⊆ B) (hr : R ⊆ A)
    (hs : q^((1:ℝ)/8)*sz A ≤ sz R)
    (hd : ∀ a ∈ R, q^2*sz B ≤ sz (trace J a Y) ∧ sz (trace J a Y) ≤ Real.sqrt q*sz B)
    (hf : ∀ b ∈ B, sz (R.filter (fun a => b ∈ trace J a Y)) ≤ Real.sqrt q*sz A) :
    ColumnSetting J A Y R B.card q := by
  have h₁ := Columns.unit hu
  refine ⟨hg,Finset.card_pos.mpr h.2.1,h.1,Disjoint.mono_right hy h.2.2.1,
    Finset.card_le_card hy,hr,?_,fun a ha => (hd a ha).1,?_,
    fun _ ha _ hb => separate hg h hn hy (hr ha) (hr hb)⟩
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hq h₁
      (by norm_num : (1:ℝ)/8 ≤ 1/4)) (Count.nn A)).trans hs
  intro b hb
  have he : trace J b R = R.filter (fun a => b ∈ trace J a Y) := by
    ext a
    simp [trace,hb,adj_comm]
  rw [he]
  refine (hf b (hy hb)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [← mul_assoc,← Real.rpow_add hq,Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num))
    (Count.nn A)

end SixVertexEH.BothCuts
end
end

-- Source VEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open BothCuts

/-- Corollary 15.1. The common small-cut alternative in either orientation. -/
theorem cor_15_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ F, (F = G ∨ F = Gᶜ) → ∀ A B u v, Distinguishes F A B u v → density F A B ≤ p →
    TrimCut F A B (3 * p ^ ((1 : ℝ) / 8)) x ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ S, (S = A ∨ S = B) ∧
      (ErrorIn F S (q ^ (-(1 : ℝ) / 10 ^ 20)) (q ^ (10 ^ 12 : ℕ)) (q ^ 100) ∨
       RestrictionIn F S (q ^ 100) (q ^ (10 ^ 12 : ℕ) * sz S)) := by
  obtain ⟨c,hc,hg⟩ := thm_13_4
  obtain ⟨d,hd,hj⟩ := lem_14_1
  obtain ⟨w,hw,ht⟩ := lem_13_3
  obtain ⟨z,hz,hc'⟩ := thm_14_2
  refine ⟨min Cut.cap (min c (min d (min w z))),
    lt_min Cut.capPos (lt_min hc (lt_min hd (lt_min hw hz))),?_⟩
  intro p hp hu x hx hx' n G he F hf A B u v h hh
  obtain ⟨hp',h₁⟩ := le_min_iff.mp hu
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₁
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₃
  obtain ⟨h₆,h₇⟩ := le_min_iff.mp h₅
  have hcost : 2*p^((1:ℝ)/8) ≤ 3*p^((1:ℝ)/8) :=
    by linarith [Real.rpow_nonneg hp.le (1/8:ℝ)]
  rcases hf with rfl|rfl
  · rcases hg p hp h₂ x hx hx' n F he A B u v h hh with hc|⟨q,hq,hq',S,hs,hr⟩
    · exact Or.inl hc
    exact Or.inr ⟨q,hq,hq',S,hs,positive (by linarith) (hq'.trans hp') hr⟩
  have he' : Avoids Gᶜᶜ domino := by rwa [compl_compl]
  by_cases ha : Gᶜ.Adj u v
  · rcases hj p hp h₄ x hx hx' n Gᶜ he' A B u v h ha hh with hc|⟨q,hq,hq',hr⟩
    · exact Or.inl (Cut.enlarge hc hcost)
    exact Or.inr ⟨q,hq,hq',adjacent (by linarith) (hq'.trans hp') hr⟩
  obtain ⟨X,Y,hs,hf⟩ := ht p hp h₆ x hx hx' n Gᶜ A B h.1 h.2.1 h.2.2.1 hh
  rcases hf with htrim|⟨q,hq,hq',R,hr,hr',hrow,hcol⟩
  · exact Or.inl (Cut.enlarge ⟨X,Y,hs,htrim⟩ hcost)
  have hq₀ : 0 < q := by linarith
  have hy := setting he' h ha hq₀ (hq'.trans hp') hs.2.1 (hr.trans hs.1) hr' hrow (by
    intro b hb
    refine le_trans (Count.mono ?_) (hcol b hb)
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ha)
  exact Or.inr ⟨q,hq,hq',away (hc' q hq₀ (hq'.trans h₇) n Gᶜ A Y R B.card hy) hs.2.1⟩

end SixVertexEH
end
end

-- Source RCommon.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Renew
open ExactPairs
variable {V : Type} {G J : SimpleGraph V} {A B W X Y S T : Finset V}
  {a b u v x y : V} {q p z r w d m l : ℝ} {k n t : ℕ}
  {U P L : Fin t → Finset V} {Z : SimpleGraph (Fin t)} {i j : Fin t}

def few (G : SimpleGraph V) (W : Finset V) (d : ℝ) :=
  W.filter (fun x => (degIn G x W:ℝ) < d*sz W)

theorem small (h : ¬RestrictionIn G X p (sz X/5)) (hj : J = G ∨ J = Gᶜ)
    (hw : W ⊆ X) (hs : sz X/5 ≤ sz W/4) (hp : 0 ≤ p) (hd : 4*d ≤ p) :
    sz (few J W d) < sz W/4 := by
  by_contra! hm
  let H := few J W d
  have hh : H ⊆ W := Finset.filter_subset _ _
  have hf : Sparse J p H := by
    intro v hv
    refine (Count.degMono J v hh).trans ((Finset.mem_filter.mp hv).2.le.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hd (Count.nn W),mul_le_mul_of_nonneg_left hm hp]
  refine h ⟨H,hh.trans hw,hs.trans hm,?_⟩
  exact hj.elim (fun he => Or.inl (he ▸ hf)) (fun he => Or.inr (he ▸ hf))

theorem average (hw : 0 < sz W)
    (h : ∀ a ∈ T, d*sz W ≤ (degIn G a W:ℝ)) :
    ∃ a ∈ W, d*sz T ≤ sz (trace G a T) := by
  obtain ⟨a,ha,hh⟩ := Average.atLeast (fun a => (degIn G a T:ℝ)) (Count.nonempty hw)
  have hs := Count.lower h
  rw [Count.swap,Count.sumDegree] at hs
  refine ⟨a,ha,?_⟩
  change d*sz T ≤ (degIn G a T:ℝ)
  apply le_of_mul_le_mul_left _ hw
  linarith only [hs,hh]

theorem common (h : ¬RestrictionIn G X p (sz X/5)) (hw : W ⊆ X)
    (hs : sz X/5 ≤ sz W/4) (hn : 0 < sz W) (hp : 0 ≤ p) (hd : 4*d ≤ p) (hd' : 0 < d) :
    ∃ a ∈ W, ∃ b ∈ W, ∃ S ⊆ W, d^2*sz W/2 ≤ sz S ∧ Full Gᶜ a S ∧ Full G b S := by
  let D := few G W d ∪ few Gᶜ W d
  let T := W \ D
  have ht : sz W/2 ≤ sz T := by
    have h₁ := small h (Or.inl rfl) hw hs hp hd
    have h₂ := small h (Or.inr rfl) hw hs hp hd
    have hh : sz D ≤ sz W/2 := by
      unfold D
      linarith only [Count.unionBound (few G W d) (few Gᶜ W d),h₁,h₂]
    unfold T
    linarith only [hh,Profile.eraseBound W D]
  have hh (x) (hx : x ∈ T) :
      d*sz W ≤ (degIn G x W:ℝ) ∧ d*sz W ≤ (degIn Gᶜ x W:ℝ) := by
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    exact ⟨le_of_not_gt (fun he => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,he⟩))),
      le_of_not_gt (fun he => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,he⟩)))⟩
  obtain ⟨a,ha,ha'⟩ := average hn (G:=Gᶜ) (fun x hx => (hh x hx).2)
  obtain ⟨b,hb,hb'⟩ := average hn (G:=G) (T:=trace Gᶜ a T)
    (fun x hx => (hh x (Count.traceSub _ _ _ hx)).1)
  refine ⟨a,ha,b,hb,trace G b (trace Gᶜ a T),
    (Count.traceSub ..).trans ((Count.traceSub ..).trans Finset.sdiff_subset),?_,?_,?_⟩
  · linarith only [hb',mul_le_mul_of_nonneg_left ha' hd'.le,
      mul_le_mul_of_nonneg_left ht (sq_nonneg d)]
  · intro x hx
    have he : x ∈ trace Gᶜ a T := Count.traceSub _ _ _ hx
    simp only [trace,Finset.mem_filter] at he
    exact he.2
  exact fun _ hx => (Finset.mem_filter.mp hx).2

end SixVertexEH.Renew
end
end

-- Source RSelect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Renew
open ExactPairs
variable {V : Type} {G J : SimpleGraph V} {A B W X Y S T : Finset V}
  {a b u v x y : V} {q p z r w d m l : ℝ} {k n t : ℕ}
  {U P L : Fin t → Finset V} {Z : SimpleGraph (Fin t)} {i j : Fin t}

theorem remove (X : Finset V) (i : Fin t) (F : Fin t → Finset V)
    (h : ∀ j, i ≠ j → sz (F j) ≤ d) (hd : 0 ≤ d) :
    ∃ S ⊆ X, sz X ≤ sz S + t*d ∧ ∀ j, i ≠ j → ∀ x ∈ S, x ∉ F j := by
  let T := Finset.univ.erase i
  let D := T.biUnion F
  have hc : sz D ≤ t*d := by
    refine (Count.biBound ..).trans ((Finset.sum_le_sum (fun j hj =>
      h j (Finset.mem_erase.mp hj).1.symm)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp)) hd
  refine ⟨X \ D,Finset.sdiff_subset,by linarith only [hc,Profile.eraseBound X D],?_⟩
  intro j hij x hx hh
  exact (Finset.mem_sdiff.mp hx).2
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩,hh⟩)

theorem badSize (hx : 0 < sz X) (hy : 0 < sz Y) (hd : 0 < d)
    (h : density G X Y ≤ d^2) : sz (bad G X Y (d*sz Y)) ≤ d*sz X := by
  have hs : bad G X Y (d*sz Y) ⊆ X := Finset.filter_subset _ _
  apply le_of_mul_le_mul_right _ (show 0 < d*sz Y by positivity)
  refine (Count.lower (G:=G) (Y:=Y) (fun _ ha => (Finset.mem_filter.mp ha).2.le)).trans ?_
  exact (Count.crossMono G hs Y).trans (((Count.densityIff hx hy).mp h).trans_eq (by ring))

structure Pair (G : SimpleGraph V) (Z : SimpleGraph (Fin t)) (U : Fin t → Finset V)
    (d w : ℝ) (i : Fin t) (a b : V) (X : Finset V) : Prop where
  sub : X ⊆ U i
  width : w*sz (U i) ≤ sz X
  fst : a ∈ U i
  snd : b ∈ U i
  left : Full Gᶜ a X
  right : Full G b X
  control : ∀ j, i ≠ j → ∀ v ∈ ({a,b} : Finset V),
    sz (trace (errGraph G Z i j) v (U j)) ≤ d*sz (U j)

theorem select (hu : ∀ i, 0 < sz (U i))
    (he : ∀ i j, i ≠ j → density (errGraph G Z i j) (U i) (U j) ≤ d^2)
    (hd : 0 < d) (ht : t*d ≤ 1/5) (hp : 0 ≤ p) (hz : 0 < z) (hz' : 4*z ≤ p)
    (i : Fin t) (hn : ¬RestrictionIn G (U i) p (sz (U i)/5)) :
    ∃ a b X, Pair G Z U d (z^2/4) i a b X := by
  let F := fun j => bad (errGraph G Z i j) (U i) (U j) (d*sz (U j))
  have hh (j) (hij : i ≠ j) : sz (F j) ≤ d*sz (U i) := badSize (hu i) (hu j) hd (he i j hij)
  obtain ⟨W,hw,hw',hf⟩ := remove (U i) i F hh (mul_pos hd (hu i)).le
  have hs : sz (U i)/5 ≤ sz W/4 := by
    linarith only [hw',mul_le_mul_of_nonneg_right ht (hu i).le]
  obtain ⟨a,ha,b,hb,X,hx,hl,h₁,h₂⟩ := common hn hw hs (by linarith only [hs,hu i]) hp hz' hz
  refine ⟨a,b,X,hx.trans hw,?_,hw ha,hw hb,h₁,h₂,?_⟩
  · linarith only [hl,mul_le_mul_of_nonneg_left hs (sq_nonneg z),
      mul_pos (sq_pos_of_pos hz) (hu i)]
  intro j hij v hv
  have hm : v ∈ W := by
    rcases Finset.mem_insert.mp hv with rfl|hh
    · exact ha
    exact (Finset.mem_singleton.mp hh).symm ▸ hb
  by_contra! hn
  exact hf j hij v hm (Finset.mem_filter.mpr ⟨hw hm,hn⟩)

end SixVertexEH.Renew
end
end
