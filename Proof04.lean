import Proof03
import Proof02

-- Source Erase.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Clean
variable {U V W : Type} {G : SimpleGraph V} {F : SimpleGraph U} {H : SimpleGraph W}
  {γ α b η q : ℝ} {p : U} {T : ℕ} {B : Fin T → Finset V}

/-- Pin all images other than the parent of the extra leaf inside a block. -/
theorem fixImages [Fintype U] [Fintype V] (p : U)
    (hv : Viral F b) (hγ : 0 < γ) (hγ' : γ ≤ 1/2) {X : Finset V} (hx : X.Nonempty)
    (hno : ¬ RestrictionIn G Finset.univ γ (γ^b * sz X)) :
    ∃ (g : {u // u ≠ p} → V) (Y : Finset V), Y ⊆ X ∧
      (∀ u, g u ∈ X) ∧ γ^b * sz X ≤ sz Y ∧
      ∀ y ∈ Y, ∃ f : F ↪g G, f p = y ∧ ∀ u : {u // u ≠ p}, f u.val = g u := by
  obtain ⟨K,i,hi⟩ := Bootstrap.realise G X
  have hi' (v) : i v ∈ X := by
    apply (show Finset.univ.map i.toEmbedding ⊆ X from hi.le)
    exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hn : 0 < X.card := Finset.card_pos.mpr hx
  have : Nonempty (Fin X.card) := ⟨⟨0,hn⟩⟩
  rcases hv.2 _ hγ hγ' X.card hn K with h|h
  · exact (hno (Bulk.restrMap i h le_rfl le_rfl)).elim
  have hc : γ^b*(Fintype.card (Fin X.card):ℝ)^Fintype.card U ≤ copies F K := by simpa using h
  obtain ⟨g,Y,hY,hg⟩ := LeafStep.pin p hc
  rw [Fintype.card_fin] at hY
  refine ⟨fun u => i (g u),Y.map i.toEmbedding,?_,fun _ => hi' _,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact hi' _
  · simpa [sz] using hY
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨f,hf,hg⟩ := hg a ha
    exact ⟨i.comp f,congrArg i hf,fun u => congrArg i (hg u)⟩

def low (G : SimpleGraph V) (B : Fin T → Finset V) (η : ℝ) (i j : Fin T) : Prop :=
  i ≠ j ∧ density G (B i) (B j) ≤ η^2

theorem lowFlip {i j : Fin T} (h : low G B η i j) : low G B η j i :=
  ⟨h.1.symm,(Count.densitySwap ..).trans_le h.2⟩

/-- Remove the vertices of excessive degree into any low-density partner. -/
theorem thin (hne : ∀ i, 0 < sz (B i)) (hl : 0 < η) (ht : T*η ≤ 1/2) (i : Fin T) :
    ∃ Z ⊆ B i, sz (B i)/2 ≤ sz Z ∧ ∀ j, ∀ z ∈ Z, low G B η i j →
      (degIn G z (B j):ℝ) ≤ η * sz (B j) := by
  let P := fun j z => low G B η i j → (degIn G z (B j):ℝ) ≤ η*sz (B j)
  have h (j) : ∃ Z ⊆ B i, sz (B i) - η*sz (B i) ≤ sz Z ∧ ∀ z ∈ Z, P j z := by
    by_cases h : low G B η i j
    · have hb := (Count.densityIff (hne i) (hne j)).mp h.2
      have he : (cross G (B i) (B j):ℝ) ≤ η*sz (B i)*(η*sz (B j)) :=
        hb.trans_eq (by ring)
      obtain ⟨Y,hy,hs,hY⟩ := Count.truncate (mul_pos hl (hne j)) he
      exact ⟨Y,hy,hs,fun z hz _ => hY z hz⟩
    · exact ⟨B i,Finset.Subset.refl _,sub_le_self _ (mul_nonneg hl.le (hne i).le),
        fun _ _ he => (h he).elim⟩
  obtain ⟨Z,hz,hs,hZ⟩ := Count.meetAll P h
  rw [Fintype.card_fin] at hs
  exact ⟨Z,hz,by linarith [mul_le_mul_of_nonneg_right ht (hne i).le],hZ⟩

/-- Prune the candidate parent vertices against all pins of the partner blocks. -/
theorem prune [Fintype U] {g : Fin T → {u // u ≠ p} → V} {X : Finset V}
    (i : Fin T) (hl : 0 < η) (hh : T*Fintype.card U*η ≤ α/4)
    (hg : ∀ j, ∀ u, low G B η j i → (degIn G (g j u) (B i):ℝ) ≤ η * sz (B i))
    (hx : X ⊆ B i) (hs : α*sz (B i)/2 ≤ sz X) :
    ∃ Y ⊆ X, α*sz (B i)/4 ≤ sz Y ∧
      ∀ j, ∀ u, low G B η j i → EmptyTo G (g j u) Y := by
  let I := Fin T × {u // u ≠ p}
  let P := fun r : I => fun y => low G B η r.1 i → ¬ G.Adj (g r.1 r.2) y
  have h (r : I) : ∃ Y ⊆ X, sz X - η*sz (B i) ≤ sz Y ∧ ∀ y ∈ Y, P r y := by
    by_cases h : low G B η r.1 i
    · let a := g r.1 r.2
      have hd := (Count.degMono G a hx).trans (hg _ _ h)
      refine ⟨X \ trace G a X,Finset.sdiff_subset,?_,?_⟩
      · rw [Count.sub (Count.traceSub ..)]
        exact sub_le_sub_left hd _
      · intro y hy _ hadj
        obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
        exact hn (Finset.mem_filter.mpr ⟨hy,hadj⟩)
    · exact ⟨X,Finset.Subset.refl _,sub_le_self _ (mul_nonneg hl.le (Count.nn _)),
        fun _ _ he => (h he).elim⟩
  obtain ⟨Y,hy,hY,hp⟩ := Count.meetAll P h
  refine ⟨Y,hy,?_,fun j u he y hy => hp (j,u) y hy he⟩
  have hi : (Fintype.card I:ℝ) ≤ T*(Fintype.card U:ℝ) := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_le_of_injective _
      (Subtype.val_injective (p := fun u => u ≠ p)))) (Nat.cast_nonneg _)
  have h₁ := (mul_le_mul_of_nonneg_right hi hl.le).trans hh
  linarith [mul_le_mul_of_nonneg_right h₁ (Count.nn (B i))]

/-- A nearly homogeneous family in the original graph becomes a layout in
the complement. On the sparse pairs every surviving edge would add a leaf. -/
theorem purify [Fintype U] [Fintype V] (ha : AddsLeaf F H p) (hv : Viral F b)
    (hf : Avoids G H) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (hα : 0 < α) (hα' : α ≤ γ^b)
    (hl : 0 < η) (ht : T*η ≤ 1/2) (hh : T*Fintype.card U*η ≤ α/4)
    (hq : 0 ≤ q) (hη : η^2 ≤ q*(α/4)^2)
    {w : ℝ} (hw : 0 < w) (hb : ∀ i, w ≤ sz (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hpair : Pairwise fun i j => density G (B i) (B j) ≤ η^2 ∨
      1-η^2 ≤ density G (B i) (B j)) :
    RestrictionIn G Finset.univ γ (α*w/2) ∨
      ∃ C : Fin T → Finset V, (∀ i, C i ⊆ B i ∧ α*w/4 ≤ sz (C i)) ∧ Layout Gᶜ q C := by
  by_cases hno : RestrictionIn G Finset.univ γ (α*w/2)
  · exact .inl hno
  right
  have hne (i) := hw.trans_le (hb i)
  choose Z hz hhZ hz' using thin (G := G) hne hl ht
  have hp (i) : (Z i).Nonempty := Count.nonempty
    ((half_pos (hne i)).trans_le (hhZ i))
  have hbase (i) : α * sz (B i) / 2 ≤ γ^b * sz (Z i) := by
    rw [mul_div_assoc]
    exact mul_le_mul hα' (hhZ i) (half_pos (hne i)).le (by positivity)
  have hn (i) : ¬ RestrictionIn G Finset.univ γ (γ^b * sz (Z i)) := by
    intro h
    exact hno (Draws.weaken h le_rfl ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb i) hα.le) (by norm_num)).trans (hbase i)))
  choose g X hx hg hX hpin using fun i => fixImages p hv hγ hγ' (hp i) (hn i)
  choose C hc hC hclean using fun i => prune (g := g) i hl hh
    (fun j u => hz' j i _ (hg j u)) ((hx i).trans (hz i)) ((hbase i).trans (hX i))
  have hsub (i) : C i ⊆ B i := ((hc i).trans (hx i)).trans (hz i)
  have hsize (i) : α/4*sz (B i) ≤ sz (C i) := by linarith [hC i]
  have hcp (i) : 0 < sz (C i) := (mul_pos (by positivity) (hne i)).trans_le (hsize i)
  refine ⟨C,fun i => ⟨hsub i,le_trans ?_ (hC i)⟩,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) hα.le) (by norm_num)
  intro i j hij
  rcases hpair hij with h|h
  · left
    intro x hxi y hyj
    have hneq : ∀ z ∈ B i, z ≠ y := fun z hz h => Finset.disjoint_left.mp (hd hij) hz
      (h.symm ▸ hsub _ hyj)
    refine (G.compl_adj ..).mpr ⟨hneq x (hsub _ hxi),?_⟩
    intro hxy
    obtain ⟨f,hf',he⟩ := hpin i x (hc _ hxi)
    apply hf
    apply LeafStep.extend ha f y
    · intro u
      by_cases hu : u = p
      · rw [hu,hf']; exact hxy.ne.symm
      · have hm : f u = g i ⟨u,hu⟩ := he ⟨u,hu⟩
        rw [hm]
        exact (hneq _ (hz i (hg i _))).symm
    · intro u
      constructor
      · intro he'
        by_contra hu
        exact hclean j i ⟨u,hu⟩ ⟨hij,h⟩ y hyj (by rw [← he];exact he'.symm)
      · rintro rfl
        rw [hf']
        exact hxy.symm
  · right
    have hdc := Count.denseCompl (hd hij) (hne i) (hne j) h
    refine Count.thick (hsub i) (hsub j) (hcp i) (hcp j) hdc ?_
    calc
      _ ≤ q*(α/4)^2 * sz (B i) * sz (B j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (hne i).le) (hne j).le
      _ = q * (α/4*sz (B i)) * (α/4*sz (B j)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hsize i) hq) (hsize j)
        (mul_nonneg (by positivity) (hne j).le) (mul_nonneg hq (hcp i).le)

end SixVertexEH.Clean
end
end

-- Source Grow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Clean
variable {V : Type} {T : ℕ} {J : SimpleGraph V} {B : Fin T → Finset V}
  {e : Fin T → V} {w x q : ℝ}

def Longer [Fintype V] (J : SimpleGraph V) (T : ℕ) (w x : ℝ) : Prop :=
  ∃ k : ℕ, T^2 ≤ k ∧ (k:ℝ) ≤ 1 / x^2 ∧
    ∃ C : Fin k → Finset V, ∃ f r, RootedComb J Finset.univ C f r (w / (k:ℝ)^13)

theorem privSub (J : SimpleGraph V) (P S : Finset V) (x : V) : Cover.priv J P S x ⊆ P :=
  Finset.filter_subset _ _

/-- Private neighborhoods in one tooth give teeth of a new comb. The old
handle of this tooth is its root. -/
theorem grow [Fintype V] {i j : Fin T} (hij : i ≠ j)
    (hb : Blocks Finset.univ B w) (he : Handles J B e) (hw : 0 < w)
    {S : Finset V} (hs : S ⊆ B i)
    (h₁ : T^2 ≤ S.card) (h₂ : sz S ≤ 1/x^2)
    (hpriv : ∀ v ∈ S, sz (B j) / sz S^13 ≤ sz (Cover.priv J (B j) S v)) :
    Longer J T w x := by
  let h : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f := fun k => (h k).val
  have hfi : Function.Injective f := Subtype.val_injective.comp h.injective
  have hf (k) : f k ∈ S := (h k).property
  let C := fun k => Cover.priv J (B j) S (f k)
  have hc (k) : C k ⊆ B j := privSub ..
  have hT : 0 < T := (Nat.zero_le i.val).trans_lt i.isLt
  have hsp : 0 < sz S := Nat.cast_pos.mpr ((pow_pos hT 2).trans_le h₁)
  have hwidth (k) : w / sz S^13 ≤ sz (C k) :=
    (div_le_div_of_nonneg_right (hb.1 j).2.2 (by positivity)).trans (hpriv _ (hf k))
  have hh {v u} (h : u ∈ Cover.priv J (B j) S v) :
      u ∈ B j ∧ J.Adj v u ∧ ∀ a ∈ S, a ≠ v → ¬ J.Adj a u := by
    unfold Cover.priv at h
    simpa only [Finset.mem_filter] using h
  refine ⟨S.card,h₁,h₂,C,f,e j,⟨?_,?_⟩,⟨hfi,?_⟩,Finset.mem_univ _,?_⟩
  · intro k
    exact ⟨Finset.subset_univ _,Count.nonempty
      ((by positivity : 0 < w / sz S^13).trans_le (hwidth k)),hwidth k⟩
  · exact fun k l hkl => Cover.privDisjoint (hf l) (hfi.ne hkl)
  · intro k l
    refine ⟨fun h => Finset.disjoint_left.mp (hb.2 hij) (hs (hf k)) (hc l h),?_⟩
    intro v hv
    obtain ⟨_,ha,hb⟩ := hh hv
    refine ⟨fun h => ?_,?_⟩
    · by_contra hne
      exact hb _ (hf k) (hfi.ne hne) h
    · rintro rfl; exact ha
  · intro k
    refine ⟨Finset.mem_univ _,?_,?_,fun h => (he.2 j j).1 (hc k h),?_⟩
    · intro h
      exact (he.2 j i).1 (h.symm ▸ hs (hf k))
    · intro h
      exact hij.symm (((he.2 j i).2 _ (hs (hf k))).mp h)
    · exact fun v hv => ((he.2 j j).2 v (hc k hv)).mpr rfl

theorem fourthRoot (hx : 0 < x) (hx' : x ≤ 1/4) :
    (4/x)^((1:ℝ)/4) ≤ 1/x^2 := by
  have h : 4/x ≤ (1/x^2)^4 := by
    rw [div_pow,one_pow,← pow_mul,show 2*4 = (8:ℕ) from rfl,div_le_div_iff₀ hx (by positivity)]
    have hh : x^8 ≤ x^2 := pow_le_pow_of_le_one hx.le (by linarith) (by decide)
    nlinarith
  have ht := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ ((4:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at ht
  simpa [one_div] using ht

/-- Apply the sparse-pair lemma in both orders. A common intersection of
the retained sets handles all partners at once. -/
theorem improve [Fintype V] (hb : Blocks Finset.univ B w) (he : Handles J B e) (hw : 0 < w)
    (hx : 0 < x) (hx' : x ≤ 1/4) (hq : 0 < q) (hq' : q ≤ 1/2^40)
    (hlim : (T:ℝ)^2 ≤ 1/2*q^(-(1:ℝ)/4))
    (hδ : 4*T*q^((1:ℝ)/8) ≤ 1/2) (hl : Layout J q B) :
    LayoutIn J Finset.univ T (w/2) x ∨ Longer J T w x := by
  by_cases hlong : Longer J T w x
  · exact .inr hlong
  left
  let δ := 2*q^((1:ℝ)/8)
  have hδ' : 0 ≤ δ := by unfold δ;positivity
  have hs (i) : 0 < sz (B i) := hw.trans_le (hb.1 i).2.2
  have pairs (i j : Fin T) : ∃ X Y : Finset V, X ⊆ B i ∧ Y ⊆ B j ∧
      sz (B i) - sz X ≤ δ*sz (B i) ∧ sz (B j) - sz Y ≤ δ*sz (B j) ∧
      (i ≠ j → CompleteTo J (B i) (B j) ∨ (cross J X Y:ℝ) ≤ x*sz (B i)*sz (B j)/4) := by
    by_cases hc : i ≠ j → CompleteTo J (B i) (B j)
    · exact ⟨B i,B j,Finset.Subset.refl _,Finset.Subset.refl _,by nlinarith [hs i],
        by nlinarith [hs j],fun h => .inl (hc h)⟩
    push Not at hc
    obtain ⟨hij,hn⟩ := hc
    rcases lem_4_3 J (B i) (B j) q x
      ⟨hb.2 hij,(hb.1 i).2.1,(hb.1 j).2.1,hq,hq',(hl hij).resolve_left hn,hx,hx'⟩ with
      ⟨X,Y,hX,hY,h₁,h₂,h₃,_⟩|⟨S,hS,h₁,h₂,h₃⟩
    · rw [Count.sub hX] at h₁
      rw [Count.sub hY] at h₂
      exact ⟨X,Y,hX,hY,h₁,h₂,fun _ => .inr h₃⟩
    · have h₁' : T^2 ≤ S.card := by
        have h := hlim.trans h₁
        unfold sz at h
        exact_mod_cast h
      exfalso
      apply hlong
      apply grow hij hb he hw hS h₁' (h₂.trans (fourthRoot hx hx'))
      intro v hv
      refine (h₃ v hv).trans_eq ?_
      symm
      exact congrArg sz (Finset.filter_congr_decidable ..)
  choose X Y hX hY h₁ h₂ h₃ using pairs
  have all (i : Fin T) : ∃ C ⊆ B i, sz (B i)/2 ≤ sz C ∧ ∀ j, C ⊆ X i j ∩ Y j i := by
    have h (j : Fin T) : X i j ∩ Y j i ⊆ B i ∧
        sz (B i) - sz (X i j ∩ Y j i) ≤ 2*δ*sz (B i) := by
      exact ⟨Finset.inter_subset_left.trans (hX i j),
        (Count.overlap (hX i j) (hY j i)).trans (by linarith [h₁ i j,h₂ j i])⟩
    obtain ⟨C,hc,hc',hh⟩ := Count.meet (fun j => X i j ∩ Y j i) h
    rw [Fintype.card_fin] at hc'
    refine ⟨C,hc,?_,hh⟩
    have h₄ : (T:ℝ)*(2*δ) ≤ 1/2 := by unfold δ;linarith
    linarith [mul_le_mul_of_nonneg_right h₄ (hs i).le]
  choose C hc hc' hi using all
  have hp (i) := (half_pos (hs i)).trans_le (hc' i)
  refine ⟨C,⟨fun i => ⟨Finset.subset_univ _,Count.nonempty (hp i),?_
    ⟩,disjoint hb.2 hc⟩,?_⟩
  · exact (div_le_div_of_nonneg_right (hb.1 _).2.2 (by norm_num)).trans (hc' _)
  intro i j hij
  rcases h₃ i j hij with h|h
  · exact .inl fun _ ha _ hb => h _ (hc i ha) _ (hc j hb)
  · right
    rw [Count.densityIff (hp i) (hp j)]
    refine ((Count.shrink J ((hi i j).trans Finset.inter_subset_left)
      ((hi j i).trans Finset.inter_subset_right)).trans h).trans ?_
    have h₄ := mul_le_mul (hc' i) (hc' j) (half_pos (hs j)).le (hp i).le
    linarith [mul_le_mul_of_nonneg_left h₄ hx.le]

end SixVertexEH.Clean
end
end

-- Source Gain.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Clean
variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V} {p : U}
  {b D u : ℝ} {a P T m : ℕ}

/-- Calibration for one application of the cell, leaf and peeling bounds. -/
structure Tune (t f b u m α η q : ℝ) (K : ℕ) : Prop where
  gamma : 1/t^5 ≤ 1/2
  alpha : 0 < α
  alpha_le : α ≤ (1/t^5)^b
  small : α ≤ 1
  pos : 0 < η
  trim : t*η ≤ 1/2
  pins : t*f*η ≤ α/4
  dense : η^2 ≤ q*(α/4)^2
  peel : 0 < q
  peel_le : q ≤ 1/2^40
  longer : t^2 ≤ 1/2*q^(-(1:ℝ)/4)
  keep : 4*t*q^((1:ℝ)/8) ≤ 1/2
  sparse : 8*t^2*m^(-u) ≤ η^2
  restr : m^(-u/2) ≤ 1/t^5
  cost : 64*m^2 ≤ α*t^K

theorem rpowCost {t : ℝ} (ht : 1 ≤ t) (h : (a:ℝ) ≤ P*u) :
    (t^P)^(-u) ≤ 1/t^a := by
  have h₀ : 0 < t := by linarith
  have he := Real.rpow_le_rpow_of_exponent_le ht h
  rw [Real.rpow_natCast,Real.rpow_natCast_mul h₀.le] at he
  rw [Real.rpow_neg (by positivity),← one_div]
  exact one_div_le_one_div_of_le (by positivity) he

theorem peelTune {t : ℝ} (ht : 8 ≤ t) :
    1/t^16 ≤ 1/2^40 ∧
    t^2 ≤ 1/2*(1/t^16)^(-(1:ℝ)/4) ∧
    4*t*(1/t^16)^((1:ℝ)/8) ≤ 1/2 := by
  have ht' : 0 < t := by linarith
  have hp : (1/t^16)^(-(1:ℝ)/4) = t^4 := by
    rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul ht'.le]
    norm_num
  have hq : (1/t^16)^((1:ℝ)/8) = 1/t^2 := by
    rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul ht'.le]
    norm_num [one_div]
  rw [hp,hq]
  refine ⟨one_div_le_one_div_of_le (by norm_num) ?_,?_,?_⟩
  · exact le_trans (by norm_num : (2:ℝ)^40 ≤ 8^16) (pow_le_pow_left₀ (by norm_num) ht _)
  · have h := mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ t^2) (sq_nonneg t)
    linarith
  · field_simp
    linarith

theorem tune {t f : ℝ} (ht : 8 ≤ t) (hf : f ≤ t) (ha : 5*b ≤ a)
    (hP : ((2*(a+12)+4:ℕ):ℝ) ≤ P*u) :
    Tune t f b u (t^P) (1/t^a) (1/t^(a+12)) (1/t^16) (2*P+a+4) := by
  have ht' : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) ht 2
  have h₂ := pow_le_pow_right₀ ht' (by decide : 2 ≤ 12)
  have h₃ := one_le_pow₀ ht' (n := a)
  obtain ⟨hq,hl,hd⟩ := peelTune ht
  refine ⟨?_,by positivity,?_,one_div_le_one_div_of_le zero_lt_one h₃ |>.trans_eq (by norm_num),
    by positivity,?_,?_,?_,by positivity,hq,hl,hd,?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ 8^5).trans
      (pow_le_pow_left₀ (by norm_num) ht _))
  · rw [one_div,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hp.le]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast t a]
    apply Real.rpow_le_rpow_of_exponent_le ht'
    simpa using ha
  · rw [pow_add]
    field_simp
    nlinarith
  · rw [pow_add]
    field_simp
    have h₄ : 4*t^2 ≤ t^12 := by
      have := pow_le_pow_right₀ ht' (by decide : 4 ≤ 12)
      nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
    nlinarith
  · rw [pow_add]
    field_simp
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) ht 8
    linarith
  · refine (mul_le_mul_of_nonneg_left (rpowCost ht' hP) (by positivity : 0 ≤ 8*t^2)).trans ?_
    rw [pow_add,show 2*(a+12) = (a+12)*2 by omega,pow_mul]
    field_simp
    nlinarith
  · rw [neg_div]
    apply rpowCost ht'
    push_cast at hP ⊢
    linarith [Nat.cast_nonneg (α := ℝ) a]
  · rw [pow_add,pow_add,mul_comm 2 P,pow_mul]
    field_simp
    nlinarith [pow_le_pow_right₀ ht' (by decide : 2 ≤ 4)]

def Step (H : SimpleGraph V) (K T₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ x : ℝ, 0 < x → x ≤ 1/4 → ∀ T : ℕ, T₀ ≤ T →
    ∀ w : ℝ, 0 < w → ∀ (C : Fin T → Finset (Fin n)) e r, RootedComb Gᶜ Finset.univ C e r w →
    LayoutIn Gᶜ Finset.univ T (w / (T:ℝ)^K) x ∨
      RestrictionIn G Finset.univ (1/(T:ℝ)^5) (w / (T:ℝ)^K) ∨
      Longer Gᶜ T (w / (T:ℝ)^K) x

theorem oneStep [Fintype U] [Fintype V] (hleaf : AddsLeaf F H p)
    (hv : Viral F b) (htr : TraceCondition H D) :
    ∃ K T₀ : ℕ, 8 ≤ T₀ ∧ Step H K T₀ := by
  obtain ⟨m₀,hcell⟩ := lem_4_2 H D htr
  let u := 1/(8*D)
  have hu : 0 < u := by
    have h : 0 < D := by linarith [htr.1]
    unfold u
    positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (5*b)
  obtain ⟨P,hP⟩ := exists_nat_gt (((2*(a+12)+4:ℕ):ℝ)/u)
  have hp : ((2*(a+12)+4:ℕ):ℝ) < P*u := (div_lt_iff₀ hu).mp hP
  have hP' : 0 < P := by
    by_contra! h
    rw [show P = 0 by omega,Nat.cast_zero,zero_mul] at hp
    exact (Nat.cast_nonneg _).not_gt hp
  let K := 2*P+a+4
  let T₀ := 8 + m₀ + Fintype.card U
  refine ⟨K,T₀,by unfold T₀;omega,?_⟩
  intro n G hf x hx hx' T hT w hw C e r hcomb
  unfold T₀ at hT
  have ht : (8:ℝ) ≤ T := by exact_mod_cast (by omega : 8 ≤ T)
  have ht' : 0 < (T:ℝ) := by linarith
  let m := T^P
  let α := 1/(T:ℝ)^a
  let η := 1/(T:ℝ)^(a+12)
  let q := 1/(T:ℝ)^16
  have hm : m₀ ≤ m := le_trans (by omega : m₀ ≤ T) (Nat.le_self_pow (by omega : P ≠ 0) _)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (pow_pos (by omega : 0 < T) P)
  have scale : Tune T (Fintype.card U) b u m α η q K := by
    rw [show (m:ℝ) = (T:ℝ)^P by simp [m]]
    exact tune ht (Nat.cast_le.mpr (by omega)) ha.le hp.le
  obtain ⟨B,hb,hB⟩ := equalize hcomb hw
  have hW : w ≤ (⌈w⌉₊:ℝ) := Nat.le_ceil _
  let z := (⌈w⌉₊:ℝ)/(8*(m:ℝ)^2)
  have hw' : 0 < (⌈w⌉₊:ℝ) := hw.trans_le hW
  have hz : 0 < z := by unfold z;positivity
  have hα := scale.alpha
  have hbnd : w/(T:ℝ)^K ≤ α*z/8 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (⌈w⌉₊:ℝ) := hW
      _ = 64*(m:ℝ)^2*z/8 := by unfold z;field_simp;ring
      _ ≤ α*(T:ℝ)^K*z/8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right scale.cost hz.le) (by norm_num)
      _ = _ := by ring
  rcases hcell m hm n G hf T (by omega) ⌈w⌉₊ B e r hb hB with h|⟨s,A,hs,hA,hpair⟩
  · refine .inr (.inl (Draws.weaken h scale.restr (hbnd.trans ?_)))
    calc
      _ ≤ z/8 := div_le_div_of_nonneg_right (mul_le_of_le_one_left hz.le scale.small) (by norm_num)
      _ ≤ (⌈w⌉₊:ℝ)/(2*(m:ℝ)^2) := by
        rw [show (⌈w⌉₊:ℝ)/(2*(m:ℝ)^2) = 4*z by unfold z;ring]
        linarith
  have hsize (i) : z ≤ sz (A i) := by rw [sz,(hA i).2];exact hs
  have hdis := disjoint hb.1.2 (C := A) (fun i => (hA i).1)
  have hpa : Pairwise fun i j => density G (A i) (A j) ≤ η^2 ∨
      1-η^2 ≤ density G (A i) (A j) := by
    intro i j hij
    exact (hpair hij).imp (fun h => h.trans scale.sparse)
      (fun h => (sub_le_sub_left scale.sparse 1).trans h)
  rcases purify hleaf hv hf (by positivity : 0 < 1/(T:ℝ)^5) scale.gamma scale.alpha
      scale.alpha_le scale.pos scale.trim scale.pins scale.peel.le scale.dense hz hsize hdis hpa with
      h|⟨Y,hY,hL⟩
  · exact .inr (.inl (Draws.weaken h le_rfl (by linarith [mul_pos scale.alpha hz])))
  have hsub (i) : Y i ⊆ B i := (hY i).1.trans (hA i).1
  have hcomb' := subComb hb hsub (by positivity : 0 < α*z/4) (fun i => (hY i).2)
  rcases improve hcomb'.1 hcomb'.2.1 (by positivity) hx hx' scale.peel scale.peel_le
    scale.longer scale.keep hL with h|⟨j,hj,hj',A',f,r',hr⟩
  · exact .inl (layoutLower h (by linarith) le_rfl)
  · have hjp : 0 < (j:ℝ) := Nat.cast_pos.mpr (by have := pow_pos (by omega : 0 < T) 2; omega)
    refine .inr (.inr ⟨j,hj,hj',A',f,r',?_⟩)
    exact ⟨blockLower hr.1 (div_le_div_of_nonneg_right (by linarith [mul_pos scale.alpha hz])
      (by positivity)),hr.2⟩

end SixVertexEH.Clean
end
end

-- Source CombIter.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Clean
variable {U V : Type} {H : SimpleGraph V} {T k K T₀ n : ℕ} {x w : ℝ}

/-- Maintain initial width divided by t^(K+26). Squaring the length
pays for both the old length cost and the new thirteenth power. -/
theorem width (hw : 0 < w) (ht : 0 < T) (hk : T^2 ≤ k) :
    w / (k:ℝ)^(K+26) ≤ w / (T:ℝ)^(K+26) / (T:ℝ)^K / (k:ℝ)^13 := by
  have hkp : 0 < k := (pow_pos ht _).trans_le hk
  have h : (T:ℝ)^2 ≤ k := by exact_mod_cast hk
  rw [div_div w ((T:ℝ)^(K+26)),div_div]
  apply div_le_div_of_nonneg_left hw.le (by positivity)
  have h₁ := pow_le_pow_left₀ (by positivity) h (K+13)
  rw [← pow_mul] at h₁
  rw [← pow_add,show K+26+K = 2*(K+13) by omega,show K+26 = K+13+13 by omega,
    pow_add (k:ℝ) (K+13) 13]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- The length is bounded by the integer part of 1/x² throughout. -/
theorem finish {G : SimpleGraph (Fin n)} (hstep : Step H K T₀) (hT₀ : 8 ≤ T₀)
    (hf : Avoids G H) (hx : 0 < x) (hx' : x ≤ 1/4) (hw : 0 < w)
    (d : ℕ) (ht : T₀ ≤ T) (hu : (T:ℝ) ≤ 1/x^2) (hd : ⌊1/x^2⌋₊ < T+d)
    {C : Fin T → Finset (Fin n)} {e : Fin T → Fin n} {r : Fin n}
    (hc : RootedComb Gᶜ Finset.univ C e r (w/(T:ℝ)^(K+26))) :
    ∃ t : ℕ, T ≤ t ∧ (t:ℝ) ≤ 1/x^2 ∧
      (LayoutIn Gᶜ Finset.univ t (w/(t:ℝ)^(K+26+K)) x ∨
       RestrictionIn G Finset.univ (1/(t:ℝ)^5) (w/(t:ℝ)^(K+26+K))) := by
  induction d generalizing T r with
  | zero =>
    have h := Nat.le_floor hu
    omega
  | succ d ih =>
    have ht' : 0 < T := by omega
    rcases hstep n G hf x hx hx' T ht _ (by positivity) C e r hc with h|h|⟨j,hj,hj',B,g,v,hb⟩
    · exact ⟨T,le_rfl,hu,.inl (by rwa [pow_add (T:ℝ) (K+26) K,← div_div])⟩
    · exact ⟨T,le_rfl,hu,.inr (by rwa [pow_add (T:ℝ) (K+26) K,← div_div])⟩
    · have hlt : T < j := by nlinarith [show 2 ≤ T by omega]
      have hcomb : RootedComb Gᶜ Finset.univ B g v (w/(j:ℝ)^(K+26)) :=
        ⟨blockLower hb.1 (width hw ht' hj),hb.2⟩
      obtain ⟨t,h₁,h₂,h⟩ := ih (ht.trans hlt.le) hj' (by omega) hcomb
      exact ⟨t,hlt.le.trans h₁,h₂,h⟩

end Clean
variable {U V : Type}
/-- Lemma 4.4. Improve a rooted comb using the trace test alone. -/
theorem lem_4_4 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      TraceCondition H D) :
    ∃ (B : ℝ) (T₀ : ℕ), 1 ≤ B ∧ 4 ≤ T₀ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ x : ℝ, 0 < x → x ≤ 1/4 → ∀ T : ℕ, T₀ ≤ T → (T : ℝ) ≤ 1 / x ^ 2 →
    ∀ w : ℝ, 0 < w → ∀ (C : Fin T → Finset (Fin n)) e r, RootedComb Gᶜ Finset.univ C e r w →
    ∃ t : ℕ, T ≤ t ∧ (t : ℝ) ≤ 1 / x ^ 2 ∧
      (LayoutIn Gᶜ Finset.univ t (w / (t : ℝ) ^ B) x ∨
       RestrictionIn G Finset.univ (1 / (t : ℝ) ^ 5) (w / (t : ℝ) ^ B)) := by
  obtain ⟨hf,⟨u,hpu⟩,ha,ht⟩ := hyp
  have : Nontrivial U := ⟨p,u,hpu.ne⟩
  obtain ⟨b,hb⟩ := lem_3_5 F ⟨hf,Fintype.one_lt_card⟩
  obtain ⟨K,T₀,hT₀,hstep⟩ := Clean.oneStep ha hb ht
  refine ⟨((K+26+K:ℕ):ℝ),T₀,by push_cast;linarith [Nat.cast_nonneg (α := ℝ) K],by omega,?_⟩
  intro n G hg x hx hx' T hT hu w hw C e r hc
  have hle : w/(T:ℝ)^(K+26) ≤ w := by
    exact div_le_self hw.le (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T)))
  have hcomb : RootedComb Gᶜ Finset.univ C e r (w/(T:ℝ)^(K+26)) :=
    ⟨Clean.blockLower hc.1 hle,hc.2⟩
  simp only [Real.rpow_natCast]
  exact Clean.finish hstep hT₀ hg hx hx' hw (⌊1/x^2⌋₊+1) hT hu (by omega) hcomb

end SixVertexEH
end
end

-- Source Maps.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {U V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
  {k : ℕ} {x w : ℝ} {X Y Z : Finset V} {A B : Finset W}

theorem completeMap (e : J ↪g G) (h : CompleteTo J A B) :
    CompleteTo G (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
  exact e.map_adj_iff.mpr (h _ ha _ hb)

theorem crossMap (e : J ↪g G) (A B : Finset W) :
    cross G (A.map e.toEmbedding) (B.map e.toEmbedding) = cross J A B := by
  rw [Count.crossEq,Count.crossEq,Fixed.mass,Fixed.mass,Finset.sum_map]
  exact Finset.sum_congr rfl (fun i _ => Bootstrap.degreeMap e i B)

theorem densityMap (e : J ↪g G) (A B : Finset W) :
    density G (A.map e.toEmbedding) (B.map e.toEmbedding) = density J A B := by
  unfold density sz
  rw [crossMap,Finset.card_map,Finset.card_map]

theorem lift (e : J ↪g G) (h : LayoutIn J A k w x) :
    LayoutIn G (A.map e.toEmbedding) k w x := by
  obtain ⟨C,⟨hc,hd⟩,hl⟩ := h
  refine ⟨fun i => (C i).map e.toEmbedding,
    ⟨fun i => ⟨Finset.map_subset_map.mpr (hc i).1,(hc i).2.1.map,?_⟩,
      fun i j hij => Bulk.mapDisjoint _ (hd hij)⟩,?_⟩
  · rw [sz,Finset.card_map]
    exact (hc _).2.2
  · intro i j hij
    exact (hl hij).imp (completeMap e) (fun h => (densityMap e _ _).trans_le h)

theorem ambient (h : LayoutIn G X k w x) (hs : X ⊆ Y) : LayoutIn G Y k w x := by
  obtain ⟨C,⟨hc,hd⟩,hl⟩ := h
  exact ⟨C,⟨fun i => ⟨(hc i).1.trans hs,(hc i).2⟩,hd⟩,hl⟩

theorem cut {l : ℕ} (h : LayoutIn G X k w x) (hl : l ≤ k) : LayoutIn G X l w x := by
  obtain ⟨C,⟨hc,hd⟩,ha⟩ := h
  let f : Fin l ↪ Fin k := Fin.castLEEmb hl
  exact ⟨C ∘ f,⟨fun i => hc (f i),fun _ _ hij => hd (f.injective.ne hij)⟩,
    fun _ _ hij => ha (f.injective.ne hij)⟩

/-- A pair suitable for prefixing any layout selected inside the second side. -/
def Link (G : SimpleGraph V) (x : ℝ) (X Y : Finset V) : Prop :=
  CompleteTo G X Y ∨ ∀ y ∈ Y, (degIn G y X:ℝ) ≤ x * sz X

theorem linkMap (e : J ↪g G) (h : Link J x A B) :
    Link G x (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  rcases h with h|h
  · exact .inl (completeMap e h)
  right
  intro u hu
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
  change (degIn G (e a) _:ℝ) ≤ _
  rw [Bootstrap.degreeMap,sz,Finset.card_map]
  exact h a ha

theorem toRight (h : Link G x X Y) (hz : Z ⊆ Y) (hx : X.Nonempty) (hn : Z.Nonempty) :
    CompleteTo G X Z ∨ density G X Z ≤ x := by
  rcases h with h|h
  · exact .inl fun u hu v hv => h _ hu _ (hz hv)
  right
  rw [Count.densitySwap,Count.densityIff (Count.pos hn) (Count.pos hx)]
  exact (Count.upper (fun z hZ => h z (hz hZ))).trans_eq (by ring)

theorem prepend {B : Fin k → Finset V}
    (hy : Y ⊆ X) (hz : Z ⊆ X) (hd : Disjoint Y Z) (ha : Link G x Y Z)
    (hn : Y.Nonempty) (hw : w ≤ sz Y) (hB : Blocks Z B w) (hc : Layout G x B) :
    LayoutIn G X (k+1) w x := by
  let C : Fin (k+1) → Finset V := Fin.cons Y B
  have h₀ : C 0 = Y := rfl
  have h₁ (i : Fin k) : C i.succ = B i := by simp [C]
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hy,hn,hw⟩
    | succ i => rw [h₁]; exact ⟨(hB.1 i).1.trans hz,(hB.1 i).2⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact hd.mono_right (hB.1 _).1
    · exact hd.symm.mono_left (hB.1 _).1
    · exact hB.2 (fun h => hij (congrArg Fin.succ h))
  · have aux (i) := toRight ha (hB.1 i).1 hn (hB.1 i).2.1
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact aux _
    · exact (aux _).imp (fun h u hu v hv => (h v hv u hu).symm)
        (fun h => (Count.densitySwap ..).trans_le h)
    · exact hc (fun h => hij (congrArg Fin.succ h))

/-- Iterate pair selection, allowing an alternative conclusion Q at any step. -/
theorem gather [Fintype V] {Q : Prop} {d : ℝ} (hw : 0 < w) (hd₀ : 0 ≤ d)
    (h : ∀ R : Finset V, (Fintype.card V:ℝ)/2 ≤ sz R →
      Q ∨ ∃ A B : Finset V, A ⊆ R ∧ B ⊆ R ∧ Disjoint A B ∧
        w ≤ sz A ∧ sz R - d ≤ sz B ∧ Link G x A B)
    (r : ℕ) (X : Finset V) (hX : (Fintype.card V:ℝ)/2 + r*d ≤ sz X) :
    Q ∨ LayoutIn G X r w x := by
  induction r generalizing X with
  | zero =>
    refine .inr ⟨Fin.elim0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  | succ r ih =>
    push_cast at hX
    have hr : (Fintype.card V:ℝ)/2 ≤ sz X := by
      linarith [show 0 ≤ ((r:ℝ)+1)*d by positivity]
    rcases h X hr with h|⟨A,B,ha,hb,hd,h₁,h₂,hl⟩
    · exact .inl h
    rcases ih B (by linarith) with h|⟨C,hc,hc'⟩
    · exact .inl h
    · exact .inr (prepend ha hb hd hl (Count.nonempty (hw.trans_le h₁)) h₁ hc hc')

end SixVertexEH.Layouts
end
end

-- Source Screen.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U} {H : SimpleGraph V}
  {x y a b B D w : ℝ} {A k T : ℕ}

/-- The two possible outcomes of the comb improvement. -/
def Reward [Fintype V] (G : SimpleGraph V) (x y n : ℝ) (A : ℕ) : Prop :=
  RestrictionIn G Finset.univ (2*y^4) (y^A*n) ∨
    ∃ k : ℕ, (k:ℝ) ≤ 1/x^2 ∧
      ((1/y ≤ (k:ℝ) ∧ (LayoutIn Gᶜ Finset.univ k (n/(k:ℝ)^A) x ∨
       RestrictionIn G Finset.univ (1/(k:ℝ)^5) (n/(k:ℝ)^A))) ∨
       (4 ≤ (k:ℝ) ∧ 1/y ≤ (k:ℝ)^A ∧ LayoutIn Gᶜ Finset.univ k (n/(k:ℝ)^A) x))

/-- One local test in either orientation. -/
def Test (H : SimpleGraph V) (A : ℕ) (a c : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ c →
    ∀ m : ℕ, 1/y^A ≤ (m:ℝ) → ∀ G : SimpleGraph (Fin m), Avoids G H →
      ∀ S : SimpleGraph (Fin m), (S = G ∨ S = Gᶜ) → Sparse S (y^3) Finset.univ →
      Reward G x y m A ∨ ∃ X Y : Finset (Fin m), Disjoint X Y ∧
        y^A*m ≤ sz X ∧ (1-a*y)*m ≤ sz Y ∧ Link Gᶜ x X Y

theorem fromComb {m : ℕ} (hy : 0 < y) (ht : 1/y ≤ (T:ℝ)) (ht' : 1 ≤ (T:ℝ))
    (hk : T ≤ k) (ha : B+6 ≤ A) :
    (m:ℝ)/(k:ℝ)^A ≤ y^4*m/(T:ℝ)^2/(k:ℝ)^B := by
  have hk' : (T:ℝ) ≤ k := by exact_mod_cast hk
  have ht₁ := ht'.trans hk'
  have hp : 0 < (k:ℝ) := by linarith
  have ht₀ : 0 < (T:ℝ) := by linarith
  have h₁ : 1/(k:ℝ) ≤ y := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hy).mp (ht.trans hk')
  calc
    _ ≤ (m:ℝ)/(k:ℝ)^(B+6) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [← Real.rpow_natCast (k:ℝ) A];exact Real.rpow_le_rpow_of_exponent_le ht₁ ha)
    _ = (1/(k:ℝ))^4*m/(k:ℝ)^2/(k:ℝ)^B := by
      rw [Real.rpow_add hp,show (k:ℝ)^(6:ℝ) = (k:ℝ)^6 by norm_num]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h₁ 4) (Nat.cast_nonneg _)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht₀.le hk' _)))
      (by positivity)

/-- The comb branch of the local test, with a polynomial lower bound on length. -/
def CombStep (H : SimpleGraph V) (B : ℝ) (T₀ : ℕ) : Prop :=
  ∀ A : ℕ, B+6 ≤ A → ∀ m : ℕ, 0 < (m:ℝ) → ∀ G : SimpleGraph (Fin m), Avoids G H →
    ∀ x y : ℝ, 0 < x → x ≤ 1/4 → 0 < y →
    ∀ T : ℕ, T₀ ≤ T → 1/y ≤ (T:ℝ) → (T:ℝ) ≤ 1/x^2 →
    ∀ (C : Fin T → Finset (Fin m)) e r,
    RootedComb Gᶜ Finset.univ C e r (y^4*m/(T:ℝ)^2) → Reward G x y m A

theorem testOfComb {T₀ : ℕ} [Fintype U] [Fintype V] {p : U} (hF : EH F) (h₁ : ∃ q, F.Adj p q)
    (h₂ : AddsLeaf F H p) (hB : 1 ≤ B) (hT₀ : 4 ≤ T₀) (hclean : CombStep H B T₀) :
    ∃ (A : ℕ) (a c : ℝ), 4 ≤ A ∧ 4 ≤ a ∧ 0 < c ∧ Test H A a c := by
  have hcard : 2 ≤ Fintype.card U := by
    obtain ⟨q,hq⟩ := h₁
    have : Nontrivial U := ⟨p,q,hq.ne⟩
    exact Fintype.one_lt_card
  have hfp : 0 < (Fintype.card U:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card U)
  obtain ⟨b,hv⟩ := lem_3_5 F ⟨hF,hcard⟩
  obtain ⟨A,hA⟩ := exists_nat_gt (max (4*b) (B+6))
  obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp hA
  have hA' : 4 ≤ A := by exact_mod_cast (by linarith : (4:ℝ) ≤ A)
  have hp : 0 < (T₀:ℝ) := by exact_mod_cast (by omega : 0 < T₀)
  let c := min (1/(2^10)) (min (1/(4*(Fintype.card U:ℝ))) (1/T₀))
  let a := 4+2*(Fintype.card U:ℝ)
  refine ⟨A,a,c,hA',by unfold a;linarith,by unfold c;positivity,?_⟩
  intro x y hx hxy hyc m hm G hg S hS hs
  have hy := hx.trans_le hxy
  obtain ⟨hy',hyf⟩ := le_min_iff.mp hyc
  obtain ⟨hyf,hyT⟩ := le_min_iff.mp hyf
  have hy₁ : y ≤ 1 := by linarith
  have hA₄ : y^A ≤ y^4 := pow_le_pow_of_le_one hy.le hy₁ hA'
  have hm' : 1/y^4 ≤ (m:ℝ) :=
    (one_div_le_one_div_of_le (by positivity) hA₄).trans hm
  have hmp : 0 < (m:ℝ) := (by positivity : 0 < 1/y^4).trans_le hm'
  have ha : y^A*m ≤ y^4*m := mul_le_mul_of_nonneg_right hA₄ hmp.le
  rcases hS with hS|hS <;> subst S
  · have hny : 1/y ≤ (m:ℝ) :=
      (one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one hy.le hy₁ (by decide : (4:ℕ) ≠ 0))).trans hm'
    have hsp : Sparse G y Finset.univ := fun v h => (hs _ h).trans
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one hy.le hy₁ (by decide)) (Count.nn _))
    have hc : y^A*m ≤ y^(4*b)*m := by
      rw [← Real.rpow_natCast y A]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hy hy₁ ha₁.le) hmp.le
    rcases lem_3_6 F H p b y m G ⟨hF,h₁,h₂,hv,hy,hyf,hny,hg,hsp⟩ with h|⟨X,Y,_,_,hd,hx,hy',h⟩
    · exact .inl (.inl (Draws.weaken h (by linarith [show 0 ≤ y^4 by positivity]) hc))
    · refine .inr ⟨X,Y,hd,hc.trans hx,?_,.inl ?_⟩
      · unfold a
        linarith [mul_pos hy hmp]
      · exact fun u hu v hv => (G.compl_adj ..).mpr
          ⟨fun e => Finset.disjoint_left.mp hd hu (e.symm ▸ hv),h u hu v hv⟩
  · rcases lem_4_5 x y m Gᶜ ⟨hx,hxy,hy',hm',hs⟩ with h|⟨X,Y,hd,hx,hy',h⟩|⟨T,hT,hT',C,e,r,hc⟩
    · refine .inl (.inl ⟨Finset.univ,Finset.Subset.refl _,?_,.inr h⟩)
      rw [Count.univ,Fintype.card_fin]
      exact mul_le_of_le_one_left hmp.le (pow_le_one₀ hy.le hy₁)
    · refine .inr ⟨X,Y,hd,ha.trans hx,?_,.inr h⟩
      unfold a
      linarith [mul_nonneg (mul_nonneg hfp.le hy.le) hmp.le]
    · have hT₀' : T₀ ≤ T := by
        have h : (T₀:ℝ) ≤ T := by
          rw [le_div_iff₀ hp] at hyT
          rw [div_le_iff₀ hy] at hT
          exact le_of_mul_le_mul_right (by linarith) hy
        exact_mod_cast h
      exact .inl (hclean A ha₂.le m hmp G hg x y hx (by linarith) hy T hT₀' hT hT' C e r hc)

theorem test [Fintype U] [Fintype V] {p : U} (hF : EH F) (h₁ : ∃ q, F.Adj p q)
    (h₂ : AddsLeaf F H p) (ht : TraceCondition H D) :
    ∃ (A : ℕ) (a c : ℝ), 4 ≤ A ∧ 4 ≤ a ∧ 0 < c ∧ Test H A a c := by
  obtain ⟨B,T₀,hB,hT₀,hclean⟩ := lem_4_4 F H p D ⟨hF,h₁,h₂,ht⟩
  apply testOfComb hF h₁ h₂ hB hT₀
  intro A ha m hmp G hg x y hx hx' hy T hT₀' hT hT' C e r hc
  have hT₁ : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hTp : 0 < (T:ℝ) := by linarith
  obtain ⟨k,hk,hk',h⟩ := hclean m G hg x hx hx' T hT₀' hT' _ (by positivity) C e r hc
  have hw := fromComb (m := m) hy hT hT₁ hk ha
  exact .inr ⟨k,hk',.inl ⟨hT.trans (Nat.cast_le.mpr hk),
    h.imp (fun h => Clean.layoutLower h hw le_rfl) (fun h => Draws.weaken h le_rfl hw)⟩⟩

end SixVertexEH.Layouts
end
end

-- Source Recall.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph U} {K : SimpleGraph W}
  {x y a c z N M l : ℝ} {A C n : ℕ}

/-- Return to the original graph, paying for the change of base order in
the powers of y and k. -/
theorem rewardMap [Fintype V] [Fintype W] (e : K ↪g G)
    (h : Reward K x z M A) (hz : 0 < z) (hzy : z ≤ y) (hxy : y ≤ 1/2)
    (hsize : y^C*N ≤ z^A*M)
    (hhalf : N ≤ 2*M) (hm : 0 ≤ M) (hA : A < C) : Reward G x y N C := by
  rcases h with h|⟨k,hu,h⟩
  · exact .inl (Bulk.restrMap e h (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz.le hzy 4) (by norm_num)) hsize)
  have hlo := one_div_le_one_div_of_le hz hzy
  have ht : (2:ℝ) ≤ k := by
    rcases h with ⟨hk,_⟩|⟨hk,_⟩
    · exact le_trans (by rw [le_div_iff₀ hz];linarith) hk
    linarith
  have ht' : 0 < (k:ℝ) := by linarith
  have hwidth : N/(k:ℝ)^C ≤ M/(k:ℝ)^A := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc := pow_le_pow_right₀ (by linarith : 1 ≤ (k:ℝ)) (show A+1 ≤ C by omega)
    rw [pow_succ] at hc
    calc
      _ ≤ (2*M)*(k:ℝ)^A := mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = M*((k:ℝ)^A*2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hc) hm
  have hl (h : LayoutIn Kᶜ Finset.univ k (M/(k:ℝ)^A) x) :=
    ambient (lift (Embedding.complEquiv e) (Clean.layoutLower h hwidth le_rfl))
      (Finset.subset_univ _)
  refine .inr ⟨k,hu,?_⟩
  rcases h with ⟨hk,h⟩|⟨hk,hk',h⟩
  · exact .inl ⟨hlo.trans hk,h.imp hl (fun h => Bulk.restrMap e h le_rfl hwidth)⟩
  exact .inr ⟨hk,(hlo.trans hk').trans (pow_le_pow_right₀ (by linarith) hA.le),hl h⟩

def Phase (H : SimpleGraph U) (C : ℕ) (c : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y^2 → 0 < y → y ≤ c → ∀ n : ℕ, 1/x^C ≤ (n:ℝ) →
    ∀ G : SimpleGraph (Fin n), Avoids G H → Restricted G (c*y^3) Finset.univ →
    Reward G x y n C

theorem massRoom (hx : 0 < x) (hx' : x ≤ 1/2) (hxz : x ≤ z)
    (hC : A < C) (hn : 1/x^C ≤ N) (hm : N ≤ 2*M) : 1/z^A ≤ M := by
  have hz := hx.trans_le hxz
  have h₁ : x^C ≤ z^A/2 := by
    calc
      _ ≤ x^(A+1) := pow_le_pow_of_le_one hx.le (by linarith) hC
      _ ≤ z^A*(1/2) := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ hx.le hxz _) hx' hx.le (by positivity)
      _ = _ := by ring
  have h₂ := (one_div_le_one_div_of_le (by positivity) h₁).trans (hn.trans hm)
  rw [div_div_eq_mul_div] at h₂
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h₂
  linarith

theorem localTest {G S : SimpleGraph (Fin n)}
    (h : Test H A a c) (ha : 0 < a) (hx : 0 < x) (hxz : x ≤ z) (hzc : z ≤ c)
    (hzy : z ≤ y) (hy : y ≤ 1/2) (hC : A < C) (hδ : 2*l ≤ z^3)
    (hsize : 2*y^C ≤ z^A) (hn : 1/x^C ≤ (n:ℝ)) (hf : Avoids G H)
    (he : S = G ∨ S = Gᶜ) (hs : Sparse S l Finset.univ)
    (X : Finset (Fin n)) (hm : (n:ℝ)/2 ≤ sz X) :
    Reward G x y n C ∨
      ∃ Y Z : Finset (Fin n), Y ⊆ X ∧ Z ⊆ X ∧ Disjoint Y Z ∧
        y^C*n ≤ sz Y ∧ sz X - a*z*n ≤ sz Z ∧ Link Gᶜ x Y Z := by
  obtain ⟨K,i,hi⟩ := Bootstrap.realise G X
  have hk : Avoids K H := fun ⟨e⟩ => hf ⟨i.comp e⟩
  have hor : ∃ R : SimpleGraph (Fin X.card), (R = K ∨ R = Kᶜ) ∧
      ∃ e : R ↪g S, Finset.univ.map e.toEmbedding = X := by
    rcases he with he|he <;> subst S
    · exact ⟨K,.inl rfl,i,hi⟩
    · exact ⟨Kᶜ,.inr rfl,Embedding.complEquiv i,hi⟩
  obtain ⟨R,hR,e,he⟩ := hor
  have hz := hx.trans_le hxz
  have hsp : Sparse R (z^3) Finset.univ := by
    apply Bootstrap.pullSparse e
    rw [he]
    intro v _
    refine (Count.degMono S v (Finset.subset_univ X)).trans ((hs v (Finset.mem_univ _)).trans ?_)
    rw [Count.univ,Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ z^3 by positivity)]
  have hy₀ := hz.trans_le hzy
  have hlo : y^C*n ≤ z^A*sz X := by
    linarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ z^A by positivity)]
  have hhalf : (n:ℝ) ≤ 2 * X.card := by unfold sz at hm;linarith
  have hm' := massRoom hx (hxz.trans (hzy.trans hy)) hxz hC hn hhalf
  rcases h x z hx hxz hzc _ hm' K hk R hR hsp with hh|⟨Y,Z,hd,h₁,h₂,hlink⟩
  · exact .inl (rewardMap i hh hz hzy hy hlo hhalf (Nat.cast_nonneg _) hC)
  have hmono (A : Finset (Fin X.card)) : A.map i.toEmbedding ⊆ X :=
    (Finset.map_subset_map.mpr (Finset.subset_univ A)).trans hi.le
  refine .inr ⟨Y.map i.toEmbedding,Z.map i.toEmbedding,hmono _,hmono _,
    Bulk.mapDisjoint _ hd,?_,?_,linkMap (Embedding.complEquiv i) hlink⟩
  · rw [sz,Finset.card_map];exact hlo.trans h₁
  · rw [sz,sz,Finset.card_map]
    have hh : (X.card:ℝ) ≤ n := by exact_mod_cast (show X.card ≤ n by simpa using Finset.card_le_univ X)
    unfold sz at h₂
    linarith [mul_le_mul_of_nonneg_left hh (mul_pos ha hz).le]

theorem phase {A : ℕ} (hA : 4 ≤ A) (ha : 4 ≤ a) (hc : 0 < c) (h : Test H A a c) :
    ∃ C : ℕ, ∃ d : ℝ, 4 ≤ C ∧ 0 < d ∧ d ≤ 1/2 ∧ Phase H C d := by
  have ha₀ : 0 < a := by linarith
  let d := min (min c (1/2)) (min (1/(4*a)) (1/(2*(4*a)^3)))
  let C := 2*A+1
  refine ⟨C,d,by unfold C;omega,by unfold d;positivity,
    (min_le_left ..).trans (min_le_right ..),?_⟩
  intro x y hx hxy hy hyd n hn G hf hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hyd
  obtain ⟨hyc,hy'⟩ := le_min_iff.mp h₁
  obtain ⟨hya,h₄⟩ := le_min_iff.mp h₂
  let z := y/(4*a)
  have hz : 0 < z := by unfold z;positivity
  have hzy : z ≤ y := div_le_self hy.le (by linarith)
  have hyz : y^2 ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)] at hya ⊢
    nlinarith [mul_le_mul_of_nonneg_left hya hy.le]
  have hC : A < C := by unfold C;omega
  have hδ : 2*(d*y^3) ≤ z^3 := by
    have hl : d ≤ 1/(2*(4*a)^3) := (min_le_right ..).trans (min_le_right ..)
    unfold z
    rw [div_pow,le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hl
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ y^3 by positivity)]
  have hsize : 2*y^C ≤ z^A := by
    unfold C
    rw [pow_succ,pow_mul]
    have hh := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (y^2)^A by positivity)
    linarith [pow_le_pow_left₀ (sq_nonneg y) hyz A]
  have hor : ∃ S, (S = G ∨ S = Gᶜ) ∧ Sparse S (d*y^3) Finset.univ := by
    rcases hs with hs|hs
    · exact ⟨_,.inl rfl,hs⟩
    · exact ⟨_,.inr rfl,hs⟩
  obtain ⟨S,hS,hs⟩ := hor
  let k := ⌈1/y⌉₊
  have hk : 1/y ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 2/y := by
    have h₁ : 1 ≤ 1/y := by rw [le_div_iff₀ hy];linarith
    rw [show 2/y=2*(1/y) by ring]
    linarith [show (k:ℝ) < 1/y+1 from Nat.ceil_lt_add_one (by positivity)]
  have hkp : 0 < (k:ℝ) := (by positivity : 0 < 1/y).trans_le hk
  have hxn : x ≤ 1/2 := hxy.trans (hyz.trans (hzy.trans hy'))
  have hnp := (by positivity : 0 < 1/x^C).trans_le hn
  have hinit : (Fintype.card (Fin n):ℝ)/2 + k*(a*z*n) ≤ sz (Finset.univ : Finset (Fin n)) := by
    rw [Count.univ,Fintype.card_fin]
    have h : (k:ℝ)*(a*z) ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_right hk' (mul_pos ha₀ hz).le).trans ?_
      unfold z
      exact le_of_eq (by field_simp;ring)
    linarith [mul_le_mul_of_nonneg_right h hnp.le]
  have step := localTest h ha₀ hx (hxy.trans hyz) (hzy.trans hyc) hzy hy' hC hδ hsize hn hf hS hs
  rcases gather (G := Gᶜ) (Q := Reward G x y n C) (x := x) (w := y^C*n) (d := a*z*n)
    (by positivity) (by positivity) (fun R hr => step R (by simpa using hr)) k Finset.univ hinit with h|h
  · exact h
  have hku : (k:ℝ) ≤ 1/x^2 := by
    refine hk'.trans ?_
    rw [div_le_div_iff₀ hy (by positivity)]
    nlinarith [hxy.trans (hyz.trans hzy)]
  refine .inr ⟨k,hku,.inl ⟨hk,.inl (Clean.layoutLower h ?_ le_rfl)⟩⟩
  have hyk : 1/(k:ℝ) ≤ y := by rw [div_le_iff₀ hkp,mul_comm];exact (div_le_iff₀ hy).mp hk
  rw [div_eq_inv_mul,← inv_pow,← one_div (k:ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyk C) hnp.le

end SixVertexEH.Layouts
end
end

-- Source Shrink.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {U V : Type} {H : SimpleGraph U} {x z d M N t l : ℝ} {C S n : ℕ}

theorem overPow (a b : ℝ) (n : ℕ) : a/b^n = (1/b)^n*a := by
  rw [one_div,inv_pow,div_eq_inv_mul]

theorem lengthEst (hx : 0 < x) (hz : 0 < z) (hz' : z ≤ 1/2)
    (h₁ : 1/z^3 ≤ t) (h₂ : t ≤ 1/x^2) (hN : 0 ≤ N) (hM : (z^10)^S*N ≤ M)
    (hC : C ≤ S) :
    4 ≤ t ∧ x^10 ≤ 1/t^5 ∧ 1/t^5 ≤ z^10*(1/2) ∧
    N/t^(4*S+C) ≤ M/t^C ∧ (1/t^5)^S*N ≤ M/t^C := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h₁
  have ht' : 4 ≤ t := by
    refine le_trans ?_ h₁
    rw [le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ hz.le hz' 3]
  have hz₁ : z ≤ 1 := by linarith
  have hi : 1/t ≤ z^3 := by rw [div_le_iff₀ ht,mul_comm];exact (div_le_iff₀ (by positivity)).mp h₁
  have hj : x^2 ≤ 1/t := by rw [le_div_iff₀ ht,mul_comm];exact (le_div_iff₀ (by positivity)).mp h₂
  have h₃ : (1/t)^4 ≤ z^10 := by
    refine (pow_le_pow_left₀ (by positivity) hi 4).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hz.le hz₁ (by decide)
  have h₄ : (1/t)^5 ≤ z^10*(1/2) := by
    rw [pow_succ]
    exact mul_le_mul h₃ (hi.trans ((pow_le_of_le_one hz.le hz₁ (by decide : 3 ≠ 0)).trans hz'))
      (by positivity) (by positivity)
  have h₅ : N/t^(4*S+C) ≤ M/t^C := by
    rw [overPow,overPow M,pow_add,pow_mul,mul_comm (((1/t)^4)^S),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₃ _) hN).trans hM) (by positivity)
  refine ⟨ht',?_,by rw [← one_div_pow]; exact h₄,h₅,?_⟩
  · rw [← one_div_pow,show 10 = 2*5 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj 5
  · refine le_trans ?_ h₅
    rw [← one_div_pow,← pow_mul,overPow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
      (by rw [div_le_iff₀ ht];linarith) (by omega)) hN

theorem polyWidth (hz : 0 < z) (hz' : z ≤ 1/2)
    (ht : 4 ≤ t) (h₁ : 1/z^3 ≤ t ∨ 1/z^3 ≤ t^C)
    (hN : 0 ≤ N) (hM : (z^10)^S*N ≤ M) :
    N/t^(4*(C+1)*S+C) ≤ M/t^C := by
  have hp : 0 < t := by linarith
  have hi : 1/t^(C+1) ≤ z^3 := by
    rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ (by positivity)]
    rcases h₁ with h|h
    · exact h.trans (le_self_pow₀ (by linarith) (by omega))
    exact h.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h₃ : (1/t)^(4*(C+1)) ≤ z^10 := by
    rw [mul_comm 4,pow_mul,one_div_pow]
    refine (pow_le_pow_left₀ (by positivity) hi 4).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hz.le (by linarith) (by decide)
  rw [overPow,overPow M,pow_add,pow_mul,mul_comm (((1/t)^(4*(C+1)))^S),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h₃ _) hN).trans hM) (by positivity)

theorem scaleEst (hx : 0 < x) (hl : x < l) (hd : d ≤ 1/2) (hdl : l ≤ d^10) (hd₀ : 0 < d) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧ z^10 = l ∧ x ≤ (z^3)^2 ∧ z^3 ≤ d ∧
      l ≤ d*(z^3)^3 ∧ 2*(z^3)^4 ≤ z^11 ∧ x^10 ≤ z^11 ∧ z^11 ≤ l*(1/2) := by
  have hl₀ := hx.trans hl
  let z := l ^ ((↑(10:ℕ):ℝ)⁻¹)
  have hz : 0 < z := Real.rpow_pos_of_pos hl₀ _
  have hz₁₀ : z^10 = l := Real.rpow_inv_natCast_pow hl₀.le (by decide)
  have hz' : z ≤ d := (pow_le_pow_iff_left₀ hz.le hd₀.le (by decide : 10 ≠ 0)).mp
    (hz₁₀.le.trans hdl)
  have hz₂ := hz'.trans hd
  have hz₁ : z ≤ 1 := by linarith
  refine ⟨z,hz,hz₂,hz₁₀,?_,?_,?_,?_,?_,?_⟩
  · rw [← pow_mul]
    exact hl.le.trans (hz₁₀.ge.trans (pow_le_pow_of_le_one hz.le hz₁ (by decide)))
  · exact (pow_le_of_le_one hz.le hz₁ (by decide : 3 ≠ 0)).trans hz'
  · rw [← hz₁₀,← pow_mul,show 10 = 3*3+1 by decide,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right hz' (by positivity)
  · rw [← pow_mul,show 3*4 = 11+1 by decide,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hz₂ (show 0 ≤ z^11 by positivity)]
  · refine (pow_le_pow_left₀ hx.le hl.le 10).trans ?_
    rw [← hz₁₀,← pow_mul]
    exact pow_le_pow_of_le_one hz.le hz₁ (by decide)
  · rw [pow_succ,hz₁₀]
    exact mul_le_mul_of_nonneg_left hz₂ hl₀.le

end SixVertexEH.Layouts
end
end

-- Source Chain.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {U V : Type} {H : SimpleGraph U} {x z d M N t l : ℝ} {C S n : ℕ}
  {G : SimpleGraph (Fin n)}

def Long (G : SimpleGraph V) [Fintype V] (x N : ℝ) (L : ℕ) : Prop :=
  ∃ k : ℕ, 4 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 1/x^2 ∧ LayoutIn Gᶜ Finset.univ k (N/(k:ℝ)^L) x

theorem insidePhase (h : Phase H C d) (hf : Avoids G H)
    (hx : 0 < x) (hd : d ≤ 1/2) (hd₀ : 0 < d) (hN : 0 ≤ N) (hn : 1/x^(C+S) ≤ N)
    (hS : S = 3*C) (hl : x < l) (hdl : l ≤ d^10)
    (hr : RestrictionIn G Finset.univ l (l^S*N)) :
    Long G x N (4*(C+1)*S+C) ∨
      ∃ t : ℝ, x^10 ≤ t ∧ t ≤ l*(1/2) ∧ RestrictionIn G Finset.univ t (t^S*N) := by
  obtain ⟨z,hz,hz',hez,hxy,hyd,h₁,h₂,h₃,h₄⟩ := scaleEst hx hl hd hdl hd₀
  obtain ⟨X,_,hX,hs⟩ := Draws.weaken hr h₁ le_rfl
  obtain ⟨K,i,hi⟩ := Bootstrap.realise G X
  have hk : Avoids K H := fun ⟨e⟩ => hf ⟨i.comp e⟩
  have hsp := Bootstrap.pullRestricted i Finset.univ (by rw [hi];exact hs :
    Restricted G (d*(z^3)^3) (Finset.univ.map i.toEmbedding))
  have hm : 1/x^C ≤ (X.card:ℝ) := by
    refine le_trans ?_ hX
    calc
      _ = x^S*(1/x^(C+S)) := by rw [pow_add];field_simp
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hx.le hl.le S) hn (by positivity)
        (pow_nonneg (hx.trans hl).le _)
  rcases h x (z^3) hx hxy (by positivity) hyd _ hm K hk hsp with u|⟨k,hu,u⟩
  · refine .inr ⟨z^11,h₃,h₄,Bulk.restrMap i u h₂ ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (show 0 ≤ (z^3)^C by positivity))
    rw [← mul_assoc,← hez,← pow_mul,← pow_mul,← pow_mul,← pow_add,show 11*S = 3*C+10*S by omega]
  have hX' : (z^10)^S*N ≤ (X.card:ℝ) := by rw [hez];exact hX
  have gain (ht : 4 ≤ (k:ℝ)) (hl : 1/z^3 ≤ (k:ℝ) ∨ 1/z^3 ≤ (k:ℝ)^C)
      (u : LayoutIn Kᶜ Finset.univ k (X.card/(k:ℝ)^C) x) :
      Long G x N (4*(C+1)*S+C) :=
    ⟨k,ht,hu,ambient (lift (Embedding.complEquiv i)
      (Clean.layoutLower u (polyWidth hz hz' ht hl hN hX') le_rfl)) (Finset.subset_univ _)⟩
  rcases u with ⟨hk,u⟩|⟨ht,hk,u⟩
  swap
  · exact .inl (gain ht (.inr hk) u)
  obtain ⟨ht,ha,hb,_,hw'⟩ := lengthEst hx hz hz' hk hu hN hX' (show C ≤ S by omega)
  rw [hez] at hb
  exact u.imp (gain ht (.inl hk)) (fun u => ⟨_,ha,hb,Bulk.restrMap i u le_rfl hw'⟩)

theorem iteratePhase (h : Phase H C d) (hf : Avoids G H)
    (hx : 0 < x) (hd : d ≤ 1/2) (hd₀ : 0 < d) (hN : 0 ≤ N) (hn : 1/x^(C+S) ≤ N)
    (hS : S = 3*C) (hxd : x ≤ d^10)
    (hr : RestrictionIn G Finset.univ (d^10) N) :
    RestrictionIn G Finset.univ x (x^(10*S)*N) ∨ Long G x N (4*(C+1)*S+C) := by
  have hd₁ := pow_le_one₀ hd₀.le (by linarith : d ≤ 1) (n:=10)
  have init := Draws.weaken hr le_rfl (mul_le_of_le_one_left hN (pow_le_one₀ (by positivity)
      hd₁ (n:=S)))
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1:ℝ)/2 < 1)
  have hstep : ∀ (j : ℕ) (l : ℝ), l*(1/2)^j ≤ x → x^10 ≤ l → l ≤ d^10 →
      RestrictionIn G Finset.univ l (l^S*N) →
      RestrictionIn G Finset.univ x (x^(10*S)*N) ∨ Long G x N (4*(C+1)*S+C) := by
    intro j
    induction j with
    | zero =>
      intro l hj hl _ u
      simp only [pow_zero,mul_one] at hj
      exact .inl (Draws.weaken u hj (by rw [pow_mul];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl S) hN))
    | succ j ih =>
      intro l hj hl hdl u
      rcases le_or_gt l x with hs|hs
      · exact .inl (Draws.weaken u hs (by rw [pow_mul];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl S) hN))
      rcases insidePhase h hf hx hd hd₀ hN hn hS hs hdl u with b|⟨t,ht,hu,u⟩
      · exact .inr b
      rw [pow_succ',← mul_assoc] at hj
      exact ih t ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hj) ht
        (by linarith [hx.trans hs]) u
  exact hstep j _ ((mul_le_of_le_one_left (by positivity) hd₁).trans hj.le)
    ((pow_le_of_le_one hx.le (hxd.trans hd₁) (by decide : 10 ≠ 0)).trans hxd) le_rfl init

end SixVertexEH.Layouts
end
end
