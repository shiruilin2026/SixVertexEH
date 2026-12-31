import Proof17

-- Source JEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Dom
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V}
  {t s r k n : ℕ} {A B : Fin t → Finset V} {x p q z ε w l : ℝ}
  {i j : Fin t} {a b : V}

theorem pairedPowers {a b : ℝ} (ht : 2 ≤ a) (hs : 0 < b) (hu : b ≤ a)
    (hx : x ≤ 1/a^2000) :
    1/a^500 ≤ 1/a^16 ∧ 1/a^16 ≤ 1/b^16 ∧ 1/a^500 ≤ 1/2 ∧
    x ≤ (1/a^500)^4 ∧ x ≤ 1/b^4 * (1/2) := by
  have h₁ : 1 ≤ a := by linarith
  have h₀ : 0 < a := by linarith
  refine ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide)),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs.le hu _),
    one_div_le_one_div_of_le (by norm_num) (ht.trans (le_self_pow₀ h₁ (by decide))),
    hx.trans_eq ?_,hx.trans ?_⟩
  · rw [div_pow,one_pow,← pow_mul]
  · rw [div_mul_div_comm,one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ a^4*a := by gcongr
      _ = a^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

end SixVertexEH.Dom
namespace SixVertexEH

set_option maxHeartbeats 700000 in
/-- Theorem 12.9. The requested precision z may be arbitrarily small. -/
theorem thm_12_9 :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino →
    ∀ (A B : Fin t → Finset (Fin n)) (x : ℝ), Paired G A B x → OffDiagonal G A B →
    OneUniform G A B → x ≤ 1 / (t : ℝ) ^ 2000 → ∀ z : ℝ, 0 < z → z ≤ 1 / (t : ℝ) ^ 500 →
    (∃ C, (C = A ∨ C = B) ∧ ErrorSub G C ((t : ℝ) ^ ((1 : ℝ) / 10 ^ 7)) (z ^ 310) z) ∨
    ∃ i, SparsePart Gᶜ (A i) (z ^ 310) z ∨ SparsePart Gᶜ (B i) (z ^ 310) z := by
  obtain ⟨d,hd⟩ := thm_12_6
  obtain ⟨m,hm⟩ := Dom.middle
  refine ⟨max 2 (max d (m^10)),?_⟩
  intro t ht n G hg A B x h ho hu hx z hz hz'
  obtain ⟨ht₁,ht'⟩ := max_le_iff.mp ht
  obtain ⟨htd,htm⟩ := max_le_iff.mp ht'
  have h₂ : 2 ≤ (t:ℝ) := by exact_mod_cast ht₁
  have h₁ : 1 ≤ (t:ℝ) := by linarith
  have h₀ : 0 < (t:ℝ) := by linarith
  let s := ⌈(t:ℝ)^(1/10:ℝ)⌉₊
  have hs : (t:ℝ)^(1/10:ℝ) ≤ s := Nat.le_ceil _
  have hs₀ : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hs' : (s:ℝ) ≤ t := by
    have : s ≤ t := Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le h₁ (by norm_num))
    exact_mod_cast this
  have hsm : m ≤ s := by
    have ht' : (m:ℝ)^10 ≤ t := by exact_mod_cast htm
    have : (m:ℝ) ≤ s := (Dom.bigRoot (Nat.cast_nonneg m) ht').trans hs
    exact_mod_cast this
  obtain ⟨he,he',he₁,hx₁,hx₂⟩ := Dom.pairedPowers h₂ hs₀ hs' hx
  obtain ⟨_,_,hw,hw',_,_⟩ := Dom.narrowed hz (hz'.trans he₁)
  rcases hd _ htd _ (by positivity) he _ G hg A B x h ho hx₁ z hz hz' with
    ⟨C,hC,hc⟩|⟨ι,X,Y,hX,hY,hp⟩
  · exact Or.inl ⟨C,hC,Dom.weakenError hc (Real.rpow_le_rpow_of_exponent_le h₁
      (by norm_num)) hw' le_rfl⟩
  have hsub := Dom.keepPair h hx₂ (by positivity) hX hY
  have hres := hm s hsm z hz ((hz'.trans he).trans he') n G hg X Y _ _
    hsub (Dom.uniformKeep hu hX hY) le_rfl (by linarith) hp
  have hl := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/1000000)
  rw [← Real.rpow_mul h₀.le,show (1/10:ℝ)*(1/1000000) = 1/10^7 by norm_num] at hl
  exact Dom.liftOutcome hX hY (by positivity) hl hw hres

end SixVertexEH
end
end

-- Source CParts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}

/-- A pair outside the two sets distinguishes them in the indicated orientation. -/
def Distinguishes (G : SimpleGraph V) (A B : Finset V) (u v : V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ u ≠ v ∧ u ∉ A ∧ u ∉ B ∧ v ∉ A ∧ v ∉ B ∧
    Full G u A ∧ EmptyTo G u B ∧ Full G v B ∧ EmptyTo G v A

/-- A component of the complement induced by X. -/
def CoPart (G : SimpleGraph V) (X C : Finset V) : Prop :=
  C ⊆ X ∧ (subgraphOn Gᶜ C).Connected ∧ CompleteTo G C (X \ C)

namespace Cut
variable {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d : V}

theorem part (G : SimpleGraph V) (ha : a ∈ X) : ∃ C, CoPart G X C ∧ a ∈ C := by
  let T := X.powerset.filter (fun C => a ∈ C ∧ (subgraphOn Gᶜ C).Connected)
  have ht : {a} ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha),
      Finset.mem_singleton_self _,?_⟩
    exact (congrArg (fun S : Set V => (Gᶜ.induce S).Connected) (Finset.coe_singleton a)).mpr
      (Transfer.singletonConnected Gᶜ a)
  obtain ⟨C,hC,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,ht⟩
  obtain ⟨hs,hac,hc⟩ := Finset.mem_filter.mp hC
  have hs' := Finset.mem_powerset.mp hs
  refine ⟨C,⟨hs',hc,?_⟩,hac⟩
  intro b hb d hd
  obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hd
  by_contra h
  have he : Gᶜ.Adj b d := by
    rw [compl_adj]
    exact ⟨fun he => hn (he ▸ hb),h⟩
  have ht' : insert d C ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hd hs'),Finset.mem_insert_of_mem hac,
      Transfer.addVertex hc hb he⟩
  have := hm _ ht'
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem absorb (hc : CoPart G X C) (hd : (subgraphOn Gᶜ D).Connected)
    (hs : D ⊆ X) (ha : a ∈ C) (ha' : a ∈ D) : D ⊆ C := by
  have step (b) (hb : b ∈ D) (d) (hd : d ∈ D) (he : Gᶜ.Adj b d) : (b ∈ C) = (d ∈ C) := by
    rw [compl_adj] at he
    apply propext
    exact ⟨fun h => Classical.byContradiction fun hn =>
      he.2 (hc.2.2 b h d (Finset.mem_sdiff.mpr ⟨hs hd,hn⟩)),
      fun h => Classical.byContradiction fun hn =>
      he.2 (hc.2.2 d h b (Finset.mem_sdiff.mpr ⟨hs hb,hn⟩)).symm⟩
  intro b hb
  exact (FHouse.across (fun b => b ∈ C) hd step ha' hb).mp ha

theorem same (hc : CoPart G X C) (hd : CoPart G X D) (ha : a ∈ C) (ha' : a ∈ D) : C = D :=
  Finset.Subset.antisymm (absorb hd hc.2.1 hc.1 ha' ha) (absorb hc hd.2.1 hd.1 ha ha')

theorem flipDist (h : Distinguishes G A B u v) : Distinguishes G B A v u := by
  obtain ⟨ha,hb,hs,hn,ha₁,hb₁,ha₂,hb₂,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hb,ha,hs.symm,hn.symm,hb₂,ha₂,hb₁,ha₁,h₃,h₄,h₁,h₂⟩

def Three (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B, ¬G.Adj a c → ¬G.Adj b d →
    G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d

theorem three (hg : Avoids G domino) (h : Distinguishes G A B u v) (hu : ¬G.Adj u v) :
    Three G A B := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  intro a ha c hc b hb d hd hac hbd hab hcb had
  by_contra hcd
  exact Dom.forbidden hg (h₁ _ ha).symm hac hab (fun e => h₄ _ ha e.symm) had
    (h₁ _ hc) (h₂ _ hb) hu (h₂ _ hd) hcb (fun e => h₄ _ hc e.symm) hcd
    (h₃ _ hb).symm hbd (h₃ _ hd)

end Cut
end SixVertexEH
end
end

-- Source CRect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


theorem rev (h : Three G A B) : Three G B A := by
  intro b hb d hd a ha c hc hbd hac hab had hcb
  exact (h a ha c hc b hb d hd hac hbd hab.symm hcb.symm had.symm).symm

/-- Constancy of a co-component under one step in the complement. -/
theorem move (h : Three G A B) (ha : a ∈ A) (hc : c ∈ A)
    (hn : ¬G.Adj a c) (hd : CoPart G (trace G a B) D)
    (hb : b ∈ D) (he : G.Adj c b) : CoPart G (trace G c B) D := by
  have hs : D ⊆ trace G c B := by
    intro d hd'
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hd.1 hd')).1,?_⟩
    by_contra hcd
    obtain ⟨e,he',f,hf,hce,hcf,hef⟩ := Dom.Band.border hd.2.1 hb hd' he hcd
    obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp (hd.1 he')
    obtain ⟨hf₁,hf₂⟩ := Finset.mem_filter.mp (hd.1 hf)
    exact hcf (h a ha c hc e he₁ f hf₁ hn hef he₂ hce hf₂)
  refine ⟨hs,hd.2.1,?_⟩
  intro d hd' e he'
  obtain ⟨he',hne⟩ := Finset.mem_sdiff.mp he'
  obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he'
  obtain ⟨hd₁,hd₂⟩ := Finset.mem_filter.mp (hd.1 hd')
  by_contra hn'
  have hae := h c hc a ha d hd₁ e he₁ (fun h => hn h.symm) hn'
    (Finset.mem_filter.mp (hs hd')).2 hd₂ he₂
  exact hn' (hd.2.2 d hd' e (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he₁,hae⟩,hne⟩))

theorem along (h : Three G A B) (hc : CoPart G (trace G b A) C)
    (hd : CoPart G (trace G a B) D) (ha : a ∈ C) (hb : b ∈ D) :
    ∀ c ∈ C, CoPart G (trace G c B) D := by
  have step (c) (hc' : c ∈ C) (d) (hd' : d ∈ C) (he : Gᶜ.Adj c d) :
      CoPart G (trace G c B) D = CoPart G (trace G d B) D := by
    obtain ⟨hc₁,hc₂⟩ := Finset.mem_filter.mp (hc.1 hc')
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_filter.mp (hc.1 hd')
    rw [compl_adj] at he
    exact propext ⟨fun hh => move h hc₁ hd₁ he.2 hh hb hd₂.symm,
      fun hh => move h hd₁ hc₁ (fun e => he.2 e.symm) hh hb hc₂.symm⟩
  intro c hc'
  exact (FHouse.across (fun c => CoPart G (trace G c B) D) hc.2.1 step ha hc').mp hd

def Rect (G : SimpleGraph V) (A B C D : Finset V) : Prop :=
  C.Nonempty ∧ D.Nonempty ∧ C ⊆ A ∧ D ⊆ B ∧
  (∀ a ∈ C, CoPart G (trace G a B) D) ∧ (∀ b ∈ D, CoPart G (trace G b A) C)

theorem mkRect (h : Three G A B) (hc : CoPart G (trace G b A) C)
    (hd : CoPart G (trace G a B) D) (ha : a ∈ C) (hb : b ∈ D) :
    Rect G A B C D :=
  ⟨⟨_,ha⟩,⟨_,hb⟩,hc.1.trans (Finset.filter_subset _ _),hd.1.trans (Finset.filter_subset _ _),
    along h hc hd ha hb,along (rev h) hd hc hb ha⟩

theorem column (h : Three G A B) (ha : a ∈ A) (hd : CoPart G (trace G a B) D) :
    ∃ C, Rect G A B C D ∧ a ∈ C := by
  obtain ⟨⟨b,hb⟩⟩ := hd.2.1.nonempty
  have he := (Finset.mem_filter.mp (hd.1 hb)).2
  obtain ⟨C,hc,hac⟩ := part G (show a ∈ trace G b A from Finset.mem_filter.mpr ⟨ha,he.symm⟩)
  exact ⟨C,mkRect h hc hd hac hb,hac⟩

end SixVertexEH.Cut
end
end

-- Source CPartition.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


theorem row (h : Three G A B) (hb : b ∈ B) (hc : CoPart G (trace G b A) C) :
    ∃ D, Rect G A B C D ∧ b ∈ D := by
  obtain ⟨D,⟨hd,hc,hd',hc',hx,hy⟩,hb⟩ := column (rev h) hb hc
  exact ⟨D,⟨hc,hd,hc',hd',hy,hx⟩,hb⟩

theorem rectSpec (hr : Rect G A B C D) : C ⊆ A ∧ D ⊆ B ∧ CompleteTo G C D ∧
    (subgraphOn Gᶜ C).Connected ∧ (subgraphOn Gᶜ D).Connected := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hc,hd,hx,hy⟩ := hr
  exact ⟨hc,hd,fun c hc d hd => (Finset.mem_filter.mp ((hx c hc).1 hd)).2,
    (hy b hb).2.1,(hx a ha).2.1⟩

end SixVertexEH.Cut
namespace SixVertexEH
open Cut
variable {V : Type}

/-- Lemma 13.1. Complete rectangles give the co-components in both directions. -/
theorem lem_13_1 [Fintype V] (G : SimpleGraph V) (A B : Finset V) (u v : V)
    (hyp : Avoids G domino ∧
      Distinguishes G A B u v ∧
      ¬ G.Adj u v) :
    ∃ (k : ℕ) (C D : Fin k → Finset V),
      (∀ i, C i ⊆ A ∧ D i ⊆ B ∧ CompleteTo G (C i) (D i) ∧
        (subgraphOn Gᶜ (C i)).Connected ∧ (subgraphOn Gᶜ (D i)).Connected) ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b → ∃! i, a ∈ C i ∧ b ∈ D i) ∧
      (∀ a ∈ A, ∀ X, CoPart G (trace G a B) X ↔ ∃ i, a ∈ C i ∧ D i = X) ∧
      (∀ b ∈ B, ∀ X, CoPart G (trace G b A) X ↔ ∃ i, b ∈ D i ∧ C i = X) := by
  have h := three hyp.1 hyp.2.1 hyp.2.2
  let R := {P : Finset V × Finset V // Rect G A B P.1 P.2}
  let e := (Fintype.equivFin R).symm
  let C := fun i => (e i).val.1
  let D := fun i => (e i).val.2
  have hr (i) : Rect G A B (C i) (D i) := (e i).property
  have index {U W} (hh : Rect G A B U W) : ∃ i, C i = U ∧ D i = W := by
    obtain ⟨i,hi⟩ := e.surjective (⟨(U,W),hh⟩ : R)
    exact ⟨i,by simp [C,D,hi]⟩
  refine ⟨_,C,D,fun i => rectSpec (hr i),?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨U,hu,ha'⟩ := part G (show a ∈ trace G b A from Finset.mem_filter.mpr ⟨ha,he.symm⟩)
    obtain ⟨W,hw,hb'⟩ := part G (show b ∈ trace G a B from Finset.mem_filter.mpr ⟨hb,he⟩)
    obtain ⟨i,hi,hj⟩ := index (mkRect h hu hw ha' hb')
    refine ⟨i,⟨hi.symm ▸ ha',hj.symm ▸ hb'⟩,?_⟩
    rintro j ⟨ha'',hb''⟩
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((same ((hr j).2.2.2.2.2 b hb'') hu ha'' ha').trans hi.symm)
      ((same ((hr j).2.2.2.2.1 a ha'') hw hb'' hb').trans hj.symm)
  · intro a ha W
    constructor
    · intro hw
      obtain ⟨U,hr',ha'⟩ := column h ha hw
      obtain ⟨i,hi,hj⟩ := index hr'
      exact ⟨i,hi.symm ▸ ha',hj⟩
    rintro ⟨i,hi,rfl⟩
    exact (hr i).2.2.2.2.1 _ hi
  · intro b hb U
    constructor
    · intro hu
      obtain ⟨W,hr',hb'⟩ := row h hb hu
      obtain ⟨i,hi,hj⟩ := index hr'
      exact ⟨i,hj.symm ▸ hb',hi⟩
    rintro ⟨i,hi,rfl⟩
    exact (hr i).2.2.2.2.2 _ hi

end SixVertexEH
end
end

-- Source CScale.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type}

/-- The surviving rectangle after deleting at most a fraction d on each side. -/
def Trimmed (A B X Y : Finset V) (d : ℝ) : Prop :=
  X ⊆ A ∧ Y ⊆ B ∧ sz (A \ X) ≤ d * sz A ∧ sz (B \ Y) ≤ d * sz B

/-- Edge count normalized by the sizes before either deletion. -/
def TrimCut (G : SimpleGraph V) (A B : Finset V) (d x : ℝ) : Prop :=
  ∃ X Y, Trimmed A B X Y d ∧ (cross G X Y : ℝ) ≤ x * sz A * sz B / 4

namespace Cut
variable {G : SimpleGraph V} {A B C D X Y : Finset V} {q p x r s : ℝ}

/-- One small threshold works simultaneously for the two descent arguments. -/
def cap : ℝ := (1/16:ℝ)^160

theorem capPos : 0 < cap := by unfold cap; positivity

theorem capSmall : cap ≤ 1/16 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (by decide)

theorem tiny (hq : 0 < q) (hu : q ≤ cap) (hr : 1/160 ≤ r) :
    q^r ≤ (1/16:ℝ) := by
  have h₁ : q ≤ 1 := hu.trans (capSmall.trans (by norm_num))
  have hl := Real.rpow_le_rpow hq.le hu (by norm_num : (0:ℝ) ≤ 1/160)
  unfold cap at hl
  rw [← Real.rpow_natCast_mul (by norm_num),show (↑(160:ℕ):ℝ)*(1/160) = 1 by norm_num,
    Real.rpow_one] at hl
  exact (Real.rpow_le_rpow_of_exponent_ge hq h₁ hr).trans hl

theorem decay (hq : 0 < q) (hu : q ≤ cap) (hr : s + 1/160 ≤ r) :
    q^r ≤ 1/16 * q^s := by
  have ht := tiny hq hu (show 1/160 ≤ r-s by linarith)
  have h := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hq.le s)
  rwa [← Real.rpow_add hq,sub_add_cancel] at h

theorem normalized (ha : 0 < sz A) (hb : 0 < sz B)
    (he : (cross G X Y:ℝ) ≤ p*sz A*sz B) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ p ∧ (cross G X Y:ℝ) = q*sz A*sz B := by
  refine ⟨(cross G X Y:ℝ)/(sz A*sz B),by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),← mul_assoc]
    exact he
  field_simp

theorem clip (ha : 0 < sz A) (hb : 0 < sz B) (hq : 0 < q)
    (he : (cross G X Y:ℝ) ≤ q*sz A*sz B) :
    ∃ U ⊆ X, ∃ W ⊆ Y, sz X - sz U ≤ Real.sqrt q * sz A ∧ sz Y - sz W ≤ Real.sqrt q * sz B ∧
      (∀ a ∈ U, (degIn G a W:ℝ) ≤ Real.sqrt q * sz B) ∧
      (∀ b ∈ W, (degIn G b U:ℝ) ≤ Real.sqrt q * sz A) := by
  obtain ⟨U,hu,hu',hd⟩ := Count.truncate (G:=G) (X:=X) (Y:=Y) (d:=Real.sqrt q * sz A)
    (by positivity : 0 < Real.sqrt q * sz B) (he.trans_eq (by rw [mul_mul_mul_comm (Real.sqrt q) _ (Real.sqrt q),← sq,Real.sq_sqrt hq.le]; ring))
  rw [Count.swap] at he
  obtain ⟨W,hw,hw',hf⟩ := Count.truncate (G:=G) (X:=Y) (Y:=X) (d:=Real.sqrt q * sz B)
    (by positivity : 0 < Real.sqrt q * sz A) (he.trans_eq (by rw [mul_mul_mul_comm (Real.sqrt q) _ (Real.sqrt q),← sq,Real.sq_sqrt hq.le]; ring))
  exact ⟨U,hu,W,hw,by linarith,by linarith,
    fun a h => (Count.degMono G a hw).trans (hd a h),
    fun b h => (Count.degMono G b hu).trans (hf b h)⟩

end Cut
end SixVertexEH
end
end

-- Source CDescent.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {r z : ℝ}

/-- Budget left for all subsequent rounds after q falls to at most q². -/
theorem refund (hq : 0 < q) (hu : q ≤ cap) (hz : 0 ≤ z) (hz' : z ≤ q^2)
    (hr : 1/160 ≤ r) :
    3/2*q^r + 2*z^r ≤ 2*q^r := by
  have h := Real.rpow_le_rpow hz hz' (show 0 ≤ r by linarith)
  rw [← Real.rpow_natCast_mul hq.le] at h
  have : r + 1/160 ≤ (↑(2:ℕ):ℝ)*r := by push_cast; linarith
  have hm : z^r ≤ 1/16 * q^r := h.trans (decay hq hu this)
  linarith only [hm,Real.rpow_nonneg hq.le r]

def Round (G : SimpleGraph V) (A B : Finset V) (r : ℝ)
    (S : Finset V → Finset V → ℝ → Prop) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, ∀ q : ℝ, 0 < q → q ≤ cap →
    (cross G X Y:ℝ) = q*sz A*sz B →
    ∃ U ⊆ X, ∃ W ⊆ Y, sz X - sz U ≤ 3/2 * q^r * sz A ∧
      sz Y - sz W ≤ 3/2 * q^r * sz B ∧
      (S U W q ∨ (cross G U W:ℝ) ≤ q^2 * sz A * sz B)

/- Minimize the current edge count with the future cost reserved. A further
unsuccessful round would preserve the budget and lower the minimum. -/
set_option maxHeartbeats 600000 in
theorem descent (S : Finset V → Finset V → ℝ → Prop)
    (ha : 0 < sz A) (hb : 0 < sz B) (hp : p ≤ cap) (hx : 0 < x)
    (hr : 1/160 ≤ r) (he : (cross G A B:ℝ) ≤ p*sz A*sz B) (step : Round G A B r S) :
    ∃ X Y, Trimmed A B X Y (2 * p^r) ∧
      ((cross G X Y:ℝ) ≤ x*sz A*sz B/4 ∨ ∃ q : ℝ, x/4 ≤ q ∧ q ≤ p ∧ S X Y q) := by
  let T := (A.powerset ×ˢ B.powerset).filter (fun P =>
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ p ∧ (cross G P.1 P.2:ℝ) = q*sz A*sz B ∧
      sz A - sz P.1 + 2*q^r*sz A ≤ 2*p^r*sz A ∧
      sz B - sz P.2 + 2*q^r*sz B ≤ 2*p^r*sz B)
  have ht : (A,B) ∈ T := by
    obtain ⟨q,hq,hq',he'⟩ := normalized ha hb he
    have hm := Real.rpow_le_rpow hq hq' (show 0 ≤ r by linarith)
    refine Finset.mem_filter.mpr ⟨by simp, q,hq,hq',he',?_,?_⟩
    · simp only [sub_self,zero_add]
      gcongr
    · simp only [sub_self,zero_add]
      gcongr
  obtain ⟨⟨X,Y⟩,ht',hmin⟩ := Finset.exists_min_image T (fun P => cross G P.1 P.2) ⟨_,ht⟩
  obtain ⟨hs,q,hq,hp',he',hu,hv⟩ := Finset.mem_filter.mp ht'
  obtain ⟨hX,hY⟩ := Finset.mem_product.mp hs
  have hx' : X ⊆ A := Finset.mem_powerset.mp hX
  have hy' : Y ⊆ B := Finset.mem_powerset.mp hY
  dsimp only at he' hu hv
  have hqr := Real.rpow_nonneg hq r
  by_cases hs' : q ≤ x/4
  · refine ⟨X,Y,⟨hx',hy',?_,?_⟩,Or.inl ?_⟩
    · rw [Count.sub hx']
      linarith only [hu,show 0 ≤ 2*q^r*sz A by positivity]
    · rw [Count.sub hy']
      linarith only [hv,show 0 ≤ 2*q^r*sz B by positivity]
    linarith only [he',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' ha.le) hb.le]
  have hq' : 0 < q := by linarith
  have hcap := hp'.trans hp
  obtain ⟨U,hU,W,hW,hl,hm,hout⟩ := step X hx' Y hy' q hq' hcap he'
  have hU' := hU.trans hx'
  have hW' := hW.trans hy'
  rcases hout with h|h
  · refine ⟨U,W,⟨hU',hW',?_,?_⟩,Or.inr ⟨q,by linarith,hp',h⟩⟩
    · rw [Count.sub hU']
      linarith only [hu,hl,show 0 ≤ q^r*sz A by positivity]
    · rw [Count.sub hW']
      linarith only [hv,hm,show 0 ≤ q^r*sz B by positivity]
  obtain ⟨z,hz,hz',he''⟩ := normalized ha hb h
  have hsq : q^2 < q := by nlinarith [hcap.trans capSmall]
  have hl' := refund hq' hcap hz hz' hr
  have hu' : (U,W) ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hU', Finset.mem_powerset.mpr hW'⟩,z,hz,
      hz'.trans (hsq.le.trans hp'),he'',?_,?_⟩
    · dsimp only
      linarith only [hu,hl,mul_le_mul_of_nonneg_right hl' ha.le]
    · dsimp only
      linarith only [hv,hm,mul_le_mul_of_nonneg_right hl' hb.le]
  have hle : (cross G X Y:ℝ) ≤ cross G U W := Nat.cast_le.mpr (hmin _ hu')
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsq ha) hb
  linarith only [he',h,hle,hlt]

end SixVertexEH.Cut
end
end

-- Source CThin.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


def Rows (G : SimpleGraph V) (A B X Y : Finset V) (q : ℝ) : Prop :=
  ∃ R ⊆ X, q ^ ((1 : ℝ) / 8) * sz A ≤ sz R ∧
    (∀ r ∈ R, q ^ 2 * sz B ≤ sz (trace G r Y) ∧ sz (trace G r Y) ≤ Real.sqrt q * sz B) ∧
    ∀ b ∈ B, sz (R.filter (fun r => b ∈ trace G r Y)) ≤ Real.sqrt q * sz A

theorem rowStep (G : SimpleGraph V) (ha : 0 < sz A) (hb : 0 < sz B) :
    Round G A B (1/8) (Rows G A B) := by
  intro X hx Y _ q hq hu he
  obtain ⟨U,hu',W,hw,hl,hm,hd,hf⟩ := clip ha hb hq he.le
  have ht : Real.sqrt q + q^(1/8:ℝ) ≤ 3/2 * q^(1/8:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hs : q^(1/2:ℝ) ≤ 1/16 * q^(1/8:ℝ) := decay hq hu (by norm_num)
    linarith only [hs,Real.rpow_nonneg hq.le (1/8:ℝ)]
  have ht' : Real.sqrt q ≤ 3/2 * q^(1/8:ℝ) := by
    linarith only [ht,Real.rpow_nonneg hq.le (1/8:ℝ)]
  have hw' := hm.trans (mul_le_mul_of_nonneg_right ht' hb.le)
  let R := U.filter (fun a => q^2 * sz B ≤ (degIn G a W:ℝ))
  have hr : R ⊆ U := Finset.filter_subset _ _
  by_cases hs : q^(1/8:ℝ) * sz A ≤ sz R
  · refine ⟨U,hu',W,hw,hl.trans (mul_le_mul_of_nonneg_right ht' ha.le),hw',Or.inl
      ⟨R,hr,hs,fun a h => ⟨(Finset.mem_filter.mp h).2,hd a (hr h)⟩,?_⟩⟩
    intro b _
    by_cases h : b ∈ W
    · apply le_trans _ (hf b h)
      apply Count.mono (Y:=trace G b U)
      intro a h
      obtain ⟨har,he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hr har,(Finset.mem_filter.mp he).2.symm⟩
    have hz : R.filter (fun a => b ∈ trace G a W) = ∅ := by
      exact Finset.eq_empty_of_forall_notMem fun _ h' =>
        h (Finset.mem_filter.mp (Finset.mem_filter.mp h').2).1
    rw [hz]
    simp only [sz,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) ha.le
  have hsub : U \ R ⊆ U := Finset.sdiff_subset
  refine ⟨U \ R,hsub.trans hu',W,hw,?_,hw',Or.inr ?_⟩
  · rw [Count.sub hr]
    linarith only [hl,hs,mul_le_mul_of_nonneg_right ht ha.le]
  have hd' (a) (h : a ∈ U \ R) : (degIn G a W:ℝ) ≤ q^2 * sz B := by
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp h
    exact le_of_not_gt fun h' => hn (Finset.mem_filter.mpr ⟨h,h'.le⟩)
  apply (Count.upper hd').trans
  have hs' := Count.mono (hsub.trans (hu'.trans hx))
  exact (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ q^2 * sz B)).trans_eq (by ring)

end SixVertexEH.Cut
namespace SixVertexEH

/-- Lemma 13.3. The row and column bounds refer to the original orders. -/
theorem lem_13_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ c → ∀ x : ℝ, 0 < x → x < 1 / 4 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)), A.Nonempty → B.Nonempty →
    Disjoint A B → density G A B ≤ p →
    ∃ X Y, Trimmed A B X Y (2 * p ^ ((1 : ℝ) / 8)) ∧
      ((cross G X Y : ℝ) ≤ x * sz A * sz B / 4 ∨
        ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ p ∧ ∃ R ⊆ X, q ^ ((1 : ℝ) / 8) * sz A ≤ sz R ∧
        (∀ r ∈ R, q ^ 2 * sz B ≤ sz (trace G r Y) ∧ sz (trace G r Y) ≤ Real.sqrt q * sz B) ∧
        ∀ b ∈ B, sz (R.filter (fun r => b ∈ trace G r Y)) ≤ Real.sqrt q * sz A) := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro p _ hp x hx _ n G A B ha hb _ hd
  have h₁ := Count.pos ha
  have h₂ := Count.pos hb
  obtain ⟨X,Y,ht,hun⟩ := Cut.descent (Cut.Rows G A B) h₁ h₂ hp hx (by norm_num : (1:ℝ)/160 ≤ 1/8)
    ((Count.densityIff h₁ h₂).mp hd) (Cut.rowStep G h₁ h₂)
  refine ⟨X,Y,ht,hun.imp_right ?_⟩
  rintro ⟨q,hq,hp,R,hr,hs,hd,hb⟩
  refine ⟨q,hq,hp,R,hr,hs,hd,fun b h => le_trans ?_ (hb b h)⟩
  apply Count.mono
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ha

end SixVertexEH
end
end

-- Source CSmall.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


/-- Neighbors lying in co-components below the required size. -/
def small (G : SimpleGraph V) (Y : Finset V) (w : ℝ) (a : V) :=
  (trace G a Y).filter (fun b => ∃ D, CoPart G (trace G a Y) D ∧ b ∈ D ∧ sz D < w)

theorem smallDegree {w : ℝ} (hb : b ∈ small G Y w a) :
    (degIn Gᶜ b (small G Y w a) : ℝ) < w := by
  obtain ⟨_,D,hd,hb,hl⟩ := Finset.mem_filter.mp hb
  refine lt_of_le_of_lt (Count.mono (X:=trace Gᶜ b (small G Y w a)) ?_) hl
  intro d he
  simp only [trace,Finset.mem_filter] at he
  obtain ⟨hd',he⟩ := he
  rw [compl_adj] at he
  by_contra hn
  exact he.2 (hd.2.2 b hb d (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd').1,hn⟩))

theorem smallBound (hp : 0 < sz B) (hs : Y ⊆ B) (hq : 0 < q) (hu : q ≤ cap)
    (hn : ¬ SparsePart Gᶜ B (q^3) (q^L)) (a : V) :
    sz (small G Y (q^(L+4) * sz B) a) < q^2/2 * sz B := by
  let R := small G Y (q^(L+4) * sz B) a
  have hb' := hp.le
  have hq' := hu.trans capSmall
  by_contra! hr
  have h₁ : q^3 ≤ q^2/2 := by nlinarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg q),sq_nonneg q]
  have h₂ : q^4 ≤ q^3 := pow_le_pow_of_le_one hq.le (by linarith) (by decide)
  refine hn ⟨R,(Finset.filter_subset _ _).trans ((Count.traceSub _ _ _).trans hs),
    (mul_le_mul_of_nonneg_right h₁ hb').trans hr,?_⟩
  intro b hb
  apply (smallDegree hb).le.trans
  have h₃ : q^(4:ℝ) = q^4 := by norm_cast
  rw [Real.rpow_add hq,h₃,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (h₂.trans h₁) hb').trans hr)
    (Real.rpow_nonneg hq.le _)

theorem coverCount (R S : V → Finset V) (hr : ∀ a ∈ X, R a ⊆ Y)
    (hs : ∀ b ∈ Y, S b ⊆ X)
    (h : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b → b ∈ R a ∨ a ∈ S b) :
    (cross G X Y:ℝ) ≤ (∑ a ∈ X, sz (R a)) + ∑ b ∈ Y, sz (S b) := by
  have aux (X Y : Finset V) (R : V → Finset V) (h : ∀ a ∈ X, R a ⊆ Y) :
      (∑ a ∈ X, sz (R a)) = ∑ a ∈ X, ∑ b ∈ Y, if b ∈ R a then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    have he : Y.filter (· ∈ R a) = R a := by
      ext b
      exact Finset.mem_filter.trans ⟨And.right,fun hb => ⟨h a ha hb,hb⟩⟩
    rw [← Finset.sum_filter,he]
    simp [sz]
  rw [aux _ _ R hr,aux _ _ S hs,Finset.sum_comm (s:=Y),← Finset.sum_add_distrib,
    Count.sumDegree]
  apply Finset.sum_le_sum
  intro a ha
  rw [degIn,trace,Finset.card_filter,Nat.cast_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b hb
  by_cases he : G.Adj a b
  · rcases h a ha b hb he with hh|hh <;> simp [he,hh] <;> split <;> norm_num
  simp [he]
  split <;> split <;> norm_num

end SixVertexEH.Cut
end
end

-- Source CBig.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


theorem restrict (h : Three G A B) (hx : X ⊆ A) (hy : Y ⊆ B) :
    Three G X Y := fun a ha b hb c hc d hd => h a (hx ha) b (hx hb) c (hy hc) d (hy hd)

theorem fewSmall (ha : 0 < sz A) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hq : 0 < q) (hu : q ≤ cap) (hn : ¬ SparsePart Gᶜ A (q^3) (q^L)) :
    (∑ b ∈ Y, sz (small G X (q^(L+4) * sz A) b)) ≤ sz B * (q^2/2 * sz A) := by
  refine (Finset.sum_le_sum (fun b (_ : b ∈ Y) => (smallBound ha hx hq hu hn b).le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Count.mono hy) (by positivity)

theorem big (ha : 0 < sz A) (hb : 0 < sz B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hq : 0 < q) (hu : q ≤ cap) (h : Three G A B)
    (hn : ¬ SparsePart Gᶜ A (q^3) (q^L)) (hm : ¬ SparsePart Gᶜ B (q^3) (q^L))
    (he : q^2 * sz A * sz B < (cross G X Y:ℝ)) :
    ∃ C D, Rect G X Y C D ∧ q^(L+4) * sz A ≤ sz C ∧ q^(L+4) * sz B ≤ sz D := by
  by_contra hf
  let R := small G Y (q^(L+4) * sz B)
  let S := small G X (q^(L+4) * sz A)
  have cover (a) (ha : a ∈ X) (b) (hb : b ∈ Y) (hab : G.Adj a b) :
      b ∈ R a ∨ a ∈ S b := by
    have hba : b ∈ trace G a Y := Finset.mem_filter.mpr ⟨hb,hab⟩
    have hab' : a ∈ trace G b X := Finset.mem_filter.mpr ⟨ha,hab.symm⟩
    obtain ⟨C,hc,ha'⟩ := part G hab'
    obtain ⟨D,hd,hb'⟩ := part G hba
    by_cases hc' : sz C < q^(L+4) * sz A
    · exact Or.inr (Finset.mem_filter.mpr ⟨hab',C,hc,ha',hc'⟩)
    have hd' : sz D < q^(L+4) * sz B :=
      lt_of_not_ge fun hw => hf ⟨C,D,mkRect (restrict h hx hy) hc hd ha' hb',le_of_not_gt hc',hw⟩
    exact Or.inl (Finset.mem_filter.mpr ⟨hba,D,hd,hb',hd'⟩)
  have h₁ := coverCount R S
    (fun a _ => (Finset.filter_subset _ _).trans (Count.traceSub G a Y))
    (fun b _ => (Finset.filter_subset _ _).trans (Count.traceSub G b X)) cover
  exact he.not_ge (h₁.trans ((add_le_add (fewSmall hb hy hx hq hu hm)
    (fewSmall ha hx hy hq hu hn)).trans_eq (by ring)))

end SixVertexEH.Cut
end
end

-- Source CChain.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


def Bound (G : SimpleGraph V) (X Y : Finset V) (r : ℝ) : Prop :=
  ∀ a ∈ X, (degIn G a Y:ℝ) ≤ r * sz Y

/-- The later sides obey degree bounds into the earlier opposite sides. -/
structure Chain (G : SimpleGraph V) (X Y : Finset V) (m n r : ℝ)
    {k : ℕ} (P Q : Fin k → Finset V) : Prop where
  left : ∀ i, P i ⊆ X ∧ (P i).Nonempty ∧ m ≤ sz (P i) ∧ (subgraphOn Gᶜ (P i)).Connected
  right : ∀ i, Q i ⊆ Y ∧ (Q i).Nonempty ∧ n ≤ sz (Q i) ∧ (subgraphOn Gᶜ (Q i)).Connected
  edge : ∀ i, CompleteTo G (P i) (Q i)
  back : ∀ i j, i < j → Bound G (P j) (Q i) r ∧ Bound G (Q j) (P i) r

variable {m l r : ℝ} {P Q : Fin k → Finset V} {U W : Finset V}

theorem prepend (h : Chain G U W m l r P Q) (hu : U ⊆ X) (hw : W ⊆ Y)
    (hr : Rect G X Y C D) (hc : m ≤ sz C) (hd : l ≤ sz D)
    (h₁ : Bound G U D r) (h₂ : Bound G W C r) :
    ∃ P Q : Fin (k+1) → Finset V, Chain G X Y m l r P Q := by
  let P' : Fin (k+1) → Finset V := Fin.cons C P
  let Q' : Fin (k+1) → Finset V := Fin.cons D Q
  have hp₀ : P' 0 = C := rfl
  have hq₀ : Q' 0 = D := rfl
  have hp₁ (i : Fin k) : P' i.succ = P i := by simp [P']
  have hq₁ (i : Fin k) : Q' i.succ = Q i := by simp [Q']
  obtain ⟨hx,hy,he,ha,hb⟩ := rectSpec hr
  refine ⟨P',Q',?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hx,hr.1,hc,ha⟩
    | succ i => rw [hp₁]; exact ⟨(h.left i).1.trans hu,(h.left i).2⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hy,hr.2.1,hd,hb⟩
    | succ i => rw [hq₁]; exact ⟨(h.right i).1.trans hw,(h.right i).2⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => rw [hp₁,hq₁]; exact h.edge i
  intro i j hij
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      rw [hp₀,hq₀,hp₁,hq₁]
      exact ⟨fun a ha => h₁ a ((h.left j).1 ha),fun a ha => h₂ a ((h.right j).1 ha)⟩
    | succ i =>
      rw [hp₁,hq₁,hp₁,hq₁]
      exact h.back i j (Fin.succ_lt_succ_iff.mp hij)

theorem prune (hd : D.Nonempty) (hq : 0 < q)
    (h : ∀ b ∈ D, (degIn G b X:ℝ) ≤ Real.sqrt q * sz A) :
    ∃ U ⊆ X, sz X - sz U ≤ q^(3/8:ℝ) * sz A ∧ Bound G U D (q^(1/8:ℝ)) := by
  have h₁ := Count.pos hd
  have h₂ := Count.upper h
  rw [Count.swap,Real.sqrt_eq_rpow] at h₂
  have he : sz D * (q^(1/2:ℝ) * sz A) = q^(3/8:ℝ) * sz A * (q^(1/8:ℝ)*sz D) := by
    rw [show (1/2:ℝ) = 3/8+1/8 by norm_num,Real.rpow_add hq]
    ring
  obtain ⟨U,hu,hl,hu'⟩ := Count.truncate (by positivity) (h₂.trans_eq he)
  exact ⟨U,hu,by linarith only [hl],hu'⟩

end SixVertexEH.Cut
end
end

-- Source CSelect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


theorem select (ha : 0 < sz A) (hb : 0 < sz B) (hq : 0 < q) (hu : q ≤ cap)
    (h : Three G A B) (hn : ¬ SparsePart Gᶜ A (q^3) (q^L))
    (hm : ¬ SparsePart Gᶜ B (q^3) (q^L)) (k : ℕ)
    (hx : X ⊆ A) (hy : Y ⊆ B)
    (hf : ∀ a ∈ X, (degIn G a Y:ℝ) ≤ Real.sqrt q * sz B)
    (hg : ∀ b ∈ Y, (degIn G b X:ℝ) ≤ Real.sqrt q * sz A) :
    (∃ P Q : Fin k → Finset V, Chain G X Y (q^(L+4)*sz A) (q^(L+4)*sz B) (q^(1/8:ℝ)) P Q) ∨
    ∃ U ⊆ X, ∃ W ⊆ Y, sz X - sz U ≤ k*q^(3/8:ℝ)*sz A ∧ sz Y - sz W ≤ k*q^(3/8:ℝ)*sz B ∧
      (cross G U W:ℝ) ≤ q^2 * sz A * sz B := by
  induction k generalizing X Y with
  | zero =>
    exact Or.inl ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0⟩
  | succ k ih =>
    by_cases he : (cross G X Y:ℝ) ≤ q^2*sz A*sz B
    · exact Or.inr ⟨X,by rfl,Y,by rfl,by rw [sub_self]; positivity,by rw [sub_self]; positivity,he⟩
    obtain ⟨C,D,hr,hc,hd⟩ := big ha hb hx hy hq hu h hn hm (lt_of_not_ge he)
    obtain ⟨U,hU,hl,hd'⟩ := prune hr.2.1 hq (fun b hb => hg b (hr.2.2.2.1 hb))
    obtain ⟨W,hW,hk,hc'⟩ := prune hr.1 hq (fun a ha => hf a (hr.2.2.1 ha))
    rcases ih (hU.trans hx) (hW.trans hy)
      (fun a ha => (Count.degMono G a hW).trans (hf a (hU ha)))
      (fun b hb => (Count.degMono G b hU).trans (hg b (hW hb))) with
      ⟨P,Q,hpq⟩|⟨U',hU',W',hW',hl',hk',he'⟩
    · exact Or.inl (prepend hpq hU hW hr hc hd hd' hc')
    refine Or.inr ⟨U',hU'.trans hU,W',hW'.trans hW,?_,?_,he'⟩
    · rw [Nat.cast_succ]
      linarith only [hl',hl]
    rw [Nat.cast_succ]
    linarith only [hk',hk]

end SixVertexEH.Cut
end
end

-- Source CBack.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


theorem kBound (hq : 0 < q) (hu : q ≤ cap) (hk : k = ⌈q^(-(1:ℝ)/32)⌉₊) :
    (k:ℝ) ≤ 2*q^(-(1:ℝ)/32) := by
  have h₁ : q ≤ 1 := (hu.trans capSmall).trans (by norm_num)
  have h₂ : 1 ≤ q^(-(1:ℝ)/32) := by
    simpa using (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num : -(1:ℝ)/32 ≤ 0))
  rw [hk]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ q^(-(1:ℝ)/32) by positivity),h₂]

theorem kCost (hq : 0 < q) (hu : q ≤ cap) (hk : k = ⌈q^(-(1:ℝ)/32)⌉₊) :
    Real.sqrt q + k*q^(3/8:ℝ) ≤ 3/2*q^(1/4:ℝ) := by
  have hl := mul_le_mul_of_nonneg_right (kBound hq hu hk) (Real.rpow_nonneg hq.le (3/8:ℝ))
  rw [mul_assoc,← Real.rpow_add hq] at hl
  have h₁ : q^(-(1:ℝ)/32 + 3/8) ≤ 1/16 * q^(1/4:ℝ) := decay hq hu (by norm_num)
  have h₂ : q^(1/2:ℝ) ≤ 1/16 * q^(1/4:ℝ) := decay hq hu (by norm_num)
  rw [Real.sqrt_eq_rpow]
  linarith only [h₁,h₂,hl,Real.rpow_nonneg hq.le (1/4:ℝ)]

theorem kHalf (hq : 0 < q) (hu : q ≤ cap) (hk : k = ⌈q^(-(1:ℝ)/32)⌉₊) :
    (k:ℝ)*(q^(1/32:ℝ))^2 ≤ 1/2 := by
  have hl := mul_le_mul_of_nonneg_right (kBound hq hu hk) (sq_nonneg (q^(1/32:ℝ)))
  rw [← Real.rpow_mul_natCast hq.le,mul_assoc,← Real.rpow_add hq] at hl
  rw [← Real.rpow_mul_natCast hq.le]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_left (tiny hq hu (by norm_num)) (by norm_num))
  norm_num

theorem backTrim (hq : 0 < q) (hu : q ≤ cap) (hk : k = ⌈q^(-(1:ℝ)/32)⌉₊)
    (hp : ∀ i, 0 < sz (P i)) (ht : ∀ i, 0 < sz (Q i))
    (h : ∀ i j, i < j → Bound G (P j) (Q i) (q^(1/8:ℝ)) ∧
      Bound G (Q j) (P i) (q^(1/8:ℝ))) :
    ∃ M : Fin k → Finset V, (∀ i, M i ⊆ P i ∧ sz (P i) / 2 ≤ sz (M i)) ∧
      ∀ i j, i ≠ j → Bound G (M i) (Q j) (q^(1/16:ℝ)) := by
  have ht' (i j) (hij : i < j) :
      density G (P i) (Q j) ≤ (q^(1/32:ℝ))^2 * q^(1/16:ℝ) := by
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq,
      show (1/32:ℝ)*↑(2:ℕ)+1/16 = 1/8 by norm_num,Count.densityIff (hp i) (ht j),Count.swap]
    exact (Count.upper (h i j hij).2).trans_eq (by ring)
  choose M hm hs hf using fun i => Transfer.oneRow (J:=G) (B:=Q) (by positivity)
    (kHalf hq hu hk) (hp i) ht (fun j => i < j) (fun _ => q^(1/16:ℝ))
    (fun _ => by positivity) (ht' i)
  refine ⟨M,fun i => ⟨hm i,hs i⟩,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact hf i j h'
  intro a ha
  have hl : q^(1/8:ℝ) ≤ q^(1/16:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num)) (by norm_num)
  exact ((h j i h').1 a (hm i ha)).trans (mul_le_mul_of_nonneg_right hl (ht j).le)

end SixVertexEH.Cut
end
end

-- Source CRigid.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


theorem miss (hd : D.Nonempty) (hr : r < 1) (hl : Bound G X D r)
    (ha : a ∈ X) : ¬ Full G a D := by
  intro h
  have hs : D ⊆ trace G a D := fun d hd => Finset.mem_filter.mpr ⟨hd,h d hd⟩
  exact (mul_lt_of_lt_one_left (Count.pos hd) hr).not_ge ((Count.mono hs).trans (hl a ha))

theorem rigid (h : Three G A B) (ha : a ∈ A) (hc : C ⊆ A) (hd : D ⊆ B)
    (he : CompleteTo G C D) (hk : (subgraphOn Gᶜ D).Connected)
    (hn : ¬Full G a D) (hb : b ∈ D) (hab : G.Adj a b) : Full G a C := by
  unfold Full at hn
  push Not at hn
  obtain ⟨d,hd',had⟩ := hn
  obtain ⟨e,he',f,hf,hae,haf,hef⟩ := Dom.Band.border hk hb hd' hab had
  intro c hc'
  by_contra hn'
  exact haf (h c (hc hc') a ha e (hd he') f (hd hf) (fun e => hn' e.symm) hef
    (he c hc' e he') hae (he c hc' f hf))

theorem mixedCut (h : Three G A B) (ha : a ∈ A) (hc : C ⊆ A) (hd : D ⊆ B)
    (he : CompleteTo G C D) (hk : (subgraphOn Gᶜ D).Connected)
    (hn : ¬Full G a D) (hx : X ⊆ C) (hm : Mixed G a X) : EmptyTo G a D :=
  fun _ hb hab => hm.1 (fun c hc' => rigid h ha hc hd he hk hn hb hab c (hx hc'))

theorem witness (hm : Mixed G a X) (hx : X ⊆ C) (hk : (subgraphOn Gᶜ C).Connected) :
    ∃ c ∈ C, ∃ d ∈ C, G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj c d := by
  obtain ⟨hn,he⟩ := hm
  unfold Full at hn
  unfold EmptyTo at he
  push Not at hn he
  obtain ⟨c,hc,hc'⟩ := he
  obtain ⟨d,hd,hd'⟩ := hn
  exact Dom.Band.border hk (hx hc) (hx hd) hc' hd'

theorem noDouble (hg : Avoids G domino) (h : Three G A B)
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) (hc : C ⊆ A) (hd : D ⊆ B)
    (he : CompleteTo G C D) (hk : (subgraphOn Gᶜ C).Connected)
    (hl : (subgraphOn Gᶜ D).Connected) (hn : ¬Full G a D) (hn' : ¬Full G b C)
    (hx : X ⊆ C) (hy : Y ⊆ D) (hm : Mixed G a X) (hm' : Mixed G b Y) : False := by
  have h₁ := mixedCut h ha hc hd he hl hn hx hm
  have h₂ := mixedCut (rev h) hb hd hc (fun d hd c hc => (he c hc d hd).symm) hk hn' hy hm'
  obtain ⟨c,hc',e,he',hac,hae,hce⟩ := witness hm hx hk
  obtain ⟨d,hd',f,hf,hbd,hbf,hdf⟩ := witness hm' hy hl
  exact Dom.forbidden hg hac.symm (fun h => h₂ c hc' h.symm) (he c hc' d hd') hce
    (he c hc' f hf) hab (h₁ d hd') hae (h₁ f hf) hbd (h₂ e he') hbf
    (he e he' d hd').symm hdf (he e he' f hf)

end SixVertexEH.Cut
end
end

-- Source CBlock.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


theorem shrinkBound (hq : 0 < q) (hu : q ≤ cap)
    (h : Bound G A B (q^(1/16:ℝ))) (hy : Y ⊆ B) (hw : sz B / 2 ≤ sz Y) :
    Bound G A Y (q^(1/20:ℝ)) := by
  have he : q^(1/16:ℝ) ≤ 1/16 * q^(1/20:ℝ) := decay hq hu (by norm_num)
  intro a ha
  refine ((Count.degMono G a hy).trans (h a ha)).trans ?_
  have hb := Count.nn B
  have hl := Real.rpow_nonneg hq.le (1/20:ℝ)
  linarith only [mul_le_mul_of_nonneg_right he hb,mul_le_mul_of_nonneg_left hw hl,
    mul_nonneg hl hb]

theorem shrinkWidth (hq : 0 < q) (hu : q ≤ cap)
    (h : q^(L+4)*sz A ≤ sz X) (hw : sz X / 2 ≤ sz Y) :
    q^(L+5)*sz A ≤ sz Y := by
  have he : q^(L+5) ≤ 1/16 * q^(L+4) := decay hq hu (by linarith)
  have ha := Count.nn A
  linarith only [mul_le_mul_of_nonneg_right he ha,h,hw,Count.nn X]

theorem makeBlocks (hq : 0 < q) (hu : q ≤ cap)
    (hp : ∀ i, P i ⊆ A ∧ (P i).Nonempty ∧ q^(L+4)*sz A ≤ sz (P i))
    (ht : ∀ i, (Q i).Nonempty) (he : ∀ i, CompleteTo G (P i) (Q i))
    (hm : ∀ i, M i ⊆ P i ∧ sz (P i)/2 ≤ sz (M i))
    (hb : ∀ i j, i ≠ j → Bound G (M i) (Q j) (q^(1/16:ℝ))) :
    Blocks A M (q^(L+5)*sz A) := by
  constructor
  · intro i
    refine ⟨(hm i).1.trans (hp i).1,Count.nonempty (lt_of_lt_of_le ?_ (hm i).2),
      shrinkWidth hq hu (hp i).2.2 (hm i).2⟩
    exact half_pos (Count.pos (hp i).2.1)
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  exact miss (ht j) ((tiny hq hu (by norm_num : (1:ℝ)/160 ≤ 1/16)).trans_lt (by norm_num))
    (hb i j hij) ha (he j a ((hm j).1 ha'))

theorem univBlocks [Fintype V] (h : Blocks A P r) : Blocks Finset.univ P 0 :=
  ⟨fun i => ⟨Finset.subset_univ _,(h.1 i).2.1,Count.nn _⟩,h.2⟩

def Found [Fintype V] (G : SimpleGraph V) (A B : Finset V) (L q : ℝ) :=
  let k := ⌈q ^ (-(1 : ℝ) / 32)⌉₊
  ∃ X Y : Fin k → Finset V, Blocks A X (q ^ (L + 5) * sz A) ∧
    Blocks B Y (q ^ (L + 5) * sz B) ∧ Paired G X Y (q ^ ((1 : ℝ) / 20)) ∧
    OffDiagonal G X Y ∧ OneUniform G X Y

end SixVertexEH.Cut
end
end

-- Source CAssemble.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


set_option maxHeartbeats 600000 in
theorem assemble [Fintype V] (hq : 0 < q) (hu : q ≤ cap) (hk : k = ⌈q^(-(1:ℝ)/32)⌉₊)
    (hg : Avoids G domino) (h : Three G A B) (hs : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (ht : Chain G X Y (q^(L+4)*sz A) (q^(L+4)*sz B) (q^(1/8:ℝ)) P Q) :
    Found G A B L q := by
  have hp (i) : P i ⊆ A := (ht.left i).1.trans hx
  have hb (i) : Q i ⊆ B := (ht.right i).1.trans hy
  have h₁ (i) := Count.pos (ht.left i).2.1
  have h₂ (i) := Count.pos (ht.right i).2.1
  have h₃ (i) : CompleteTo G (Q i) (P i) := fun a ha b hb => (ht.edge i b hb a ha).symm
  obtain ⟨M,hm,hm'⟩ := backTrim hq hu hk h₁ h₂ ht.back
  obtain ⟨N,hn,hn'⟩ := backTrim hq hu hk h₂ h₁ (fun i j hij => (ht.back i j hij).symm)
  have hM := makeBlocks (L:=L) hq hu
    (fun i => ⟨hp i,(ht.left i).2.1,(ht.left i).2.2.1⟩) (fun i => (ht.right i).2.1)
    ht.edge hm hm'
  have hN := makeBlocks (L:=L) hq hu
    (fun i => ⟨hb i,(ht.right i).2.1,(ht.right i).2.2.1⟩) (fun i => (ht.left i).2.1)
    h₃ hn hn'
  have he (i) : CompleteTo G (M i) (N i) := fun a ha b hb =>
    ht.edge i a ((hm i).1 ha) b ((hn i).1 hb)
  have hr : q^(1/16:ℝ) < 1 := (tiny hq hu (by norm_num)).trans_lt (by norm_num)
  unfold Found
  rw [← hk]
  refine ⟨M,N,hM,hN,⟨univBlocks hM,univBlocks hN,
    fun i j => hs.mono (hM.1 i).1 (hN.1 j).1,he,?_⟩,?_,?_⟩
  · intro i j hij
    exact ⟨shrinkBound hq hu (hm' i j hij) (hn j).1 (hn j).2,
      shrinkBound hq hu (hn' j i hij.symm) (hm i).1 (hm i).2⟩
  · intro i j hij a ha b hb' hab
    have ha' := miss (ht.right j).2.1 hr (hm' i j hij) ha
    have hb'' := miss (ht.left i).2.1 hr (hn' j i hij.symm) hb'
    have f := rigid h ((hM.1 i).1 ha) (hp j) (hb j) (ht.edge j) (ht.right j).2.2.2 ha'
      ((hn j).1 hb') hab
    have g := rigid (rev h) ((hN.1 j).1 hb') (hb i) (hp i) (h₃ i) (ht.left i).2.2.2 hb''
      ((hm i).1 ha) hab.symm
    exact ⟨fun _ h => f _ ((hm j).1 h),fun _ h => g _ ((hn i).1 h)⟩
  intro i j hij
  by_contra! hf
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb',hb''⟩⟩ := hf
  exact noDouble hg h ((hM.1 i).1 ha) ((hN.1 i).1 hb') (he i a ha b hb')
    (hp j) (hb j) (ht.edge j) (ht.left j).2.2.2 (ht.right j).2.2.2
    (miss (ht.right j).2.1 hr (hm' i j hij) ha) (miss (ht.left j).2.1 hr (hn' i j hij) hb')
    (hm j).1 (hn j).1 ha' hb''

end SixVertexEH.Cut
end
end

-- Source CExtract.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}


def Yield [Fintype V] (G : SimpleGraph V) (A B : Finset V) (L q : ℝ) :=
  (SparsePart Gᶜ A (q^3) (q^L) ∨ SparsePart Gᶜ B (q^3) (q^L)) ∨ Found G A B L q

theorem rectStep [Fintype V] (ha : 0 < sz A) (hb : 0 < sz B)
    (hg : Avoids G domino) (h : Three G A B) (hs : Disjoint A B) (L : ℝ) :
    Round G A B (1/4) (fun _ _ q => Yield G A B L q) := by
  intro X hx Y hy q hq hu he
  by_cases hm : SparsePart Gᶜ A (q^3) (q^L) ∨ SparsePart Gᶜ B (q^3) (q^L)
  · exact ⟨X,by rfl,Y,by rfl,by rw [sub_self]; positivity,by rw [sub_self]; positivity,
      Or.inl (Or.inl hm)⟩
  obtain ⟨U,hU,W,hW,hl,hk,hf,hg'⟩ := clip ha hb hq he.le
  let k := ⌈q^(-(1:ℝ)/32)⌉₊
  have hc := kCost (k:=k) hq hu rfl
  rcases select ha hb hq hu h (not_or.mp hm).1 (not_or.mp hm).2 k
    (hU.trans hx) (hW.trans hy) hf hg' with ⟨P,Q,ht⟩|⟨C,hC,D,hD,hl',hk',he'⟩
  · refine ⟨X,by rfl,Y,by rfl,by rw [sub_self]; positivity,by rw [sub_self]; positivity,
      Or.inl (Or.inr ?_)⟩
    exact assemble hq hu rfl hg h hs (hU.trans hx) (hW.trans hy) ht
  refine ⟨C,hC.trans hU,D,hD.trans hW,?_,?_,Or.inr he'⟩
  · linarith only [hl,hl',mul_le_mul_of_nonneg_right hc ha.le]
  linarith only [hk,hk',mul_le_mul_of_nonneg_right hc hb.le]

/-- Use one threshold for all x, as needed in Theorem 13.4. -/
theorem extract [Fintype V] (L : ℝ) (hp : p ≤ cap) (hx : 0 < x) (hg : Avoids G domino)
    (hd : Distinguishes G A B u v) (hv : ¬ G.Adj u v) (he : (cross G A B:ℝ) ≤ p*sz A*sz B) :
    TrimCut G A B (2*p^(1/4:ℝ)) x ∨ ∃ q, x/4 ≤ q ∧ q ≤ p ∧ Yield G A B L q := by
  have ha := Count.pos hd.1
  have hb := Count.pos hd.2.1
  obtain ⟨X,Y,ht,h⟩ := descent (fun _ _ q => Yield G A B L q) ha hb hp hx (by norm_num)
    he (rectStep ha hb hg (three hg hd hv) hd.2.2.1 L)
  exact h.imp_left fun h => ⟨X,Y,ht,h⟩

end SixVertexEH.Cut
namespace SixVertexEH

/-- Lemma 13.2. The distinguishing vertices are nonadjacent in G.
The printed order fixes L and x before choosing the small threshold for q₀. -/
theorem lem_13_2 (L : ℝ) (x : ℝ)
    (hyp : 10 ≤ L ∧
      0 < x ∧
      x < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ c →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B u v,
    Distinguishes G A B u v → ¬ G.Adj u v → (cross G A B : ℝ) ≤ q₀ * sz A * sz B →
    TrimCut G A B (2 * q₀ ^ ((1 : ℝ) / 4)) x ∨
    (∃ q : ℝ, x / 4 ≤ q ∧ q ≤ q₀ ∧ (SparsePart Gᶜ A (q ^ 3) (q ^ L) ∨
      SparsePart Gᶜ B (q ^ 3) (q ^ L))) ∨
    ∃ q : ℝ, x / 4 ≤ q ∧ q ≤ q₀ ∧
      (let k := ⌈q ^ (-(1 : ℝ) / 32)⌉₊
       ∃ X Y : Fin k → Finset (Fin n), Blocks A X (q ^ (L + 5) * sz A) ∧
        Blocks B Y (q ^ (L + 5) * sz B) ∧ Paired G X Y (q ^ ((1 : ℝ) / 20)) ∧
        OffDiagonal G X Y ∧ OneUniform G X Y) := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro p _ hp n G hg A B u v hd hv he
  rcases Cut.extract L hp hyp.2.1 hg hd hv he with ht|⟨q,hq,hp',ha|hb⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨q,hq,hp',ha⟩)
  exact Or.inr (Or.inr ⟨q,hq,hp',hb⟩)

end SixVertexEH
end
end

-- Source TPowers.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


/-- Lower threshold for the floor choices in Theorem 13.4. -/
theorem cutoff (d : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ cap ∧
    ∀ q : ℝ, 0 < q → q ≤ c → (d:ℝ) + 2 ≤ q^(-(1:ℝ)/100000) := by
  let u := (d:ℝ)+2
  have h : 0 < u := by unfold u; positivity
  refine ⟨min cap (u^(-(100000:ℝ))),lt_min capPos (by positivity),min_le_left _ _,?_⟩
  intro q hq hu
  have hm := Real.rpow_le_rpow_of_nonpos hq (hu.trans (min_le_right _ _))
    (by norm_num : -(1:ℝ)/100000 ≤ 0)
  rw [← Real.rpow_mul h.le, show -(100000:ℝ)*(-1/100000) = 1 by norm_num,Real.rpow_one] at hm
  exact hm

theorem floorBounds {d : ℕ} (hq : 0 < q) (hu : q ≤ cap)
    (ht : (d:ℝ) + 2 ≤ q^(-(1:ℝ)/100000)) (hl : 1/50000 ≤ r) :
    let t := ⌊q^(-r)⌋₊
    d ≤ t ∧ q^(-(1:ℝ)/100000) ≤ (t:ℝ) ∧ (t:ℝ) ≤ q^(-r) := by
  intro t
  have h₀ : 2 ≤ q^(-(1:ℝ)/100000) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have h₁ : q^(-(1:ℝ)/100000)*q^(-(1:ℝ)/100000) ≤ q^(-r) := by
    rw [← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num)) (by linarith)
  have h₂ : q^(-(1:ℝ)/100000) ≤ (t:ℝ) := by
    have ht' : q^(-r) < (t:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith only [h₀,h₁,ht']
  have hd : (d:ℝ) ≤ (t:ℝ) := by linarith only [ht,h₂]
  exact ⟨by exact_mod_cast hd,h₂,Nat.floor_le (by positivity)⟩

theorem reciprocal {t : ℝ} (hq : 0 < q) (hu : q ≤ cap) (ht : 0 < t)
    (ht' : t ≤ q^(-r)) (hk : r * k ≤ x) : q^x ≤ 1/t^k := by
  have hm := pow_le_pow_left₀ ht.le ht' k
  rw [← Real.rpow_mul_natCast hq.le] at hm
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hm)
  rw [one_div,← Real.rpow_neg hq.le]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num)) (by linarith)

theorem lengthBound {t : ℝ} (hq : 0 < q) (hu : q ≤ cap)
    (ht : q^(-(1:ℝ)/100000) ≤ t) (hr : 1/10^7 ≤ r) :
    q^(-(1:ℝ)/10^13) ≤ t^r := by
  apply le_trans _ (Real.rpow_le_rpow (by positivity) ht (by linarith : 0 ≤ r))
  rw [← Real.rpow_mul hq.le]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num)) (by linarith)

theorem pairWidth (hq : 0 < q) (hu : q ≤ cap) (hl : 10 ≤ L) :
    q^(312*L) ≤ (q^L)^310 * q^(L+5) := by
  rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq]
  exact Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num))
    (by push_cast; linarith)

end SixVertexEH.Cut
end
end

-- Source TPrize.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


def Prize (G : SimpleGraph V) (A B : Finset V) (L : ℕ) (q : ℝ) :=
  ∃ S, (S = A ∨ S = B) ∧
    (ErrorIn G S (q ^ (-(1 : ℝ) / 10 ^ 13)) (q ^ (312 * L)) (q ^ L) ∨
      SparsePart Gᶜ S (q ^ (312 * L)) (q ^ L))

theorem toError {w z : ℝ} (hp : Blocks A P (r * sz A))
    (h : ErrorSub G P l x z) (hx : 0 ≤ x) (hw : w ≤ x*r) : ErrorIn G A l w z := by
  obtain ⟨t,ht,ι,U,hu,he⟩ := h
  refine ⟨t,ht,U,⟨?_,fun i j hij => (hp.2 (ι.injective.ne hij)).mono (hu i).1 (hu j).1⟩,he⟩
  intro i
  refine ⟨(hu i).1.trans (hp.1 _).1,(hu i).2.1,?_⟩
  exact (mul_le_mul_of_nonneg_right hw (Count.nn _)).trans
    ((mul_assoc x r _).le.trans ((mul_le_mul_of_nonneg_left (hp.1 _).2.2 hx).trans (hu i).2.2))

theorem receive {L : ℕ} (hq : 0 < q) (hu : q ≤ cap) (hl : 10 ≤ L)
    (hp : Blocks A P (q^((L:ℝ)+5)*sz A)) (ht : Blocks B Q (q^((L:ℝ)+5)*sz B))
    (h : Dom.Outcome G P Q (q^(-(1:ℝ)/10^13)) ((q^L)^310) (q^L)) : Prize G A B L q := by
  have h₀ : 0 ≤ (q^L)^310 := by positivity
  have hs : q^(312*L) ≤ (q^L)^310 * q^((L:ℝ)+5) := by
    have h := pairWidth hq hu (show (10:ℝ) ≤ L by exact_mod_cast hl)
    rw [Real.rpow_natCast,← Nat.cast_ofNat (n:=312),← Nat.cast_mul,Real.rpow_natCast] at h
    exact h
  rcases h with ⟨C,hc,he⟩|⟨i,hi|hi⟩
  · rcases hc with rfl|rfl
    · exact ⟨A,Or.inl rfl,Or.inl (toError hp he h₀ hs)⟩
    exact ⟨B,Or.inr rfl,Or.inl (toError ht he h₀ hs)⟩
  · exact ⟨A,Or.inl rfl,Or.inr (Dom.liftSparse (hp.1 i).1 (hp.1 i).2.2 hi h₀ hs le_rfl)⟩
  exact ⟨B,Or.inr rfl,Or.inr (Dom.liftSparse (ht.1 i).1 (ht.1 i).2.2 hi h₀ hs le_rfl)⟩

theorem shortSparse {L : ℕ} (hq : 0 < q) (hu : q ≤ cap) (hl : 10 ≤ L)
    (h : SparsePart Gᶜ A (q^3) (q^(L:ℝ)) ∨ SparsePart Gᶜ B (q^3) (q^(L:ℝ))) :
    Prize G A B L q := by
  rw [Real.rpow_natCast] at h
  have hs : q^(312*L) ≤ q^3 :=
    pow_le_pow_of_le_one hq.le ((hu.trans capSmall).trans (by norm_num)) (by omega)
  rcases h with ⟨S,hS,hw,h⟩|⟨S,hS,hw,h⟩
  · exact ⟨A,Or.inl rfl,Or.inr ⟨S,hS,(mul_le_mul_of_nonneg_right hs (Count.nn _)).trans hw,h⟩⟩
  exact ⟨B,Or.inr rfl,Or.inr ⟨S,hS,(mul_le_mul_of_nonneg_right hs (Count.nn _)).trans hw,h⟩⟩

end SixVertexEH.Cut
end
end

-- Source TAbsent.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cut
variable {V : Type} {G : SimpleGraph V} {A B C D X Y Z : Finset V}
  {u v a b c d e f : V} {x y p q L : ℝ} {k n : ℕ}

variable {P Q M N : Fin k → Finset V} {i j : Fin k} {m l r : ℝ}


theorem absent {L : ℕ} (hl : 10 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ c ≤ cap ∧ ∀ q : ℝ, 0 < q → q ≤ c →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G domino → ∀ A B,
        Yield G A B L q → Prize G A B L q := by
  obtain ⟨d,hd⟩ := thm_12_9
  obtain ⟨c,hc,hc',hd'⟩ := cutoff d
  refine ⟨c,hc,hc',?_⟩
  intro q hq hcq n G hg A B hh
  have hu := hcq.trans hc'
  rcases hh with hs|hs
  · exact shortSparse hq hu hl hs
  let k := ⌈q ^ (-(1 : ℝ) / 32)⌉₊
  obtain ⟨P,Q,hp,ht,h,ho,hw⟩ := hs
  let t := ⌊q^(-(1/50000:ℝ))⌋₊
  obtain ⟨htd,htl,htu⟩ := floorBounds hq hu (hd' q hq hcq) (le_refl (1/50000:ℝ))
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) htl
  have ht' : t ≤ k := by
    have h₁ : q^(-(1/50000:ℝ)) ≤ q^(-(1:ℝ)/32) :=
      Real.rpow_le_rpow_of_exponent_ge hq ((hu.trans capSmall).trans (by norm_num)) (by norm_num)
    have h₂ : (t:ℝ) ≤ k := htu.trans (h₁.trans (Nat.le_ceil _))
    exact_mod_cast h₂
  let ι := Fin.castLEEmb ht'
  have h₁ : OffDiagonal G (P ∘ ι) (Q ∘ ι) := fun i j hij => ho _ _ (ι.injective.ne hij)
  have h₂ : OneUniform G (P ∘ ι) (Q ∘ ι) := fun i j hij => hw _ _ (ι.injective.ne hij)
  have hx : q^(1/20:ℝ) ≤ 1/(t:ℝ)^2000 :=
    reciprocal hq hu ht₀ htu (by norm_num)
  have hz : q^L ≤ 1/(t:ℝ)^500 := by
    rw [← Real.rpow_natCast]
    apply reciprocal hq hu ht₀ htu
    have : (10:ℝ) ≤ L := by exact_mod_cast hl
    push_cast
    linarith
  have hf := hd t htd n G hg _ _ _ (Dom.restrictPaired h ι) h₁ h₂ hx (q^L) (by positivity) hz
  exact receive hq hu hl hp ht (Dom.restrictOutcome (ι:=ι)
    (lengthBound hq hu htl (le_refl (1/10^7:ℝ))) hf)

end SixVertexEH.Cut
end
end
