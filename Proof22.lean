import Proof21

-- Source AGroup.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


def Large (J : SimpleGraph V) (P X : Finset V) (m : ℝ) :=
  ∃ Y ⊆ X, m ≤ sz Y ∧ ∀ x ∈ Y, ∀ y ∈ Y, trace J x P = trace J y P

theorem grow (h : Large J P X m) (hs : X ⊆ Y) : Large J P Y m := by
  obtain ⟨T,ht,hm,hh⟩ := h
  exact ⟨T,ht.trans hs,hm,hh⟩

theorem chunk (hm : 0 < m) (hx : m ≤ sz X) (hn : ¬ Large J P X m) :
    ∃ Y ⊆ X, m ≤ sz Y ∧ sz Y ≤ 2*m ∧
      ∀ x ∈ Y, ∀ y ∈ X \ Y, trace J x P ≠ trace J y P := by
  let sat := fun Y : Finset V => ∀ x ∈ Y, ∀ y ∈ X, trace J x P = trace J y P → y ∈ Y
  let F := X.powerset.filter (fun Y => m ≤ sz Y ∧ sat Y)
  have hX : X ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hx,
    fun _ _ _ h _ => h⟩
  obtain ⟨Y,hy,hmin⟩ := Finset.exists_min_image F sz ⟨X,hX⟩
  obtain ⟨hs,hy,hf⟩ := Finset.mem_filter.mp hy
  have ht := Finset.mem_powerset.mp hs
  refine ⟨Y,ht,hy,?_,?_⟩
  · obtain ⟨a,ha⟩ := Count.nonempty (hm.trans_le hy)
    let Z := Y.filter (fun b => trace J b P = trace J a P)
    have hz : Z ⊆ Y := Finset.filter_subset _ _
    have hl : sz Z < m := lt_of_not_ge fun h =>
      hn ⟨Z,hz.trans ht,h,fun _ hu _ hv => (Finset.mem_filter.mp hu).2.trans
        (Finset.mem_filter.mp hv).2.symm⟩
    have hp : 0 < sz Z := Count.pos ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    by_contra! hh
    have hu : Y \ Z ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans ht),
        by rw [Count.sub hz]; linarith only [hl,hh],?_⟩
      intro b hb c hc he
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
      exact Finset.mem_sdiff.mpr ⟨hf b hb c hc he,fun h => hn
        (Finset.mem_filter.mpr ⟨hb,he.trans (Finset.mem_filter.mp h).2⟩)⟩
    have h := hmin _ hu
    rw [Count.sub hz] at h
    linarith only [h,hp]
  intro a ha b hb he
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
  exact hn (hf a ha b hb he)

theorem group (J : SimpleGraph V) (P : Finset V) (hm : 0 < m)
    (k : ℕ) (hx : 2*k*m ≤ sz X) (hn : ¬ Large J P X m) :
    ∃ F : Fin k → Finset V, Blocks X F m ∧ ∀ i j, i ≠ j →
      ∀ a ∈ F i, ∀ b ∈ F j, trace J a P ≠ trace J b P := by
  induction k generalizing X with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hx
    obtain ⟨Y,hy,hl,hu,hf⟩ := chunk hm (by
      linarith only [hx,hm,show 0 ≤ (k:ℝ)*m by positivity]) hn
    have hs : X \ Y ⊆ X := Finset.sdiff_subset
    obtain ⟨F,hF,he⟩ := ih (X:=X \ Y) (by rw [Count.sub hy];linarith only [hx,hu])
      (fun h => hn (grow h hs))
    let G : Fin (k+1) → Finset V := Fin.cons Y F
    have h₀ : G 0 = Y := rfl
    have h₁ (i : Fin k) : G i.succ = F i := by simp [G]
    have hD (i) : Disjoint Y (F i) := Finset.disjoint_left.mpr
      fun _ ha hb => (Finset.mem_sdiff.mp ((hF.1 i).1 hb)).2 ha
    refine ⟨G,⟨?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hy,Count.nonempty (hm.trans_le hl),hl⟩
      | succ i => rw [h₁]; exact ⟨(hF.1 i).1.trans hs,(hF.1 i).2⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
      · exact (hij rfl).elim
      · exact hD _
      · exact (hD _).symm
      exact hF.2 (fun h => hij (congrArg Fin.succ h))
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h₀,h₁]
    · exact (hij rfl).elim
    · exact fun a ha b hb => hf a ha b ((hF.1 _).1 hb)
    · exact fun a ha b hb => (hf b hb a ((hF.1 _).1 ha)).symm
    exact he _ _ (fun h => hij (congrArg Fin.succ h))

end SixVertexEH.Profile
end
end

-- Source AEqual.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


/-- Only the probes in E can separate two columns still in X. -/
def Focus (J : SimpleGraph V) (P X E : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ p ∈ P, J.Adj p x → ¬J.Adj p y → p ∈ E

theorem focusSub (h : Focus J P X E) (hs : Y ⊆ X) : Focus J P Y E :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem equalCost (h : Rules J P W m ε) (hε : 0 ≤ ε) (he : E ⊆ P)
    (hx : X ⊆ W) (hy : Y ⊆ W)
    (hf : ∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ P, J.Adj p x → ¬J.Adj p y → p ∈ E)
    (hg : ∀ y ∈ Y, ∀ x ∈ X, ∀ p ∈ P, J.Adj p y → ¬J.Adj p x → p ∈ E)
    (ht : ∀ p ∈ E, ∀ r ∈ E, (bothSet J p r W).Nonempty)
    (ha : ∀ p ∈ E, ∀ r ∈ E, ∀ x ∈ X, ∀ y ∈ Y,
      J.Adj p x → ¬J.Adj p y → J.Adj r y → ¬J.Adj r x → J.Adj p r)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, (trace J x P).card = (trace J y P).card)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, trace J x P ≠ trace J y P) :
    (cross J X Y:ℝ) ≤ sz E^2*ε := by
  let F := fun p r => if J.Adj p r then edges J (onlySet J p r W) (onlySet J r p W) else ∅
  have h₁ (p) (hp : p ∈ E) (r) (hr : r ∈ E) : sz (F p r) ≤ ε := by
    unfold F
    split
    next he' => exact h.edge _ (he hp) _ (he hr) he' (ht _ hp _ hr)
    simpa [sz] using hε
  have h₂ : edges J X Y ⊆ (E ×ˢ E).biUnion (fun e => F e.1 e.2) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hz''⟩ := Finset.mem_product.mp hz
    obtain ⟨p,hp,hp₁,hp₂⟩ := Rows.equalSize (hr _ hz _ hz'') (hn _ hz _ hz'')
    obtain ⟨r,hr,hr₁,hr₂⟩ := Rows.equalSize (hr _ hz _ hz'').symm (hn _ hz _ hz'').symm
    have hp' := hf _ hz _ hz'' p hp hp₁ hp₂
    have hr' := hg _ hz'' _ hz r hr hr₁ hr₂
    have hpr := ha p hp' r hr' _ hz _ hz'' hp₁ hp₂ hr₁ hr₂
    have hf' : z ∈ F p r := by
      unfold F
      rw [ite_eq_left hpr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨inOnly (hx hz) hp₁ hr₂,inOnly (hy hz'') hr₁ hp₂⟩,hz'⟩
    exact Finset.mem_biUnion.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp',hr'⟩,hf'⟩
  have h₃ := Finset.card_biUnion_le (s:=E ×ˢ E) (t:=fun e => F e.1 e.2)
  have h₄ : (cross J X Y:ℝ) ≤ ∑ e ∈ E ×ˢ E, sz (F e.1 e.2) := by
    unfold sz
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Finset.card_le_card h₂).trans h₃)
  apply h₄.trans
  apply (Finset.sum_le_sum (fun e he => h₁ _ (Finset.mem_product.mp he).1
    _ (Finset.mem_product.mp he).2)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
  simp [sz,sq]

end SixVertexEH.Profile
end
end

-- Source ARank.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem rank (J : SimpleGraph V) (P : Finset V) (hx : X.Nonempty) :
    ∃ Y ⊆ X, sz X ≤ (sz P+1)*sz Y ∧
      ∀ x ∈ Y, ∀ y ∈ Y, (trace J x P).card = (trace J y P).card := by
  have h (x) (_ : x ∈ X) : (trace J x P).card ∈ Finset.range (P.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Count.traceSub ..)))
  obtain ⟨Y,hy,hc,hh⟩ := FHouse.largest (fun x => (trace J x P).card)
    (Finset.range (P.card+1)) hx h (Finset.card_range _).le
  exact ⟨Y,hy,by unfold sz; exact_mod_cast hc,hh⟩

set_option maxHeartbeats 500000 in
theorem rankFinish (h : Rules J P W m ε) (he : E ⊆ P) (hε : 0 ≤ ε)
    (hw : W ⊆ B) (hx : X ⊆ W) (hf : Focus J P X E)
    (ht : ∀ p ∈ E, ∀ r ∈ E, (bothSet J p r W).Nonempty)
    (ha : ∀ p ∈ E, ∀ r ∈ E, ∀ x ∈ X, ∀ y ∈ X,
      J.Adj p x → ¬J.Adj p y → J.Adj r y → ¬J.Adj r x → J.Adj p r)
    (hs : (sz P+1)*(2*k*θ) ≤ sz X) (hk : 0 < k) (hθ : 0 < θ)
    (hρ : 0 ≤ ρ) (hb : sz E^2*ε ≤ ρ*θ*θ) (hn : ¬ ThinIn J B k θ ρ) : Large J P X θ := by
  have hp := Count.nn P
  have hx' := Count.nonempty (lt_of_lt_of_le (by positivity) hs)
  obtain ⟨Y,hy,hl,hr⟩ := rank J P hx'
  have h₀ := le_of_mul_le_mul_left (hs.trans hl) (by positivity : 0 < sz P+1)
  by_contra hh
  obtain ⟨F,hF,hd⟩ := group J P hθ k h₀ (fun h => hh (grow h hy))
  have hu (i) := (hF.1 i).1.trans hy
  have hv (i) := (hu i).trans hx
  apply hn
  refine ⟨F,⟨fun i => ⟨(hv i).trans hw,(hF.1 i).2⟩,hF.2⟩,?_⟩
  intro i j hij
  have h₁ := equalCost h hε he (hv i) (hv j)
    (fun _ hi _ hj => hf _ (hu i hi) _ (hu j hj))
    (fun _ hj _ hi => hf _ (hu j hj) _ (hu i hi))
    ht (fun p hp r hr _ hi _ hj => ha p hp r hr _ (hu i hi) _ (hu j hj))
    (fun _ hi _ hj => hr _ ((hF.1 i).1 hi) _ ((hF.1 j).1 hj)) (hd i j hij)
  rw [Count.densityIff (Count.pos (hF.1 i).2.1) (Count.pos (hF.1 j).2.1)]
  exact (h₁.trans hb).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hF.1 i).2.2 hρ)
    (hF.1 j).2.2 hθ.le (mul_nonneg hρ (Count.nn _)))

end SixVertexEH.Profile
end
end

-- Source AMinor.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem eraseBound (X D : Finset V) : sz X - sz (X \ D) ≤ sz D := by
  have h : X ⊆ (X \ D) ∪ D := by
    intro a ha
    by_cases he : a ∈ D
    · exact Finset.mem_union_right _ he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,he⟩)
  linarith only [(Count.mono h).trans (Count.unionBound ..)]

theorem reduce (hf : Focus J P X E) (ht : 0 < θ)
    (h : ∀ p ∈ E, splits J X θ p → p ∈ K) :
    ∃ Y ⊆ X, sz X - sz Y ≤ sz E*θ ∧ Focus J P Y K := by
  let F := fun p => if p ∈ K then ∅ else
    if sz (trace J p X) < θ then trace J p X else X \ trace J p X
  have h₁ (p) (hp : p ∈ E) : sz (F p) ≤ θ := by
    by_cases h' : p ∈ K
    · simpa [F,h',sz] using ht.le
    unfold F
    rw [ite_eq_right h']
    split
    next he => exact he.le
    next he => exact le_of_not_gt fun h₀ => h' (h p hp ⟨le_of_not_gt he,h₀.le⟩)
  let D := E.biUnion F
  refine ⟨X \ D,Finset.sdiff_subset,(eraseBound X D).trans
    ((Count.biBound ..).trans ((Finset.sum_le_sum h₁).trans_eq (by simp [sz]))),?_⟩
  intro x hx y hy p hp hx' hy'
  obtain ⟨hx,hxD⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyD⟩ := Finset.mem_sdiff.mp hy
  have hp' := hf x hx y hy p hp hx' hy'
  by_contra hn
  by_cases hl : sz (trace J p X) < θ
  · have hh : x ∈ F p := by
      rw [show F p = trace J p X by simp [F,hn,hl]]
      exact Finset.mem_filter.mpr ⟨hx,hx'⟩
    exact hxD (Finset.mem_biUnion.mpr ⟨p,hp',hh⟩)
  have hh : y ∈ F p := by
    rw [show F p = X \ trace J p X by simp [F,hn,hl]]
    exact Finset.mem_sdiff.mpr ⟨hy,fun h => hy' (Finset.mem_filter.mp h).2⟩
  exact hyD (Finset.mem_biUnion.mpr ⟨p,hp',hh⟩)

theorem single (hf : Focus J P X ∅) (hl : m ≤ sz X) : Large J P X m := by
  refine ⟨X,Finset.Subset.refl _,hl,?_⟩
  intro a ha b hb
  apply Net.traceEq
  intro p hp
  exact ⟨fun h => Classical.byContradiction fun hn => Finset.notMem_empty p
      (hf a ha b hb p hp h hn),
    fun h => Classical.byContradiction fun hn => Finset.notMem_empty p
      (hf b hb a ha p hp h hn)⟩

theorem clearSupports (hf : Focus J P L E) (hd : 0 < δ)
    (h : ∀ p ∈ E, sz (trace J p L) < δ) (hm : m+sz E*δ ≤ sz L) :
    Large J P L m := by
  obtain ⟨Y,hy,hw,hf'⟩ := reduce (K:=∅) hf hd (fun p hp h' => ((h p hp).not_ge h'.1).elim)
  exact grow (single hf' (by linarith only [hm,hw])) hy

end SixVertexEH.Profile
end
end

-- Source ATidy.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


def Opposite (J : SimpleGraph V) (E X : Finset V) :=
  ∀ p ∈ E, ∀ r ∈ E, ∀ x ∈ X, ∀ y ∈ X, J.Adj p x → ¬J.Adj p y → J.Adj r y → ¬J.Adj r x → J.Adj p r

theorem orient (ht : 0 < θ) (h : ∀ p ∈ E, ∀ r ∈ E, p ≠ r → ¬J.Adj p r →
    sz (onlySet J p r X) < θ ∨ sz (onlySet J r p X) < θ) :
    ∃ Y ⊆ X, sz X - sz Y ≤ sz E^2 * θ ∧ Opposite J E Y := by
  let F := fun p r => if sz (onlySet J p r X) < θ then onlySet J p r X else ∅
  let K := (E ×ˢ E).biUnion (fun e => F e.1 e.2)
  have h₁ (p) (_ : p ∈ E) (r) (_ : r ∈ E) : sz (F p r) ≤ θ := by
    unfold F
    split
    · exact le_of_lt (by assumption)
    simpa [sz] using ht.le
  have h₂ (p) (hp : p ∈ E) (r) (hr : r ∈ E) (x) (hx : x ∈ X \ K)
      (hpx : J.Adj p x) (hrx : ¬J.Adj r x) : θ ≤ sz (onlySet J p r X) := by
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    by_contra! hs
    have hx' : x ∈ F p r := by
      rw [show F p r = onlySet J p r X by simp [F,hs]]
      exact inOnly hx hpx hrx
    exact hn (Finset.mem_biUnion.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,hx'⟩)
  refine ⟨X \ K,Finset.sdiff_subset,(eraseBound X K).trans (pairUnion F E h₁),?_⟩
  intro p hp r hr x hx y hy hpx hpy hry hrx
  by_contra hn
  have hpr : p ≠ r := fun e => hrx (e ▸ hpx)
  exact (h p hp r hr hpr hn).elim (h₂ p hp r hr x hx hpx hrx).not_gt
    (h₂ r hr p hp y hy hry hpy).not_gt

theorem pruneDirections (h : Rules J P W m ε) (hb : b ∈ P) (hg : G ⊆ W)
    (hd : D ⊆ trace J b G) (hf : Boundary J G K D b δ s)
    (hs : 0 < s) (hδ : δ ≤ θ) (ht : 0 < θ) (hk : K ⊆ P) (he : E ⊆ K)
    (hact : ∀ r ∈ E, splits J D θ r) (hadj : ∀ r ∈ E, J.Adj b r)
    (hT : T ⊆ W) (htb : Full J b T) (hfull : ∀ r ∈ E, Full J r T)
    (hγ : γ ≤ sz T) (hγ' : 0 < γ) (hgap : 2*ε*m < (s*θ-2*ε)*γ) :
    ∃ Y ⊆ D, sz D - sz Y ≤ sz E^2*θ ∧ Opposite J E Y := by
  apply orient ht
  intro r hr u hu hru hn
  rcases h.absent r (hk (he hr)) u (hk (he hu)) hru hn with h₁|h₂
  · exact Or.inl (direction h hb (hk (he hu)) (hadj u hu) hg hd hf (he hr) hs hδ
      (hact u hu).1 hT htb (hfull r hr) (hfull u hu) hγ hγ' h₁ hgap)
  rw [show bothSet J r u W = bothSet J u r W from Finset.inter_comm ..] at h₂
  exact Or.inr (direction h hb (hk (he hr)) (hadj r hr) hg hd hf (he hu) hs hδ
    (hact r hr).1 hT htb (hfull u hu) (hfull r hr) hγ hγ' h₂ hgap)

end SixVertexEH.Profile
end
end

-- Source ANum.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem coefficient (hq : 0 < q) (hu : q ≤ Cut.cap) (hp : sz P ≤ q^(-(1:ℝ)/100))
    (he : E ⊆ P) :
    2*(cutLength q 1000:ℝ)*(sz E+1)*q ≤ 1/8 ∧ sz E^2*q ≤ 1/8 ∧ sz E*q ≤ 1/8 := by
  have h₁ : q ≤ 1 := (hu.trans Cut.capSmall).trans (by norm_num)
  let z := q^(-(1/4:ℝ))
  have hz : 1 ≤ z := by
    simpa [z] using Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num : -(1/4:ℝ) ≤ 0)
  have hz' : 0 < z := by linarith
  have hs : sz E ≤ z := ((Count.mono he).trans hp).trans
    (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num))
  have ht : (cutLength q 1000:ℝ) ≤ 2*z := by
    have h : (cutLength q 1000:ℝ) ≤ 2*q^(-(1/1000:ℝ)) := by
      rw [cutLength,neg_div]
      exact cutUpper hq hu (by norm_num)
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq h₁
      (by norm_num)) (by norm_num))
  have hl : z^2*q ≤ 1/1000000 := by
    unfold z
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_add_one (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num :
      (1:ℝ)/16 ≤ -(1/4)*↑(2:ℕ)+1)).trans (Low.rootSmall hq hu)
  have hn := Count.nn E
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul ht
    (show sz E+1 ≤ 2*z by linarith) (by positivity) (by positivity)) hq.le
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hs 2) hq.le
  have hy := mul_le_mul_of_nonneg_right (hs.trans (le_self_pow₀ hz (by decide : (2:ℕ) ≠ 0))) hq.le
  exact ⟨by linarith only [hw,hl],by linarith only [hd,hl],by linarith only [hy,hl]⟩

theorem cost (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hδ : 0 ≤ δ) (h : δ*q ≤ 1/8) (hn : k < n) :
    δ * q^n * m ≤ q^k * m/8 := by
  have h₁ := (hu.trans Cut.capSmall).trans (by norm_num : (1:ℝ)/16 ≤ 1)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le h₁
    (show k+1 ≤ n from hn)) hδ
  rw [pow_succ] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h (pow_nonneg hq.le k)
  exact mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃] : δ*q^n ≤ q^k/8) hm.le |>.trans_eq
    (by ring)

theorem dim (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m) (hn : n < k) :
    q^k*m ≤ q^n*m/16 := by
  linarith only [mul_le_mul_of_nonneg_right (smaller hq hu hn) hm.le]

theorem strictDim (hq : 0 < q) (hu : q ≤ Cut.cap) (hn : n < k) : q^k < q^n := by
  linarith only [smaller hq hu hn,show 0 < q^n by positivity]

end SixVertexEH.Profile
end
end

-- Source AGaps.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem commonBudget (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hp : sz P ≤ q^(-(1:ℝ)/100)) (he : E ⊆ P) :
    q^526*m*m + sz E*(q^2000*m^2 + 2*(q^2000*m^2)*m/(q^315*m)) ≤
      (q^500*m)*(q^25*m) := by
  have hc := (coefficient hq hu hp he).2.2
  have h₁ := cost hq hu (show 0 < m^2 by positivity) (Count.nn E) hc (by decide : 525 < 2000)
  have h₂ := cost hq hu (show 0 < m^2 by positivity) (Count.nn E) hc (by decide : 525 < 1685)
  have h₃ := dim hq hu (show 0 < m^2 by positivity) (by decide : 525 < 526)
  rw [show 2*(q^2000*m^2)*m/(q^315*m) = 2*q^1685*m^2 by field_simp]
  linarith only [h₁,h₂,h₃,show 0 < q^525*m^2 by positivity]

theorem directionGap (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m) :
    2*(q^2000*m^2)*m < (q^300*m*(q^15*m)-2*(q^2000*m^2))*(q^526*m) := by
  have h₁ := dim hq hu (show 0 < m^3 by positivity) (by decide : 841 < 2000)
  have h₂ := dim hq hu (show 0 < m^3 by positivity) (by decide : 841 < 2526)
  linarith only [h₁,h₂,show 0 < q^841*m^3 by positivity]

theorem edgeGap (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m) :
    q^2000*m^2 < q^500*m*(q^25*m) ∧ q^2000*m^2 < q^300*m*(q^15*m) := by
  constructor
  · linarith only [mul_lt_mul_of_pos_right (strictDim hq hu (by decide : 525 < 2000))
      (show 0 < m^2 by positivity)]
  linarith only [mul_lt_mul_of_pos_right (strictDim hq hu (by decide : 315 < 2000))
    (show 0 < m^2 by positivity)]

theorem rankBudget (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hp : sz P ≤ q^(-(1:ℝ)/100)) (hk : K ⊆ P) (he : E ⊆ K) :
    (sz P+1)*(2*cutLength q 1000*(q^10*m)) + sz K*(q^15*m) + sz E^2*(q^15*m) ≤ q^8*m ∧
      sz E^2*(q^2000*m^2) ≤ q^100*(q^10*m)*(q^10*m) := by
  have h₁ := (coefficient hq hu hp (Finset.Subset.refl _)).1
  have h₂ := (coefficient hq hu hp hk).2.2
  have h₃ := (coefficient hq hu hp (he.trans hk)).2.1
  have hn := Count.nn P
  have h₄ := cost hq hu hm (by positivity) h₁ (by decide : 8 < 10)
  have h₅ := cost hq hu hm (Count.nn K) h₂ (by decide : 8 < 15)
  have h₆ := cost hq hu hm (sq_nonneg _) h₃ (by decide : 8 < 15)
  have h₇ := cost hq hu (show 0 < m^2 by positivity) (sq_nonneg _) h₃ (by decide : 120 < 2000)
  exact ⟨by linarith only [h₄,h₅,h₆,show 0 < q^8*m by positivity],
    by linarith only [h₇,show 0 < q^120*m^2 by positivity]⟩

end SixVertexEH.Profile
end
end

-- Source AActive.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem finishActive (h : Rules J P W m (q^2000*m^2)) (hw : W ⊆ B)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hp : sz P ≤ q^(-(1:ℝ)/100)) (hn : ¬ ThinIn J B (cutLength q 1000) (q^50*m) (q^100))
    (hk : K ⊆ P) (hb : b ∈ K) (hg : G ⊆ W) (hd : D ⊆ trace J b G)
    (hd' : q^8*m < sz D) (hf : Boundary J G K D b (q^19*m) (q^300*m))
    (hfoc : Focus J P D K) (he : E ⊆ K)
    (hact : ∀ r ∈ E, splits J D (q^15*m) r)
    (hcover : ∀ r ∈ K, splits J D (q^15*m) r → r ∈ E)
    (hadj : ∀ r ∈ E, J.Adj b r) (ht : T ⊆ W) (htb : Full J b T)
    (htf : ∀ r ∈ E, Full J r T) (htw : q^526*m ≤ sz T) : Large J P D (q^10*m) := by
  have hδ := mul_le_mul_of_nonneg_right (strictDim hq hu (by decide : 15 < 19)).le hm.le
  have hθ : 0 < q^15*m := by positivity
  obtain ⟨U,hu',hs,hf'⟩ := reduce hfoc hθ hcover
  obtain ⟨Y,hy,hy',ho⟩ := pruneDirections h (hk hb) hg hd hf (by positivity) hδ hθ hk he
    hact hadj ht htb htf htw (by positivity) (directionGap hq hu hm)
  have hx : U ∩ Y ⊆ D := (Finset.inter_subset_left.trans hu')
  obtain ⟨hw',hc⟩ := rankBudget hq hu hm hp hk he
  have hs' : (sz P+1)*(2*cutLength q 1000*(q^10*m)) ≤ sz (U ∩ Y) := by
    linarith only [Count.overlap hu' hy,hs,hy',hw',hd']
  have ht' := Count.nonempty (lt_of_lt_of_le (by positivity : 0 < q^526*m) htw)
  obtain ⟨t,ht'⟩ := ht'
  have hn' : ¬ ThinIn J B (cutLength q 1000) (q^10*m) (q^100) :=
    fun hh => hn (Inc.liftThin hh (Finset.Subset.refl _)
      (mul_le_mul_of_nonneg_right (strictDim hq hu (by decide : 10 < 50)).le hm.le))
  have hlen : 0 < cutLength q 1000 := Nat.ceil_pos.mpr (by positivity)
  refine grow (rankFinish h (he.trans hk) (by positivity) hw
    (hx.trans (hd.trans ((Count.traceSub ..).trans hg))) (focusSub hf' Finset.inter_subset_left)
    ?_ ?_ hs' hlen (by positivity) (by positivity) hc hn') hx
  · exact fun p hp r hr => ⟨t,inBoth (ht ht') (htf p hp t ht') (htf r hr t ht')⟩
  exact fun p hp r hr x h₁ y h₂ =>
    ho p hp r hr x (Finset.mem_inter.mp h₁).2 y (Finset.mem_inter.mp h₂).2

end SixVertexEH.Profile
end
end

-- Source AConnect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem connect (h : Rules J P W m (q^2000*m^2)) (hw : W ⊆ B)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hp : sz P ≤ q^(-(1:ℝ)/100)) (hn : ¬ ThinIn J B (cutLength q 1000) (q^50*m) (q^100))
    (hl : L ⊆ W) (hc : C ⊆ trace J p L) (hp' : p ∈ P)
    (hf₁ : Boundary J L P C p (q^40*m) (q^500*m))
    (hk : K ⊆ P) (hks : ∀ r ∈ K, splits J C (q^25*m) r)
    (hg : G ⊆ C) (hb : b ∈ K) (hd : D ⊆ trace J b G) (hd' : q^8*m < sz D)
    (hf₂ : Boundary J G K D b (q^19*m) (q^300*m)) (hfoc : Focus J P D K) :
    Large J P D (q^10*m) := by
  let E := K.filter (splits J D (q^15*m))
  have he : E ⊆ K := Finset.filter_subset _ _
  have hact : ∀ r ∈ E, splits J D (q^15*m) r := fun _ hr => (Finset.mem_filter.mp hr).2
  have hcw := hc.trans ((Count.traceSub ..).trans hl)
  have hgw := hg.trans hcw
  have hdw := hd.trans ((Count.traceSub ..).trans hgw)
  obtain ⟨h₁,h₂⟩ := edgeGap hq hu hm
  have first {r : V} := splitConsequences (r := r) h hl hc (Finset.Subset.refl P) hp' hf₁ (by positivity)
    (mul_le_mul_of_nonneg_right (strictDim hq hu (by decide : 25 < 40)).le hm.le)
    (by positivity) h₁
  have second {r : V} := splitConsequences (r := r) h hgw hd hk hb hf₂ (by positivity)
    (mul_le_mul_of_nonneg_right (strictDim hq hu (by decide : 15 < 19)).le hm.le)
    (by positivity) h₂
  obtain ⟨hpb,hstart⟩ := first (hk hb) (hks b hb)
  have hadj : ∀ r ∈ E, J.Adj p r ∧ J.Adj b r := fun r hr =>
    ⟨(first (hk (he hr)) (hks r (he hr))).1,(second (he hr) (hact r hr)).1⟩
  have hexit : ∀ r ∈ E, q^315*m ≤ sz (onlySet J r b G) := by
    intro r hr
    apply exitWidth hm ((Count.mono ((Count.traceSub J r D).trans hdw)).trans h.size)
    linarith only [(second (he hr) (hact r hr)).2]
  have hne := Count.nonempty (lt_trans (by positivity : 0 < q^8*m) hd')
  have hr : ∀ r ∈ E, (trace J r D).Nonempty := fun r hr =>
    Count.nonempty (lt_of_lt_of_le (by positivity : 0 < q^15*m) (hact r hr).1)
  obtain ⟨T,ht,htw,htf⟩ := shared h hm hp' (hk hb) (he.trans hk) hpb hadj hl hc hg hd
    hne hr hstart hexit (by positivity) (commonBudget hq hu hm hp (he.trans hk))
  exact finishActive h hw hq hu hm hp hn hk hb hgw hd hd' hf₂ hfoc he hact
    (fun _ hr hs => Finset.mem_filter.mpr ⟨hr,hs⟩) (fun r hr => (hadj r hr).2)
    (ht.trans ((Count.traceSub ..).trans hcw)) (fun _ hx => (Finset.mem_filter.mp (ht hx)).2)
    htf htw

end SixVertexEH.Profile
end
end

-- Source AAllow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem room (hq : 0 < q) (hu : q ≤ Cut.cap) (hm : 0 < m)
    (hp : sz P ≤ q^(-(1:ℝ)/100)) (hk : K ⊆ P) :
    q^10*m + sz P*(q^40*m) + 2*cutLength q 1000*(sz P+1)*q^5*m + q^1999*m ≤ q^3*m ∧
    q^10*m + sz K*(q^19*m) + 2*cutLength q 1000*(sz K+1)*q^8*m + sz P*(q^25*m) ≤ q^5*m := by
  have h₁ := coefficient hq hu hp (Finset.Subset.refl _)
  have h₂ := coefficient hq hu hp hk
  have hn := Count.nn P
  have hk' := Count.nn K
  constructor
  · linarith only [dim hq hu hm (by decide : 3 < 10),
      cost hq hu hm hn h₁.2.2 (by decide : 3 < 40),
      cost hq hu hm (by positivity) h₁.1 (by decide : 3 < 5),
      dim hq hu hm (by decide : 3 < 1999),show 0 < q^3*m by positivity]
  linarith only [dim hq hu hm (by decide : 5 < 10),
    cost hq hu hm hk' h₂.2.2 (by decide : 5 < 19),
    cost hq hu hm (by positivity) h₂.1 (by decide : 5 < 8),
    cost hq hu hm hn h₁.2.2 (by decide : 5 < 25),show 0 < q^5*m by positivity]

theorem initial (J : SimpleGraph V) (P X : Finset V) : Focus J P X P :=
  fun _ _ _ _ _ hp _ _ => hp

theorem reserve (hw : GoodRow J B P W a N q) (hu : U ⊆ trace J a B) :
    sz U - sz (U ∩ W) ≤ q^1999 * N := by
  rw [← Count.sub (Finset.inter_subset_left (s₁ := U) (s₂ := W))]
  refine (Count.mono ?_).trans hw.2.2.1
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hu hx,fun hh => hn (Finset.mem_inter.mpr ⟨hx,hh⟩)⟩

end SixVertexEH.Profile
end
end

-- Source ASecond.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Profile
open Marker
variable {V : Type} {J : SimpleGraph V} {A B R P W U X Y S T E : Finset V}
  {a b c d p r u v x y z : V} {q δ τ h m l : ℝ} {N n k t : ℕ}

open Probe
variable {L C : Finset V} {s : ℝ}

variable {D G H K Z : Finset V} {ε α β γ θ ρ : ℝ}


theorem nextMinimum (hj : ColumnSetting J A B R N q) (he : ProfileExclusions J A B N q)
    (hq : 0 < q) (hu : q ≤ Cut.cap) (hp : P ⊆ B) (hsize : sz P ≤ q^(-(1:ℝ)/100))
    (hw : GoodRow J B P W a N q) (hl : L ⊆ W) (hc : C ⊆ trace J p L) (hp' : p ∈ P)
    (hs : q^5*N < sz C) (hf : Boundary J L P C p (q^40*N) (q^500*N)) :
    Large J P C (q^10*N) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hj.positive
  let K := P.filter (splits J C (q^25*N))
  have hk : K ⊆ P := Finset.filter_subset _ _
  have hks : ∀ r ∈ K, splits J C (q^25*N) r := fun _ hr => (Finset.mem_filter.mp hr).2
  obtain ⟨U,hU,hU',hU''⟩ := reduce (K := K) (initial J P C) (by positivity : 0 < q^25*N)
    (fun _ hr hs => Finset.mem_filter.mpr ⟨hr,hs⟩)
  have hwb := hw.1.trans (Count.traceSub ..)
  have hub := hU.trans (hc.trans ((Count.traceSub ..).trans (hl.trans hwb)))
  have hh : q^300 ≤ q^100 * (q^19)^2 := by
    rw [show q^100 * (q^19)^2 = q^138 by ring]
    exact (strictDim hq hu (by decide : 138 < 300)).le
  obtain ⟨G,hg,hg',hmin⟩ := localMin hj he hq (hk.trans hp) hub (by positivity)
    (strictDim hq hu (by decide : 8 < 19)) (by positivity) hh
    (strictDim hq hu (by decide : 19 < 50)).le
  rcases hmin with hsmall|⟨b,hb,D,hd,hd',hf₂⟩
  · rw [Count.sub hg] at hg'
    refine grow (clearSupports (focusSub hU'' hg) (by positivity) hsmall ?_) (hg.trans hU)
    linarith only [hg',hU',hs,(room hq hu hn hsize hk).2]
  have hdu := hd.trans ((Count.traceSub ..).trans hg)
  exact grow (connect (rules hj hw) hwb hq hu hn hsize he.2 hl hc hp' hf hk hks
    (hg.trans hU) hb hd hd' hf₂ (focusSub hU'' hdu)) (hdu.trans hU)

end SixVertexEH.Profile
end
end

-- Source AEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Profile

/-- Theorem 14.9. In every sufficiently large subset of the original row,
many columns have the same profile on all probes. -/
theorem thm_14_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    ∀ P ⊆ B, sz P ≤ q ^ (-(1 : ℝ) / 100) → ∀ a ∈ R, ∀ W, GoodRow J B P W a N q →
    ∀ U ⊆ trace J a B, q ^ 3 * N ≤ sz U →
    ∃ X ⊆ U, q ^ 10 * N ≤ sz X ∧ ∀ x ∈ X, ∀ y ∈ X, trace J x P = trace J y P := by
  refine ⟨Cut.cap,Cut.capPos,?_⟩
  intro q hq hu n J A B R N hj he P hp hsize a _ W hw U hU hs
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hj.positive
  have hub : U ∩ W ⊆ B := Finset.inter_subset_left.trans (hU.trans (Count.traceSub ..))
  have hh : q^500 ≤ q^100 * (q^40)^2 := by
    rw [show q^100 * (q^40)^2 = q^180 by ring]
    exact (strictDim hq hu (by decide : 180 < 500)).le
  obtain ⟨L,hl,hl',hmin⟩ := localMin hj he hq hp hub (by positivity)
    (strictDim hq hu (by decide : 5 < 40)) (by positivity) hh
    (strictDim hq hu (by decide : 40 < 50)).le
  have hlu := hl.trans Finset.inter_subset_left
  rcases hmin with hsmall|⟨p,hp',C,hc,hs',hf⟩
  · rw [Count.sub hl] at hl'
    refine grow (clearSupports (initial J P L) (by positivity) hsmall ?_) hlu
    have hres := reserve hw hU
    rw [show @Inter.inter (Finset (Fin n)) (@Finset.instInter _ (fun _ _ => Classical.propDecidable _)) U W = U ∩ W by ext; simp only [Finset.mem_inter]] at hres
    linarith only [hl',hs,hres,(room hq hu hn hsize (Finset.Subset.refl _)).1]
  exact grow (nextMinimum hj he hq hu hp hsize hw (hl.trans Finset.inter_subset_right)
    hc hp' hs' hf) (hc.trans ((Count.traceSub ..).trans hlu))

end SixVertexEH
end
end

-- Source BPoly.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def poly (J : SimpleGraph V) (X : Finset V) (r : ℕ) (μ : V → ℝ) :=
  ∑ U ∈ Draws.family J X r, ∏ v ∈ U, μ v

theorem polyNN (h : ∀ v ∈ X, 0 ≤ μ v) (J : SimpleGraph V) (r : ℕ) : 0 ≤ poly J X r μ :=
  Finset.sum_nonneg fun _ hu => Finset.prod_nonneg fun _ hv => h _ ((Draws.member.mp hu).1 hv)

theorem split (hv : v ∈ X) (hh : ∀ a ∈ X, 0 ≤ μ a) (J : SimpleGraph V) (r : ℕ) :
    poly J X (r+1) μ ≤ poly J (X.erase v) (r+1) μ + μ v * poly J (X \ trace J v X) r μ := by
  let F := Draws.family J X (r+1)
  let G := F.filter (fun U => v ∈ U)
  let H := Draws.family J (X \ trace J v X) r
  have hi (U) (hu : U ∈ G) : v ∈ U := (Finset.mem_filter.mp hu).2
  have hs (U) (hu : U ∈ G) : U.erase v ∈ H := by
    obtain ⟨hx,hc,ht⟩ := Draws.member.mp (Finset.mem_filter.mp hu).1
    have hu' := hi U hu
    refine Draws.member.mpr ⟨?_,by rw [Finset.card_erase_of_mem hu',hc,Nat.add_sub_cancel],?_⟩
    · intro a ha
      obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
      exact Finset.mem_sdiff.mpr ⟨hx ha,fun h => ht hu' ha hne.symm (Finset.mem_filter.mp h).2⟩
    exact fun _ ha _ hb => ht (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)
  have he : F.filter (fun U => v ∉ U) = Draws.family J (X.erase v) (r+1) := by
    ext U
    simp only [Finset.mem_filter,F,Draws.member]
    refine ⟨fun h => ⟨?_,h.1.2⟩,fun h => ⟨⟨h.1.trans (Finset.erase_subset ..),h.2⟩,?_⟩⟩
    · exact fun _ ha => Finset.mem_erase.mpr ⟨fun eq => h.2 (eq ▸ ha),h.1.1 ha⟩
    · exact fun h' => (Finset.mem_erase.mp (h.1 h')).1 rfl
  unfold poly
  rw [← Finset.sum_filter_add_sum_filter_not F (fun U => v ∈ U),he,add_comm]
  apply add_le_add le_rfl
  have hin : Set.InjOn (fun U : Finset V => U.erase v) (G : Set (Finset V)) := by
    intro U hU T hT heq
    exact (Finset.insert_erase (hi U hU)).symm.trans
      ((congrArg (insert v) heq).trans (Finset.insert_erase (hi T hT)))
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ U ∈ G.image (fun T => T.erase v), μ v * ∏ a ∈ U, μ a) ?_ ?_
  · rw [Finset.sum_image hin]
    exact le_of_eq (Finset.sum_congr rfl fun U hu => (Finset.mul_prod_erase U μ (hi U hu)).symm)
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hs) ?_
    exact fun U hU _ => mul_nonneg (hh _ hv) (Finset.prod_nonneg fun _ ha =>
      hh _ (Finset.mem_sdiff.mp ((Draws.member.mp hU).1 ha)).1)

end SixVertexEH.Sample
end
end

-- Source BCrude.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem massErase (μ : V → ℝ) (ha : a ∈ X) :
    wt μ (X.erase a) + μ a = wt μ X := Finset.sum_erase_add _ _ ha

theorem crude (h : Law B μ) (J : SimpleGraph V) (hx : X ⊆ B) (r : ℕ) :
    poly J X r μ ≤ (wt μ X)^r := by
  induction r generalizing X with
  | zero =>
    have hf : Draws.family J X 0 = {∅} := by
      ext U
      simp only [Draws.member,Finset.card_eq_zero,Finset.mem_singleton]
      exact ⟨fun hh => hh.2.1,by rintro rfl; simp⟩
    simp [poly,hf]
  | succ r ih =>
    induction X using Finset.strongInductionOn with
    | _ X ind =>
      rcases X.eq_empty_or_nonempty with hh|⟨v,hv⟩
      · subst X
        have hf : Draws.family J ∅ (r+1) = ∅ := by
          ext U
          simp [Draws.member]
          rintro rfl
          simp
        simp [poly,hf,wt]
      have hn := wtNN h hx
      have hm := wtMono h hx (Finset.erase_subset v X)
      have hl := wtMono h hx (show X \ trace J v X ⊆ X from Finset.sdiff_subset)
      have hh := (ih (Finset.sdiff_subset.trans hx)).trans
        (pow_le_pow_left₀ (wtNN h (Finset.sdiff_subset.trans hx)) hl r)
      refine (split hv (fun a ha => h.nn a (hx ha)) J r).trans ?_
      have hi := ind _ (Finset.erase_ssubset hv) ((Finset.erase_subset ..).trans hx)
      rw [pow_succ'] at hi ⊢
      have hi' := hi.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (wtNN h ((Finset.erase_subset ..).trans hx)) hm r)
        (wtNN h ((Finset.erase_subset ..).trans hx)))
      refine (add_le_add hi' (mul_le_mul_of_nonneg_left hh (h.nn _ (hx hv)))).trans ?_
      rw [← add_mul,massErase μ hv]

def Dense (J : SimpleGraph V) (B : Finset V) (μ : V → ℝ) (θ d : ℝ) :=
  ∀ X ⊆ B, 1 ≤ wt μ X * d → ∃ v ∈ X, θ * wt μ X < wt μ (trace J v X)

theorem dense (h : Law B μ) (hd : 0 < d)
    (hs : ∀ X ⊆ B, 1/d ≤ wt μ X → θ < conditionalDensity J μ X) :
    Dense J B μ θ d := by
  intro X hx hw
  have hh := (div_le_iff₀ hd).mpr hw
  have hm := lt_of_lt_of_le (by positivity : 0 < 1/d) hh
  have h₁ := hs X hx hh
  rw [numerator,lt_div_iff₀ (by positivity)] at h₁
  by_contra! hn
  have h₂ := Finset.sum_le_sum (s:=X) fun a ha =>
    mul_le_mul_of_nonneg_left (hn a ha) (h.nn a (hx ha))
  rw [← Finset.sum_mul] at h₂
  change _ ≤ wt μ X * (θ * wt μ X) at h₂
  linarith only [h₁,h₂]

end SixVertexEH.Sample
end
end

-- Source BLayer.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem layer (h : Law B μ) (hd : Dense J B μ θ d) (hx : X ⊆ B)
    (ht : θ ≤ 1) (hd' : 0 ≤ d) (hm : 1 ≤ m)
    (later : ∀ Y ⊆ X, wt μ Y ≤ (1-θ)*wt μ X → poly J Y r μ * d^r ≤ m) :
    poly J X (r+1) μ * d^(r+1) ≤ 1 + wt μ X * (m*d) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hw : 1 ≤ wt μ X * d
    · obtain ⟨v,hv,ht'⟩ := hd X hx hw
      have he := ih _ (Finset.erase_ssubset hv) ((Finset.erase_subset ..).trans hx)
        (fun Y hy hw => later Y (hy.trans (Finset.erase_subset ..))
          (hw.trans (mul_le_mul_of_nonneg_left (wtMono h hx (Finset.erase_subset ..))
            (sub_nonneg.mpr ht))))
      have hl := later (X \ trace J v X) Finset.sdiff_subset (by
        linarith only [wtDiff (Count.traceSub J v X) μ,ht'])
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hd') (h.nn v (hx hv))
      refine (mul_le_mul_of_nonneg_right (split hv (fun _ ha => h.nn _ (hx ha)) J r)
        (pow_nonneg hd' _)).trans ?_
      rw [add_mul,pow_succ d,mul_assoc (μ v),← mul_assoc (poly J (X \ trace J v X) r μ)]
      refine (add_le_add he hh).trans ?_
      rw [add_assoc,← add_mul,massErase μ hv]
    have hn := wtNN h hx
    have hm' : 0 < m := by linarith
    refine (mul_le_mul_of_nonneg_right (crude h J hx (r+1)) (pow_nonneg hd' _)).trans ?_
    rw [← mul_pow]
    exact (pow_le_one₀ (by positivity) (le_of_not_ge hw)).trans (le_add_of_nonneg_right (by positivity))

theorem scaled (h : Law B μ) (hd : Dense J B μ θ d) (ht : θ ≤ 1)
    (hd' : 0 ≤ d) (n r : ℕ) (hx : X ⊆ B) (hn : n ≤ r)
    (hs : (1-θ)^n * wt μ X * d < 1) :
    poly J X r μ * d^r ≤ (d+1)^n := by
  induction n generalizing r X with
  | zero =>
    rw [pow_zero,one_mul] at hs
    refine (mul_le_mul_of_nonneg_right (crude h J hx r) (pow_nonneg hd' _)).trans ?_
    rw [← mul_pow,pow_zero]
    exact pow_le_one₀ (mul_nonneg (wtNN h hx) hd') hs.le
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hl : ∀ Y ⊆ X, wt μ Y ≤ (1-θ)*wt μ X → poly J Y r μ*d^r ≤ (d+1)^n := by
        intro Y hy hw
        apply ih r (hy.trans hx) (by omega)
        refine lt_of_le_of_lt ?_ hs
        rw [pow_succ (1-θ),mul_assoc ((1-θ)^n) (1-θ) (wt μ X)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw (pow_nonneg (sub_nonneg.mpr ht) n)) hd'
      have hm : 1 ≤ (d+1)^n := one_le_pow₀ (by linarith)
      refine (layer h hd hx ht hd' hm hl).trans ?_
      have hh : wt μ X ≤ 1 := (wtMono h (Finset.Subset.refl _) hx).trans_eq h.one
      have hc := mul_le_of_le_one_left (show 0 ≤ (d+1)^n*d by positivity) hh
      rw [pow_succ]
      linarith only [hm,hc]

end SixVertexEH.Sample
end
end

-- Source BScale.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem scalePoly (J : SimpleGraph V) (B : Finset V) (μ : V → ℝ) (r : ℕ) (m : ℝ) :
    poly J B r (fun a => m * μ a) = m^r * poly J B r μ := by
  unfold poly
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun U hu => by
    rw [Finset.prod_mul_distrib,Finset.prod_const,(Draws.member.mp hu).2.1]

theorem smallPoly :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} (J : SimpleGraph V) (B : Finset V) (μ : V → ℝ),
      Law B μ → (∀ X ⊆ B, 1/(t:ℝ)^4 ≤ wt μ X →
        (t:ℝ)^(-(1:ℝ)/10) < conditionalDensity J μ X) →
      poly J B ⌊Real.sqrt t⌋₊ (fun a => t*μ a) < 1/4 := by
  filter_upwards [Draws.scale (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
    with t hs V J B μ h hh
  let r := ⌊(t:ℝ)^((1:ℝ)/2)⌋₊
  obtain ⟨ht,_,hθ,hl,hc⟩ := hs
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hd : Dense J B μ ((t:ℝ)^(-((1:ℝ)/2)/2)) ((t:ℝ)^2) := by
    apply dense h (by positivity)
    intro X hx hm
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num))
      (hh X hx ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ ht' (by decide : 2 ≤ 4))).trans hm))
  have he : wt μ B = 1 := h.one
  have hb := scaled h hd hθ (sq_nonneg _) (r/4) r (Finset.Subset.refl B) (by omega)
    (by rw [he,mul_one]; exact hl)
  have hc' : 4*((t:ℝ)^2 + 1)^(r/4) < (t:ℝ)^r := by exact_mod_cast hc
  rw [Real.sqrt_eq_rpow,scalePoly]
  change (t:ℝ)^r * poly J B r μ < _
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (t:ℝ)^r by positivity)
  rw [← pow_mul, mul_comm 2 r, pow_mul] at hb
  linarith only [hb,hc']

end SixVertexEH.Sample
end
end

-- Source BMean.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem meanAdd (S : Finset I) (π g h : I → ℝ) :
    mean S π (fun a => g a + h a) = mean S π g + mean S π h := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem meanMul (S : Finset I) (π : I → ℝ) (c : ℝ) (g : I → ℝ) :
    mean S π (fun a => c*g a) = c*mean S π g := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem meanSum {T : Type} (S : Finset I) (π : I → ℝ) (X : Finset T) (g : I → T → ℝ) :
    mean S π (fun a => ∑ x ∈ X, g a x) = ∑ x ∈ X, mean S π (fun a => g a x) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem meanLe (hp : ∀ i ∈ S, 0 ≤ π i) {g h : I → ℝ} (hh : ∀ i ∈ S, g i ≤ h i) :
    mean S π g ≤ mean S π h :=
  Finset.sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left (hh _ hi) (hp _ hi)

theorem constMean (hs : mean S π (fun _ => 1) = 1) (m : ℝ) : mean S π (fun _ => m) = m := by
  have hh : ∑ i ∈ S, π i = 1 := by simpa [mean] using hs
  rw [mean,← Finset.sum_mul,hh,one_mul]

def inc (ν : V → ℝ) (x v : V) := ν v + if x = v then 1 else 0

structure Marginal (S : Finset I) (π : I → ℝ) (f : I → V) (B : Finset V) (μ : V → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 ≤ π i
  one : mean S π (fun _ => 1) = 1
  law : Law B μ
  push : ∀ g : V → ℝ, mean S π (fun i => g (f i)) = mean B μ g

theorem productStep (h : Marginal S π f B μ) (hx : X ⊆ B) (hn : ∀ v ∈ B, 0 ≤ ν v) :
    mean S π (fun i => ∏ v ∈ X, inc ν (f i) v) ≤ ∏ v ∈ X, (ν v + μ v) := by
  induction X using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,h.one,le_refl]
  | @insert a X ha ih =>
    have hab := hx (Finset.mem_insert_self a X)
    have hxb := (Finset.insert_subset_iff.mp hx).2
    have he (i) :
        (∏ v ∈ insert a X, inc ν (f i) v) =
          ν a * (∏ v ∈ X, inc ν (f i) v) +
          (∏ v ∈ X, ν v) * (if f i = a then 1 else 0) := by
      rw [Finset.prod_insert ha]
      by_cases hi : f i = a
      · have hl : (∏ v ∈ X, inc ν (f i) v) = ∏ v ∈ X, ν v := by
          refine Finset.prod_congr rfl fun v hv => ?_
          simp [inc,hi,show a ≠ v from fun h => ha (h ▸ hv)]
        rw [hl]
        simp [inc,hi,add_mul]
      simp [inc,hi]
    have hi : mean S π (fun i => if f i = a then 1 else 0) = μ a := by
      rw [h.push (fun v => if v = a then 1 else 0)]
      simp [mean,hab]
    simp_rw [he]
    rw [meanAdd,meanMul,meanMul,hi,Finset.prod_insert ha,add_mul,mul_comm (μ a)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hxb) (hn a hab))
      (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ hv => hn _ (hxb hv))
        (fun _ hv => le_add_of_nonneg_right (h.law.nn _ (hxb hv)))) (h.law.nn _ hab))

end SixVertexEH.Sample
end
end

-- Source BPick.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem step (h : Marginal S π f B μ) (J : SimpleGraph V) (r k : ℕ)
    (hn : ∀ v ∈ B, 0 ≤ ν v) :
    mean S π (fun i => poly J B r (fun v => inc ν (f i) v + k*μ v)) ≤
      poly J B r (fun v => ν v + ↑(k+1:ℕ)*μ v) := by
  let ξ := fun v => ν v + k*μ v
  have hn' : ∀ v ∈ B, 0 ≤ ξ v :=
    fun _ hv => add_nonneg (hn _ hv) (mul_nonneg (Nat.cast_nonneg _) (h.law.nn _ hv))
  have hi (i v) : inc ν (f i) v + k*μ v = inc ξ (f i) v := by unfold inc ξ; ring
  have he (v) : ν v + ↑(k+1:ℕ)*μ v = ξ v + μ v := by unfold ξ; push_cast; ring
  unfold poly
  simp_rw [hi,he]
  rw [meanSum]
  exact Finset.sum_le_sum fun U hu => productStep h (Draws.member.mp hu).1 hn'

theorem chooseAll (h : Marginal S π f B μ) (hf : ∀ i ∈ S, f i ∈ B)
    (J : SimpleGraph V) (r : ℕ) (p : I → I → ℝ) (k : ℕ) (g : I → ℝ)
    (hn : ∀ v ∈ B, 0 ≤ ν v) :
    ∃ (F : Fin k → I) (ξ : V → ℝ), (∀ i, F i ∈ S) ∧ (∀ v ∈ B, ν v ≤ ξ v) ∧
      (∀ i, 1 ≤ ξ (f (F i))) ∧
      price g p F + poly J B r ξ ≤
        k * mean S π g + (k:ℝ)*((k:ℝ)-1)*both S π p +
          poly J B r (fun v => ν v + k * μ v) := by
  induction k generalizing g ν with
  | zero => exact ⟨Fin.elim0,ν,fun i => i.elim0,fun _ _ => le_rfl,fun i => i.elim0,by simp [price]⟩
  | succ k ih =>
    obtain ⟨a,ha,hl⟩ := oneChoice h.pos h.one (fun a =>
      (g a + k*mean S π (more g p a)) + poly J B r (fun v => inc ν (f a) v + k*μ v))
    rw [meanAdd,meanStep h.one] at hl
    have hu := hl.trans (add_le_add le_rfl (step h J r k hn))
    have hh (v) : ν v ≤ inc ν (f a) v := le_add_of_nonneg_right (by split <;> norm_num)
    obtain ⟨F,ξ,hF,hξ,hF',hc⟩ := ih (more g p a) (ν := inc ν (f a))
      (fun v hv => (hn v hv).trans (hh v))
    refine ⟨Fin.cons a F,ξ,?_,fun v hv => (hh v).trans (hξ _ hv),?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using hF i
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact le_trans (by simp [inc,hn _ (hf _ ha)]) (hξ _ (hf _ ha))
      | succ i => simpa using hF' i
    rw [addHead,Nat.cast_succ]
    simp only [Nat.cast_succ] at hu
    linarith only [hu,hc]

end SixVertexEH.Sample
end
end

-- Source BResult.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def NoSet (J : SimpleGraph V) (r : ℕ) (F : Fin k → V) :=
  ∀ X : Finset V, (∀ x ∈ X, ∃ i, F i = x) → J.IsIndepSet X → X.card < r

theorem noSet {F : Fin k → V} (hf : ∀ i, F i ∈ B)
    (hn : ∀ v ∈ B, 0 ≤ ν v) (hg : ∀ i, 1 ≤ ν (F i)) (hc : poly J B r ν < 1) :
    NoSet J r F := by
  intro X hx hs
  by_contra! h
  obtain ⟨Y,hy,hr⟩ := Finset.exists_subset_card_eq h
  have hsub : Y ⊆ B := by
    intro v hv
    obtain ⟨i,rfl⟩ := hx v (hy hv)
    exact hf i
  have hp : 1 ≤ ∏ v ∈ Y, ν v := by
    apply Finset.one_le_prod₀
    intro v hv
    obtain ⟨i,rfl⟩ := hx v (hy hv)
    exact hg i
  have hy' : Y ∈ Draws.family J B r := Draws.member.mpr
    ⟨hsub,hr,fun _ ha _ hb => hs (hy ha) (hy hb)⟩
  exact (not_le.mpr hc) (hp.trans (Finset.single_le_sum
    (f:=fun U => ∏ v ∈ U, ν v) (fun U hu => Finset.prod_nonneg
      (fun _ hv => hn _ ((Draws.member.mp hu).1 hv))) hy'))

theorem select (h : Marginal S π f B μ) (hf : ∀ i ∈ S, f i ∈ B)
    (g : I → ℝ) (p : I → I → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ p i j)
    (ht : k*mean S π g + (k:ℝ)^2*both S π p < 3/4)
    (hs : poly J B r (fun v => k * μ v) < 1/4) :
    ∃ F : Fin k → I, (∀ i, F i ∈ S) ∧ NoSet J r (f ∘ F) ∧
      ∀ i, g (F i) < 1 ∧ (∑ j ∈ Finset.univ.erase i, p (F i) (F j)) < 1 := by
  obtain ⟨F,ν,hF,hn,hF',hc⟩ := chooseAll h hf J r p k g (ν := fun _ => 0) (fun _ _ => le_rfl)
  simp only [zero_add] at hc
  have hb : 0 ≤ both S π p := Finset.sum_nonneg fun a ha => mul_nonneg (h.pos _ ha)
    (Finset.sum_nonneg fun b h' => mul_nonneg (h.pos _ h') (hp _ ha _ h'))
  have hl' : price g p F + poly J B r ν < 1 := by
    linarith only [hc,ht,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hb]
  let H := fun i j => if i = j then (0:ℝ) else p (F i) (F j)
  have hn' (i j) : 0 ≤ H i j := by
    unfold H
    split
    · exact le_rfl
    exact hp _ (hF i) _ (hF j)
  have hu (i) : 0 ≤ ∑ j, H i j := Finset.sum_nonneg fun j _ => hn' i j
  have hg' (i) : 0 ≤ g (F i) := hg _ (hF i)
  have hz : 0 ≤ price g p F := add_nonneg (Finset.sum_nonneg fun i _ => hg' i)
    (Finset.sum_nonneg fun i _ => hu i)
  refine ⟨F,hF,noSet (fun i => hf _ (hF i)) hn hF' (by linarith only [hl',hz]),?_⟩
  have ht' : (∑ i, g (F i)) + (∑ i, ∑ j, H i j) < 1 :=
    (le_add_of_nonneg_right (polyNN hn J r)).trans_lt hl'
  intro i
  have h₁ := Finset.single_le_sum (f:=fun i => g (F i)) (fun j _ => hg' j) (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (f:=fun i => ∑ j, H i j) (fun j _ => hu j) (Finset.mem_univ i)
  refine ⟨by linarith only [h₁,h₂,hu i,ht'],?_⟩
  have he : (∑ j ∈ Finset.univ.erase i, p (F i) (F j)) = ∑ j, H i j := by
    rw [← Finset.sum_erase_add _ (H i) (Finset.mem_univ i),show H i i = 0 by simp [H],add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [H,(Finset.mem_erase.mp hj).1.symm]
  rw [he]
  linarith only [h₁,h₂,hg' i,ht']

end SixVertexEH.Sample
end
end

-- Source BDelta.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def bit (J : SimpleGraph V) (x y : V) : ℝ := if J.Adj x y then 1 else 0

def diff (J : SimpleGraph V) (x y v : V) := |bit J x v - bit J y v|

def delta (J : SimpleGraph V) (B : Finset V) (μ : V → ℝ) (x y : V) :=
  mean B μ (diff J x y)

theorem swap (J : SimpleGraph V) (x y : V) : bit J x y = bit J y x := by
  unfold bit
  rw [adj_comm]

theorem bounded (J : SimpleGraph V) (x y v : V) : diff J x y v ≤ 1 := by
  unfold diff bit
  split <;> split <;> norm_num

theorem massOne (h : Law B μ) : mean B μ (fun _ => 1) = 1 := by simpa [mean] using h.one

theorem deltaLe (h : Law B μ) (J : SimpleGraph V) (x y : V) : delta J B μ x y ≤ 1 :=
  (meanLe h.nn (g:=diff J x y) (h:=fun _ => 1) (fun v _ => bounded J x y v)).trans_eq (massOne h)

def far (J : SimpleGraph V) (B P : Finset V) (μ : V → ℝ) (δ : ℝ) :=
  (B ×ˢ B).filter (fun e => δ < delta J B μ e.1 e.2 ∧ trace J e.1 P = trace J e.2 P)

theorem farAdd (J : SimpleGraph V) (B P : Finset V) (μ : V → ℝ) (δ : ℝ) (a : V) :
    sz (far J B (insert a P) μ δ) ≤
      ∑ e ∈ far J B P μ δ, (1 - diff J e.1 e.2 a) := by
  let D := far J B (insert a P) μ δ
  have eq (e) (he : e ∈ D) (v) (hv : v ∈ insert a P) : J.Adj e.1 v ↔ J.Adj e.2 v := by
    have he' := (Finset.mem_filter.mp he).2.2
    have h : v ∈ trace J e.1 (insert a P) ↔ v ∈ trace J e.2 (insert a P) := by rw [he']
    simpa [trace,hv] using h
  have hs : D ⊆ far J B P μ δ := by
    intro e he
    obtain ⟨h₀,h₁,_⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨h₀,h₁,?_⟩
    ext v
    by_cases hv : v ∈ P
    · simpa [trace,hv] using eq e he v (Finset.mem_insert_of_mem hv)
    simp [trace,hv]
  have hh (e) (he : e ∈ D) : 1 - diff J e.1 e.2 a = 1 := by
    simp only [diff,bit,eq e he a (Finset.mem_insert_self ..),sub_self,abs_zero,sub_zero]
  refine le_trans (b:=∑ e ∈ D, (1 - diff J e.1 e.2 a)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => sub_nonneg.mpr (bounded ..)))
  rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

end SixVertexEH.Sample
end
end

-- Source BProbe.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem oneProbe (h : Law B μ) (J : SimpleGraph V) (P : Finset V) (δ : ℝ) :
    ∃ a ∈ B, sz (far J B (insert a P) μ δ) ≤ (1-δ)*sz (far J B P μ δ) := by
  let D := far J B P μ δ
  obtain ⟨a,ha,hc⟩ := oneChoice h.nn (massOne h)
    (fun a => ∑ e ∈ D, (1 - diff J e.1 e.2 a))
  refine ⟨a,ha,(farAdd J B P μ δ a).trans (hc.trans ?_)⟩
  rw [meanSum]
  refine le_trans (b:=∑ _e ∈ D, (1 - δ)) (Finset.sum_le_sum ?_) ?_
  · intro e he
    have he' : δ < delta J B μ e.1 e.2 := (Finset.mem_filter.mp he).2.1
    have h₁ : mean B μ (fun a => 1 - diff J e.1 e.2 a) = 1 - delta J B μ e.1 e.2 := by
      simp only [mean,mul_sub,mul_one,Finset.sum_sub_distrib,h.one,delta]
    rw [h₁]
    exact sub_le_sub_left he'.le 1
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

theorem probes (h : Law B μ) (J : SimpleGraph V) (hδ : δ ≤ 1) (n : ℕ) :
    ∃ P ⊆ B, P.card ≤ n ∧ sz (far J B P μ δ) ≤ (1-δ)^n * (sz B)^2 := by
  induction n with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,le_rfl,(Count.mono (Finset.filter_subset _ _)).trans ?_⟩
    simp [sz,Finset.card_product,sq]
  | succ n ih =>
    obtain ⟨P,hp,hn,hf⟩ := ih
    obtain ⟨a,ha,he⟩ := oneProbe h J P δ
    refine ⟨insert a P,Finset.insert_subset_iff.mpr ⟨ha,hp⟩,
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ hn),
      he.trans ((mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hδ)).trans ?_)⟩
    rw [pow_succ' (1-δ) n,mul_assoc]

theorem exponential (hq : 0 < q) (hu : q ≤ 1) (hl : 100000 ≤ q^(-(1/400:ℝ))) :
    (1-q^((1:ℝ)/200))^⌊q^(-(1:ℝ)/100)⌋₊ ≤ q^100 := by
  let n := ⌊q^(-(1:ℝ)/100)⌋₊
  let δ := q^((1:ℝ)/200)
  have ht : δ ≤ 1 := Real.rpow_le_one hq.le hu (by norm_num)
  have hm : 0 < δ := by unfold δ; positivity
  have hh : 2 * Real.log ((q^50)⁻¹) < n*δ := by
    have hl' := Real.log_le_rpow_div (by positivity : 0 ≤ (q^50)⁻¹)
      (by norm_num : (0:ℝ) < 1/20000)
    rw [Real.inv_rpow (pow_nonneg hq.le _),← Real.rpow_natCast_mul hq.le,← Real.rpow_neg hq.le,
      show -(↑(50:ℕ)*(1/20000:ℝ)) = -(1/400) by norm_num] at hl'
    have hn : q^(-(1:ℝ)/100) < n+1 := Nat.lt_floor_add_one _
    have he : q^(-(1:ℝ)/100) * δ = (q^(-(1/400:ℝ)))^2 := by
      unfold δ
      rw [← Real.rpow_add hq,← Real.rpow_mul_natCast hq.le]
      norm_num
    have hc := mul_lt_mul_of_pos_right hn hm
    rw [he] at hc
    nlinarith only [hl',hl,hc,ht]
  have hd := Draws.loss (by positivity : 0 < (q^50)⁻¹) ht hh
  rw [inv_pow,← pow_mul,show 50*2 = 100 by decide,← div_eq_mul_inv,
    div_lt_iff₀ (by positivity),one_mul] at hd
  exact hd.le

end SixVertexEH.Sample
end
end
