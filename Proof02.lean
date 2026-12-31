import Proof01
import Mathlib.Tactic.FinCases
import Joint

-- Source Count.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Count
variable {V : Type} {G : SimpleGraph V} {X Y Z : Finset V}

theorem nn (X : Finset V) : 0 ≤ sz X := Nat.cast_nonneg _

theorem pos (h : X.Nonempty) : 0 < sz X := Nat.cast_pos.mpr (Finset.card_pos.mpr h)

theorem nonempty (h : 0 < sz X) : X.Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos.mp h)

theorem mono (h : X ⊆ Y) : sz X ≤ sz Y := Nat.cast_le.mpr (Finset.card_le_card h)

theorem univ [Fintype V] : sz (Finset.univ : Finset V) = Fintype.card V := by
  rw [sz,Finset.card_univ]

theorem sub (h : X ⊆ Y) : sz (Y \ X) = sz Y - sz X := by
  rw [sz,Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]
  rfl

theorem union (hd : Disjoint X Y) : sz (X ∪ Y) = sz X + sz Y := by
  rw [sz,Finset.card_union_of_disjoint hd,Nat.cast_add]
  rfl

theorem unionBound (X Y : Finset V) : sz (X ∪ Y) ≤ sz X + sz Y := by
  unfold sz
  exact_mod_cast Finset.card_union_le X Y

theorem biBound {I : Type} (S : Finset I) (f : I → Finset V) :
    sz (S.biUnion f) ≤ ∑ i ∈ S, sz (f i) := by
  unfold sz
  exact_mod_cast Finset.card_biUnion_le

theorem traceSub (G : SimpleGraph V) (x : V) (X : Finset V) :
    trace G x X ⊆ X := Finset.filter_subset _ _

theorem traceMono (G : SimpleGraph V) (x : V) (h : X ⊆ Y) : trace G x X ⊆ trace G x Y :=
  Finset.filter_subset_filter _ h

theorem degMono (G : SimpleGraph V) (x : V) (h : X ⊆ Y) :
    (degIn G x X : ℝ) ≤ degIn G x Y := mono (traceMono G x h)

theorem crossEq (G : SimpleGraph V) (X Y : Finset V) :
    cross G X Y = Fixed.mass G X Y := by
  simp only [cross,Fixed.mass,degIn,trace,Finset.card_filter,Finset.sum_product]

theorem swap (G : SimpleGraph V) (X Y : Finset V) : cross G X Y = cross G Y X := by
  rw [crossEq,crossEq,Fixed.massSwap]

theorem sumDegree (G : SimpleGraph V) (X Y : Finset V) :
    (cross G X Y : ℝ) = ∑ x ∈ X, (degIn G x Y : ℝ) := by
  simp [crossEq,Fixed.mass]

theorem upper {d : ℝ} (hd : ∀ x ∈ X, (degIn G x Y:ℝ) ≤ d) :
    (cross G X Y : ℝ) ≤ sz X * d := by
  rw [sumDegree]
  exact (Finset.sum_le_sum hd).trans_eq (by simp [sz])

theorem lower {d : ℝ} (hd : ∀ x ∈ X, d ≤ (degIn G x Y:ℝ)) :
    sz X * d ≤ (cross G X Y : ℝ) := by
  rw [sumDegree]
  exact le_trans (by simp [sz] : sz X * d ≤ ∑ _x ∈ X, d) (Finset.sum_le_sum hd)

theorem upperSubset {d : ℝ} (hs : X ⊆ Z) (hd : ∀ z ∈ Z, (degIn G z Y:ℝ) ≤ d) :
    (cross G X Y : ℝ) ≤ sz X * d := upper (fun z hz => hd z (hs hz))

theorem crossMono (G : SimpleGraph V) (hs : X ⊆ Y) (Z : Finset V) :
    (cross G X Z:ℝ) ≤ cross G Y Z := by
  rw [crossEq,crossEq]
  exact Nat.cast_le.mpr (Fixed.massMono hs Z)

theorem truncate {p d : ℝ} (hp : 0 < p) (h : (cross G X Y:ℝ) ≤ d*p) :
    ∃ Z ⊆ X, sz X - d ≤ sz Z ∧ ∀ z ∈ Z, (degIn G z Y:ℝ) ≤ p := by
  let H := X.filter (fun x => p < (degIn G x Y:ℝ))
  have hs : H ⊆ X := Finset.filter_subset _ _
  have ht : sz H ≤ d := by
    apply le_of_mul_le_mul_right _ hp
    exact (lower (G := G) (Y := Y) (fun x hx => (Finset.mem_filter.mp hx).2.le)).trans
      ((crossMono G hs Y).trans h)
  refine ⟨X \ H,Finset.sdiff_subset,by rw [sub hs];linarith,?_⟩
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
  exact le_of_not_gt fun hh => hn (Finset.mem_filter.mpr ⟨hz,hh⟩)

end SixVertexEH.Count
end
end

-- Source Sides.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace LeafStep
variable {U V W : Type} {H : SimpleGraph V} {F : SimpleGraph U} {G : SimpleGraph W}

/-- A sufficient estimate on sparse H-free graphs. -/
def Side (H : SimpleGraph V) : Prop :=
  ∃ b D y₀ : ℝ, 0 < y₀ ∧
    ∀ y : ℝ, 0 < y → y ≤ y₀ → ∀ n : ℕ, y ^ (-D) ≤ (n:ℝ) →
    ∀ G : SimpleGraph (Fin n), Avoids G H → Sparse G y Finset.univ →
      RestrictionIn G Finset.univ (y^4) (y^D*n) ∨
      (∃ k : ℕ, 1/y ≤ (k:ℝ) ∧ HomogeneousBlockade G Finset.univ k (y^D*n)) ∨
      LargePair G Finset.univ (y^D*n) ((1-b*y)*n)

/-- The sparse graph estimate with a common choice of larger exponents. -/
theorem sideRaise (hs : Side H) :
    ∃ b D y₀ : ℝ, 0 < y₀ ∧
    ∀ b' D' : ℝ, b ≤ b' → D ≤ D' →
    ∀ y : ℝ, 0 < y → y ≤ y₀ → ∀ n : ℕ, y ^ (-D') ≤ (n:ℝ) →
    ∀ G : SimpleGraph (Fin n), Avoids G H → Sparse G y Finset.univ →
      RestrictionIn G Finset.univ (y^4) (y^D'*n) ∨
      (∃ k : ℕ, 1/y ≤ (k:ℝ) ∧ HomogeneousBlockade G Finset.univ k (y^D'*n)) ∨
      LargePair G Finset.univ (y^D'*n) ((1-b'*y)*n) := by
  obtain ⟨b,D,y₀,h₀,h⟩ := hs
  refine ⟨b,D,min 1 y₀,lt_min zero_lt_one h₀,?_⟩
  intro b' D' hb hd y hy hy₀ n hn G hg hsp
  obtain ⟨hy₁,hy₂⟩ := le_min_iff.mp hy₀
  have hw := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hy hy₁ hd) (Nat.cast_nonneg (α := ℝ) n)
  have hn' := (Real.rpow_le_rpow_of_exponent_ge hy hy₁ (neg_le_neg hd)).trans hn
  rcases h y hy hy₂ n hn' G hg hsp with r|⟨k,hk,B,⟨hB,hd⟩,hh⟩|⟨X,Y,hx,hY,hdis,h₁,h₂,ha⟩
  · exact .inl (Draws.weaken r le_rfl hw)
  · exact .inr (.inl ⟨k,hk,B,⟨fun i => ⟨(hB i).1,(hB i).2.1,hw.trans (hB i).2.2⟩,hd⟩,hh⟩)
  · refine .inr (.inr ⟨X,Y,hx,hY,hdis,hw.trans h₁,?_,ha⟩)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_right hb hy.le) _)
      (Nat.cast_nonneg _)).trans h₂

theorem freeCompl (hg : Avoids G H) : Avoids Gᶜ Hᶜ := by
  rintro ⟨f⟩
  exact hg ⟨Embedding.complEquiv.symm f⟩

theorem restrCompl {X : Finset W} {x w : ℝ} (h : RestrictionIn Gᶜ X x w) :
    RestrictionIn G X x w := by
  obtain ⟨Y,hy,hY,hr⟩ := h
  exact ⟨Y,hy,hY,by simpa [Restricted,or_comm] using hr⟩

theorem homCompl {X : Finset W} {k : ℕ} {w : ℝ} (h : HomogeneousBlockade Gᶜ X k w) :
    HomogeneousBlockade G X k w := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  rcases h with h|h
  · exact .inr fun i j hij u hu v hv => ((G.compl_adj u v).mp (h hij u hu v hv)).2
  · left
    intro i j hij u hu v hv
    by_contra he
    have hne : u ≠ v := fun e => Finset.disjoint_left.mp (hB.2 hij) hu (e.symm ▸ hv)
    exact h hij u hu v hv ((G.compl_adj u v).mpr ⟨hne,he⟩)

/-- Combine the estimates for the two orientations. -/
theorem both [Fintype V] (h : Side H) (h' : Side Hᶜ) : EH H := by
  obtain ⟨b,D,y₀,hy₀,h₁⟩ := sideRaise h
  obtain ⟨c,E,z₀,hz₀,h₂⟩ := sideRaise h'
  let d := max 4 (max b c)
  let M := max 4 (max D E)
  refine lem_3_3 H d M ⟨le_max_left ..,le_max_left ..,min y₀ z₀,lt_min hy₀ hz₀,?_⟩
  intro y hy h₀ n hn G hg S he hsp
  rcases he with rfl|rfl
  · exact h₁ d M ((le_max_left ..).trans (le_max_right ..))
      ((le_max_left ..).trans (le_max_right ..)) y hy (le_min_iff.mp h₀).1 n hn _ hg hsp
  · rcases h₂ d M ((le_max_right ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)) y hy (le_min_iff.mp h₀).2 n hn _ (freeCompl hg)
        hsp with r|⟨k,hk,hk'⟩|hp
    · exact .inl (restrCompl r)
    · exact .inr (.inl ⟨k,hk,homCompl hk'⟩)
    · exact .inr (.inr hp)

/-- A deletion with the EH property gives the sparse orientation. -/
theorem sideOfLeaf [Fintype U] [Fintype V] {p : U} (hf : EH F)
    (hq : ∃ q, F.Adj p q) (ha : AddsLeaf F H p) : Side H := by
  have hc : 2 ≤ Fintype.card U := by
    obtain ⟨q,hq⟩ := hq
    have : Nontrivial U := ⟨p,q,hq.ne⟩
    exact Fintype.one_lt_card
  have hp : 0 < (Fintype.card U:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card U)
  obtain ⟨b,hb⟩ := lem_3_5 F ⟨hf,hc⟩
  refine ⟨2*Fintype.card U,4*b,min 1 (1/(4*Fintype.card U)),by positivity,?_⟩
  intro y hy hy' n hn G hg hs
  have hny : 1 / y ≤ (n:ℝ) := by
    refine le_trans ?_ hn
    have h := Real.rpow_le_rpow_of_exponent_ge hy (le_min_iff.mp hy').1
      (show -(4*b) ≤ -1 by linarith [hb.1])
    rwa [Real.rpow_neg hy.le,Real.rpow_one,← one_div] at h
  exact (lem_3_6 F H p b y n G ⟨hf,hq,ha,hb,hy,(le_min_iff.mp hy').2,hny,hg,hs⟩).imp_right
    Or.inr

end LeafStep
end SixVertexEH
end
end

-- Source Average.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Average
variable {V : Type} {X Y : Finset V} {w : V → V → ℝ} {d : ℝ}

theorem atLeast (f : V → ℝ) (hx : X.Nonempty) :
    ∃ x ∈ X, ∑ y ∈ X, f y ≤ sz X * f x := by
  obtain ⟨x,hx,hh⟩ := Finset.exists_max_image X f hx
  exact ⟨x,hx,(Finset.sum_le_sum hh).trans_eq (by simp [sz])⟩

theorem atMost (f : V → ℝ) (hx : X.Nonempty) :
    ∃ x ∈ X, sz X * f x ≤ ∑ y ∈ X, f y := by
  obtain ⟨x,hx,hh⟩ := Finset.exists_min_image X f hx
  exact ⟨x,hx,le_trans (by simp [sz] : sz X * f x ≤ ∑ _y ∈ X, f x) (Finset.sum_le_sum hh)⟩

/-- Trim a sum of vertex weights without increasing the mean. -/
theorem trimLinear {f : V → ℝ} {k : ℕ} (hs : ∑ x ∈ X, f x ≤ sz X * d) (hk : k ≤ X.card) :
    ∃ Y ⊆ X, Y.card = k ∧ ∑ y ∈ Y, f y ≤ sz Y*d := by
  induction X using Finset.eraseInduction with
  | _ X ih =>
    rcases hk.eq_or_lt with he|hl
    · exact ⟨X,Finset.Subset.refl _,he.symm,hs⟩
    have hx := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hl)
    obtain ⟨x,hx',h⟩ := atLeast f hx
    have he : sz (X.erase x) + 1 = sz X := by
      unfold sz
      exact_mod_cast Finset.card_erase_add_one hx'
    have ht : ∑ y ∈ X.erase x, f y ≤ sz (X.erase x)*d := by
      apply le_of_mul_le_mul_left _ (Count.pos hx)
      have h₁ := mul_le_mul_of_nonneg_left hs (Count.nn (X.erase x))
      have h₂ := Finset.sum_erase_add _ f hx'
      rw [← he,← h₂] at h h₁
      rw [← he]
      linarith
    obtain ⟨Y,hy,hc,hh⟩ := ih x hx' ht (by rw [Finset.card_erase_of_mem hx'];omega)
    exact ⟨Y,hy.trans (Finset.erase_subset ..),hc,hh⟩

/-- Ordered weight, with diagonal terms included. -/
def total (w : V → V → ℝ) (X : Finset V) : ℝ :=
  ∑ u ∈ X, ∑ v ∈ X, w u v

theorem remove {x : V} (hx : x ∈ X) (h : w x x = 0) :
    total w (X.erase x) + ((∑ y ∈ X, w x y) + ∑ y ∈ X, w y x) = total w X := by
  unfold total
  have hcol : ∑ y ∈ X, w y x = ∑ y ∈ X.erase x, w y x := by
    simpa [h] using (Finset.sum_erase_add X (fun y => w y x) hx).symm
  rw [hcol,add_comm (∑ y ∈ X, w x y),← add_assoc,← Finset.sum_add_distrib]
  simp only [Finset.sum_erase_add _ _ hx]

/-- Greedy deletion of a vertex of maximum incident weight. -/
theorem trimPairs {k : ℕ} (hdiag : ∀ x, w x x = 0) (hd : 0 ≤ d)
    (ht : total w X ≤ d * sz X^2) (hk : 1 ≤ k) (hk' : k ≤ X.card) :
    ∃ Y ⊆ X, Y.card = k ∧ total w Y ≤ d * sz Y^2 := by
  induction X using Finset.eraseInduction with
  | _ X ih =>
    rcases hk'.eq_or_lt with he|hl
    · exact ⟨X,Finset.Subset.refl _,he.symm,ht⟩
    have hx := Finset.card_pos.mp (hk.trans hl.le)
    let f := fun x => (∑ y ∈ X, w x y) + ∑ y ∈ X, w y x
    obtain ⟨x,hx',h⟩ := atLeast f hx
    have he : sz (X.erase x) + 1 = sz X := by
      unfold sz
      exact_mod_cast Finset.card_erase_add_one hx'
    have hh : 2*total w X ≤ sz X * f x := by
      have hsum : ∑ x ∈ X, f x = 2*total w X := by
        unfold f total
        rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun x y => w y x),two_mul]
      rwa [← hsum]
    have htwo : 2 ≤ sz X := by
      unfold sz
      exact_mod_cast (by omega : 2 ≤ X.card)
    have hcost : total w (X.erase x) ≤ d * sz (X.erase x)^2 := by
      apply le_of_mul_le_mul_left _ (Count.pos hx)
      have hc : total w (X.erase x) + f x = total w X := remove hx' (hdiag x)
      have h₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr htwo)
      have h₂ := congrArg (fun s => sz X*s) hc
      rw [show sz (X.erase x) = sz X - 1 by linarith]
      linarith [mul_nonneg (Count.nn X) hd]
    obtain ⟨Y,hy,hc,h'⟩ := ih x hx' hcost (by rw [Finset.card_erase_of_mem hx'];omega)
    exact ⟨Y,hy.trans (Finset.erase_subset ..),hc,h'⟩

end SixVertexEH.Average
end
end

-- Source Cover.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Cover
variable {V : Type} {G : SimpleGraph V} {X Y Z S : Finset V}

/-- The private neighbors of x among columns Y for a chosen set S of rows. -/
def priv (G : SimpleGraph V) (Y S : Finset V) (x : V) : Finset V :=
  Y.filter (fun y => G.Adj x y ∧ ∀ z ∈ S, z ≠ x → ¬ G.Adj z y)

/-- Columns left uncovered by S. -/
def rest (G : SimpleGraph V) (Y S : Finset V) : Finset V :=
  Y.filter fun y => ∀ x ∈ S, ¬ G.Adj x y

theorem privMono {S T : Finset V} (h : S ⊆ T) (x : V) :
    priv G Y T x ⊆ priv G Y S x := by
  intro y hy
  obtain ⟨hy,h₁,h₂⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hy,h₁,fun z hz => h₂ z (h hz)⟩

theorem privDisjoint {x z : V} (hz : z ∈ S) (hne : x ≠ z) :
    Disjoint (priv G Y S x) (priv G Y S z) := by
  apply Finset.disjoint_left.mpr
  intro y hx hy
  exact (Finset.mem_filter.mp hx).2.2 z hz hne.symm (Finset.mem_filter.mp hy).2.1

theorem lost {d : ℝ} (hs : S ⊆ X) (hd : ∀ x ∈ X, (degIn G x Y:ℝ) ≤ d) :
    sz Y ≤ sz (rest G Y S) + sz S * d := by
  have hc : Y ⊆ rest G Y S ∪ S.biUnion (fun x => trace G x Y) := by
    intro y hy
    by_cases h : ∀ x ∈ S, ¬ G.Adj x y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,h⟩)
    push Not at h
    obtain ⟨x,hx,he⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,he⟩⟩)
  refine (Count.mono hc).trans ((Count.unionBound ..).trans (add_le_add_right ?_ _))
  exact (Count.biBound ..).trans ((Count.sumDegree G S Y).symm.le.trans (Count.upperSubset hs hd))

/-- At an optimum each chosen row has at least c private neighbors.
Every row has at most c neighbors in the residual set. -/
theorem optimize (G : SimpleGraph V) (X Y : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    ∃ S ⊆ X, (∀ x ∈ S, c ≤ sz (priv G Y S x)) ∧
      ∀ x ∈ X, (degIn G x (rest G Y S):ℝ) ≤ c := by
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image X.powerset
    (fun T => sz (rest G Y T) + c * sz T) (Finset.powerset_nonempty _)
  have hs := Finset.mem_powerset.mp hS
  refine ⟨S,hs,?_,?_⟩
  · intro x hx
    have h := hmin (S.erase x) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs))
    have hsub : rest G Y (S.erase x) ⊆ rest G Y S ∪ priv G Y S x := by
      intro y hy
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      by_cases ha : G.Adj x y
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hy,ha,fun z hz hzx => he z (Finset.mem_erase.mpr ⟨hzx,hz⟩)⟩)
      · apply Finset.mem_union_left _
        refine Finset.mem_filter.mpr ⟨hy,?_⟩
        intro z hz
        by_cases hzx : z = x
        · rwa [hzx]
        exact he z (Finset.mem_erase.mpr ⟨hzx,hz⟩)
    have hsz : sz (S.erase x) + 1 = sz S := by
      unfold sz
      exact_mod_cast Finset.card_erase_add_one hx
    rw [← hsz] at h
    linarith [(Count.mono hsub).trans (Count.unionBound ..)]
  · intro x hx
    by_cases hxs : x ∈ S
    · have he : trace G x (rest G Y S) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
        exact (Finset.mem_filter.mp hy).2 x hxs he
      simpa [degIn,he] using hc
    have h := hmin (insert x S) (Finset.mem_powerset.mpr (Finset.insert_subset hx hs))
    have he : rest G Y (insert x S) = rest G Y S \ trace G x (rest G Y S) := by
      ext y
      simp only [rest,trace,Finset.mem_filter,Finset.forall_mem_insert,Finset.mem_sdiff]
      tauto
    have hsz : sz (insert x S) = sz S + 1 := by
      simp [sz,hxs]
    rw [he,Count.sub (Count.traceSub ..),hsz] at h
    change sz (trace G x (rest G Y S)) ≤ c
    linarith

/-- If too few rows qualify, the covered mass and the next residual budget
fit inside the current square-root bound. -/
theorem drop {M d t : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ d) (ht : t^2*d < 2*M) :
    t*d + 8*Real.sqrt (M*(d/2)) ≤ 8*Real.sqrt (M*d) := by
  have h₁ : t*d ≤ 2*Real.sqrt (M*d) := by
    have h : (t*d/2)^2 ≤ M*d := by nlinarith [mul_le_mul_of_nonneg_right ht.le hd]
    linarith [Real.le_sqrt_of_sq_le h]
  have h₂ : Real.sqrt (M*(d/2)) ≤ 3/4 * Real.sqrt (M*d) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  linarith

/-- Deterministic selection by successive optimization. The premise on every
large residual is either a covering condition or a density bound. -/
theorem chooseRows {M Δ b δ : ℝ} (hδ : 0 ≤ δ)
    (hM : 0 < M) (hd : 0 ≤ Δ)
    (hbig : b + 8*Real.sqrt (M*Δ) < sz Y)
    (hdeg : ∀ x ∈ X, (degIn G x Y:ℝ) ≤ Δ)
    (hcov : ∀ Z ⊆ Y, b < sz Z → ∃ x ∈ X, δ < (degIn G x Z:ℝ)) :
    ∃ S ⊆ X, ∃ d : ℝ, δ < d ∧ d ≤ Δ ∧ 2*M ≤ sz S^2*d ∧
      ∀ x ∈ S, d/2 ≤ sz (priv G Y S x) := by
  induction Y using Finset.strongInductionOn generalizing Δ with
  | _ Y ih =>
    obtain ⟨x,hx,hx'⟩ := hcov Y (Finset.Subset.refl _) (by linarith [Real.sqrt_nonneg (M*Δ)])
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image X (fun v => (degIn G v Y:ℝ)) ⟨x,hx⟩
    let d : ℝ := degIn G v Y
    have hd' : δ < d := hx'.trans_le (hmax x hx)
    have hpos : 0 < d := hδ.trans_lt hd'
    have hdΔ : d ≤ Δ := hdeg _ hv
    obtain ⟨S,hs,hpriv,hrest⟩ := optimize G X Y (show 0 ≤ d/2 by positivity)
    by_cases h : 2*M ≤ sz S^2*d
    · exact ⟨S,hs,d,hd',hdΔ,h,hpriv⟩
    let Z := rest G Y S
    have hz : Z ⊆ Y := Finset.filter_subset _ _
    have hn : Z ≠ Y := by
      intro he
      have h := hrest v hv
      change (degIn G v Z:ℝ) ≤ d/2 at h
      rw [he] at h
      change d ≤ d/2 at h
      linarith
    have hbig' : b + 8*Real.sqrt (M*(d/2)) < sz Z := by
      have h₁ := lost hs (show ∀ x ∈ X, (degIn G x Y:ℝ) ≤ d from hmax)
      have h₂ := drop hM.le hpos.le (lt_of_not_ge h)
      have h₃ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdΔ hM.le)
      unfold Z
      linarith
    obtain ⟨T,ht,c,hc,hc',hT,hcT⟩ :=
      ih Z (hz.ssubset_of_ne hn) (by positivity : 0 ≤ d/2) hbig' hrest
        (fun W hw => hcov W (hw.trans hz))
    exact ⟨T,ht,c,hc,by linarith,hT,fun x hx => (hcT x hx).trans
      (Count.mono (Finset.filter_subset_filter _ hz))⟩

theorem covered {M Δ : ℝ} (hcov : ∀ y ∈ Y, ∃ x ∈ X, G.Adj y x)
    (hd : 0 ≤ Δ) (hdeg : ∀ x ∈ X, (degIn G x Y:ℝ) ≤ Δ) (hM : Δ < M) :
    sz Y ≤ 8 * Real.sqrt (M*Δ) ∨
    ∃ S ⊆ X, 2 ≤ S.card ∧ ∀ x ∈ S, M / sz S ^ 2 ≤ sz (priv G Y S x) := by
  by_cases h : sz Y ≤ 8 * Real.sqrt (M*Δ)
  · exact .inl h
  have hc : ∀ Z ⊆ Y, 0 < sz Z → ∃ x ∈ X, 0 < (degIn G x Z:ℝ) := by
    intro Z hz hz'
    obtain ⟨y,hy⟩ := Count.nonempty hz'
    obtain ⟨x,hx,he⟩ := hcov y (hz hy)
    exact ⟨x,hx,Count.pos (X := trace G x Z) ⟨y,Finset.mem_filter.mpr ⟨hy,he.symm⟩⟩⟩
  obtain ⟨S,hs,d,hd',hdΔ,ht,hpriv⟩ :=
    chooseRows le_rfl (hd.trans_lt hM) hd (by linarith) hdeg hc
  have hh : 1 < sz S := by
    by_contra! h
    have h₁ : sz S^2 ≤ 1 := by nlinarith [Count.nn S]
    nlinarith
  have hh' : 1 < S.card := by unfold sz at hh; exact_mod_cast hh
  refine .inr ⟨S,hs,hh',fun x hx => le_trans ?_ (hpriv x hx)⟩
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < sz S) 2)]
  linarith

end Cover

/-- Lemma 5.1. Cover by bounded-degree vertices or extract many private neighbors. -/
theorem lem_5_1 {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (Δ M : ℝ)
    (hyp : Disjoint X Y ∧
      (∀ y ∈ Y, ∃ x ∈ X, G.Adj y x) ∧
      0 ≤ Δ ∧
      (∀ x ∈ X, (degIn G x Y : ℝ) ≤ Δ) ∧
      Δ < M) :
    sz Y ≤ 160 * Real.sqrt (M * Δ) ∨
    ∃ S ⊆ X, 2 ≤ S.card ∧ ∀ x ∈ S, M / sz S ^ 2 ≤
      sz (Y.filter (fun y => G.Adj x y ∧ ∀ z ∈ S, z ≠ x → ¬ G.Adj z y)) := by
  obtain ⟨_,hc,hd,hdeg,hM⟩ := hyp
  rcases Cover.covered hc hd hdeg hM with h|h
  · left; linarith [Real.sqrt_nonneg (M*Δ)]
  · obtain ⟨S,hs,hS,h⟩ := h
    refine .inr ⟨S,hs,hS,fun x hx => (h x hx).trans_eq ?_⟩
    exact congrArg sz (Finset.filter_congr_decidable ..)

end SixVertexEH
end
end

-- Source Extract.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Extract
variable {V : Type} {J : SimpleGraph V} {X Y Z B U N S : Finset V} {x y M d : ℝ}

theorem trim {S : Finset V} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/4)
    (hM : 0 < M) (h₁ : x^2*M/2 < d) (h₂ : d ≤ y^2*M) (h₃ : 2*M ≤ sz S^2*d) :
    ∃ T ⊆ S, 1/y ≤ sz T ∧ sz T ≤ 1/x^2 ∧ M / sz T ^ 2 ≤ d/2 := by
  have hyp : 0 < y := hx.trans_le hxy
  have hs : 1/y ≤ sz S := by
    have h : 2 ≤ (sz S*y)^2 := by
      apply le_of_mul_le_mul_right _ hM
      exact h₃.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring))
    rw [div_le_iff₀ hyp]
    nlinarith [mul_nonneg (Count.nn S) hyp.le]
  have hh : ∀ T : Finset V, 1/y ≤ sz T → 2*M ≤ sz T^2*d → M / sz T ^ 2 ≤ d/2 := by
    intro T ht h
    rw [div_le_iff₀ (pow_pos ((by positivity : 0 < 1/y).trans_le ht) 2)]
    linarith
  by_cases h : sz S ≤ 1/x^2
  · exact ⟨S,Finset.Subset.refl _,hs,h,hh S hs h₃⟩
  let k := ⌈2/x⌉₊
  have hk : 2/x ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 1/x^2 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/x)).le.trans ?_
    field_simp
    nlinarith
  have hl : 1/y ≤ (k:ℝ) := by
    refine le_trans ?_ hk
    rw [div_le_div_iff₀ hyp hx]
    linarith
  have hk' : k ≤ S.card := by
    have hh : (k:ℝ) ≤ S.card := hu.trans (le_of_not_ge h)
    exact_mod_cast hh
  obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq hk'
  have he : sz T = k := by rw [sz,hc]
  refine ⟨T,ht,by rwa [he],by rwa [he],hh T (by rwa [he]) ?_⟩
  rw [he]
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ((div_le_iff₀ hx).mp hk) 2
  have h₅ := mul_le_mul_of_nonneg_right h₄ hM.le
  have h₆ := mul_le_mul_of_nonneg_left h₁.le (sq_nonneg (k:ℝ))
  linarith

theorem select (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2^10)
    (hu : 0 < sz U) (hb : 0 < sz B)
    (hr : ∀ u ∈ U, (degIn J u B:ℝ) ≤ y^2*sz B)
    (hc : ∀ v ∈ B, x^2*sz U ≤ (degIn J v U:ℝ)) :
    ∃ T ⊆ U, 1/y ≤ sz T ∧ sz T ≤ 1/x^2 ∧
      ∀ u ∈ T, sz B / sz T^2 ≤ sz (Cover.priv J B T u) := by
  have hyp : 0 < y := hx.trans_le hxy
  have hcov : ∀ Z ⊆ B, sz B / 2 < sz Z →
      ∃ u ∈ U, x^2*sz B/2 < (degIn J u Z:ℝ) := by
    intro Z hz hZ
    by_contra! hn
    have h₁ := Count.lower (G := J) (X := Z) (Y := U) (fun z h => hc z (hz h))
    rw [Count.swap] at h₁
    have h₂ := h₁.trans (Count.upper hn)
    linarith [mul_lt_mul_of_pos_right hZ (show 0 < x^2*sz U by positivity)]
  have hbig : sz B/2 + 8*Real.sqrt (sz B * (y^2*sz B)) < sz B := by
    rw [show sz B * (y^2*sz B) = (y*sz B)^2 by ring,Real.sqrt_sq (by positivity)]
    nlinarith
  obtain ⟨S,hs,d,h₁,h₂,h₃,hpriv⟩ :=
    Cover.chooseRows (by positivity) hb (by positivity) hbig hr hcov
  obtain ⟨T,ht,hT₁,hT₂,hT₃⟩ := trim hx hxy (by linarith) hb h₁ h₂ h₃
  exact ⟨T,ht.trans hs,hT₁,hT₂,fun u hu =>
    hT₃.trans ((hpriv u (ht hu)).trans (Count.mono (Cover.privMono ht u)))⟩

theorem memPriv {u v : V} (h : v ∈ Cover.priv J B S u) :
    v ∈ B ∧ J.Adj u v ∧ ∀ z ∈ S, z ≠ u → ¬ J.Adj z v := Finset.mem_filter.mp h

/-- The private columns are the teeth, the rows are the handles. -/
theorem makeComb [Fintype V] {r : V} (hU : ∀ u ∈ U, r ≠ u ∧ ¬ J.Adj r u)
    (hB : Full J r B) (hM : 0 < M) (hm : M ≤ sz B)
    (hs : S ⊆ U) (ht : 0 < sz S)
    (hp : ∀ u ∈ S, sz B / sz S^2 ≤ sz (Cover.priv J B S u)) :
    ∃ (C : Fin S.card → Finset V) (e : Fin S.card → V) (r : V),
      RootedComb J Finset.univ C e r (M / sz S^2) := by
  let i : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e := fun j => (i j).val
  have he : Function.Injective e := Subtype.val_injective.comp i.injective
  have hem (j) : e j ∈ S := (i j).property
  let C := fun j => Cover.priv J B S (e j)
  have hC (j) : Full J r (C j) := fun z hz => hB z (memPriv hz).1
  have hw (j) : M / sz S^2 ≤ sz (C j) :=
    (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans (hp _ (hem j))
  refine ⟨C,e,r,⟨?_,?_⟩,⟨he,?_⟩,Finset.mem_univ _,?_⟩
  · exact fun j => ⟨Finset.subset_univ _,Count.nonempty ((by positivity : 0 < M / sz S^2).trans_le
      (hw j)),hw j⟩
  · exact fun j k hjk => Cover.privDisjoint (hem k) (he.ne hjk)
  · intro j k
    refine ⟨fun hj => (hU _ (hs (hem j))).2 (hC k _ hj),?_⟩
    intro v hv
    obtain ⟨_,ha,hb⟩ := memPriv hv
    refine ⟨fun h => ?_,?_⟩
    · by_contra hne
      exact hb _ (hem j) (he.ne hne) h
    · rintro rfl; exact ha
  · intro j
    obtain ⟨hne,hna⟩ := hU _ (hs (hem j))
    exact ⟨Finset.mem_univ _,hne,hna,fun hr => (hC j _ hr).ne rfl,hC j⟩

theorem rowPool [Fintype V] {n : ℕ} {J : SimpleGraph V} {r : V} {N' : Finset V}
    (hnv : Fintype.card V = n)
    (hy : 0 < y) (hy' : y ≤ 1/2^10) (hn : 1 / y^4 ≤ (n:ℝ))
    (hsp : Sparse J (y^3) Finset.univ)
    (hN : N' = trace J r Finset.univ)
    (hbig : 2*y^4*n < sz N') :
    ∃ U : Finset V, (1-3*y)*n ≤ sz U ∧
      (∀ u ∈ U, r ≠ u ∧ ¬ J.Adj r u) ∧
      ∀ u ∈ U, (degIn J u N':ℝ) ≤ y^2*sz N'/2 := by
  have hNp : 0 < sz N' := (by positivity : 0 ≤ 2*y^4*n).trans_lt hbig
  have hdeg (v : V) : (degIn J v Finset.univ:ℝ) ≤ y^3*n := by
    simpa [sz,hnv] using hsp v (Finset.mem_univ _)
  have hb : (cross J Finset.univ N':ℝ) ≤ (2*y*n)*(y^2*sz N'/2) := by
    rw [Count.swap]
    exact (Count.upper (fun v _ => hdeg v)).trans_eq (by ring)
  obtain ⟨A,_,hA,hD⟩ := Count.truncate (by positivity) hb
  rw [Count.univ,hnv] at hA
  refine ⟨A \ insert r N',?_,?_,fun u hu => hD u (Finset.mem_sdiff.mp hu).1⟩
  · have he : sz (insert r N') ≤ sz N' + 1 := by
      unfold sz
      exact_mod_cast Finset.card_insert_le r N'
    have hs : sz A ≤ sz (A \ insert r N') + sz (insert r N') := by
      exact (Count.mono (show A ⊆ (A \ insert r N') ∪ insert r N' from
        fun a h => by
          by_cases ht : a ∈ insert r N'
          · exact Finset.mem_union_right _ ht
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,ht⟩))).trans (Count.unionBound ..)
    have hle : sz N' ≤ y^3*n := by rw [hN]; exact hdeg r
    have hsmall : y^3 + y^4 ≤ y := by
      have h₁ : y^2 ≤ y/2 := by nlinarith
      have h₂ : y^3 ≤ y^2 := by nlinarith
      have h₃ : y^4 ≤ y^3 := by nlinarith
      linarith
    have hn' := (div_le_iff₀ (by positivity)).mp hn
    linarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n)]
  · intro u hu
    have h := (Finset.mem_sdiff.mp hu).2
    simpa [hN,trace,ne_comm] using h

end Extract

/-- Lemma 4.5. From sparsity obtain stronger sparsity, a large pair with a
one-sided degree bound, or a rooted comb. -/
theorem lem_4_5 (x y : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 0 < x ∧
      x ≤ y ∧
      y ≤ 1 / 2 ^ 10 ∧
      1 / y ^ 4 ≤ (n : ℝ) ∧
      Sparse J (y ^ 3) Finset.univ) :
    Sparse J (2 * y ^ 4) Finset.univ ∨
    (∃ X Y : Finset (Fin n), Disjoint X Y ∧ y ^ 4 * n ≤ sz X ∧
      (1 - 4 * y) * n ≤ sz Y ∧ ∀ v ∈ Y, (degIn J v X : ℝ) ≤ x * sz X) ∨
    ∃ T : ℕ, 1 / y ≤ (T : ℝ) ∧ (T : ℝ) ≤ 1 / x ^ 2 ∧
      ∃ (C : Fin T → Finset (Fin n)) (e : Fin T → Fin n) (r : Fin n),
        RootedComb J Finset.univ C e r (y ^ 4 * n / (T : ℝ) ^ 2) := by
  obtain ⟨hx,hxy,hy,hn,hsp⟩ := hyp
  have hyp := hx.trans_le hxy
  by_cases hh : Sparse J (2*y^4) Finset.univ
  · exact .inl hh
  right
  unfold Sparse at hh
  push Not at hh
  obtain ⟨r,_,hr⟩ := hh
  rw [Count.univ,Fintype.card_fin] at hr
  let N := trace J r Finset.univ
  have hN : 2*y^4*n < sz N := hr
  have hnp : 0 < (n:ℝ) := (by positivity : 0 < 1/y^4).trans_le hn
  obtain ⟨U,hu,hU,hd⟩ := Extract.rowPool (r := r) (Fintype.card_fin n) hyp hy hn hsp (show N = _ from rfl) hN
  have hUp : 0 < sz U := (mul_pos (by linarith : 0 < 1-3*y) hnp).trans_le hu
  let X := N.filter (fun v => (degIn J v U:ℝ) ≤ x^2*sz U)
  have hX : X ⊆ N := Finset.filter_subset _ _
  by_cases h : y^4*n ≤ sz X
  · left
    have hXp := (by positivity : 0 < y^4*n).trans_le h
    have hb : (cross J U X:ℝ) ≤ (x*sz U)*(x*sz X) := by
      rw [Count.swap]
      exact (Count.upper (G := J) (X := X) (Y := U)
        (fun v hv => (Finset.mem_filter.mp hv).2)).trans_eq (by ring)
    obtain ⟨Y,hY,hs,hh⟩ := Count.truncate (by positivity) hb
    refine ⟨X,Y,?_,h,?_,hh⟩
    · exact Finset.disjoint_left.mpr fun v hv hy => (hU v (hY hy)).2
        (Finset.mem_filter.mp (hX hv)).2
    · have hu' : sz U ≤ (n:ℝ) := by simpa [sz] using Count.mono (Finset.subset_univ U)
      linarith [mul_le_mul_of_nonneg_right hxy hnp.le,mul_le_mul_of_nonneg_left hu' hx.le]
  right
  let B := N \ X
  have hB : B ⊆ N := Finset.sdiff_subset
  have hb : sz B = sz N - sz X := by
    unfold B sz
    rw [Finset.card_sdiff_of_subset hX,Nat.cast_sub (Finset.card_le_card hX)]
  have hb' : y^4*n ≤ sz B := by linarith
  have hbp := (by positivity : 0 < y^4*n).trans_le hb'
  have hd' (u) (hu : u ∈ U) : (degIn J u B:ℝ) ≤ y^2*sz B := by
    refine (Count.degMono J u hB).trans ((hd u hu).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (by linarith : sz N ≤ 2*sz B) (sq_nonneg y)]
  have hc (v) (hv : v ∈ B) : x^2*sz U ≤ (degIn J v U:ℝ) := by
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩))
  obtain ⟨S,hs,h₁,h₂,hp⟩ := Extract.select hx hxy hy hUp hbp hd' hc
  exact ⟨S.card,h₁,h₂,Extract.makeComb hU (fun v hv => (Finset.mem_filter.mp (hB hv)).2)
    (by positivity : 0 < y^4*n) hb' hs ((by positivity : 0 < 1/y).trans_le h₁) hp⟩

end SixVertexEH
end
end

-- Source Pentagon.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH

/-- For a pattern with distinct neighborhoods, reflection and preservation of
adjacency already force injectivity. -/
theorem inducedOfRows {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    (h : ∀ i j, (∀ k, H.Adj i k ↔ H.Adj j k) → i = j)
    (f : U → V) (hf : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) :
    Nonempty (H ↪g G) := by
  refine ⟨⟨⟨f,?_⟩,fun {i j} => hf i j⟩⟩
  intro i j he
  apply h
  intro k
  rw [← hf,← hf,he]

namespace Pentagon
open Bootstrap
variable {V : Type} {G : SimpleGraph V} {a b c d e : V} {r : ℕ} {M : ℝ}

theorem freeCompl (h : Avoids G (cycleGraph 5)) : Avoids Gᶜ (cycleGraph 5) := by
  let i : cycleGraph 5 ↪g (cycleGraph 5)ᶜ :=
    ⟨⟨![0,2,4,1,3], by
      change ∀ ⦃u v : Fin 5⦄, (![0,2,4,1,3] : Fin 5 → Fin 5) u = ![0,2,4,1,3] v → u = v
      decide⟩, by
      change ∀ ⦃u v : Fin 5⦄, (cycleGraph 5)ᶜ.Adj (![0,2,4,1,3] u) (![0,2,4,1,3] v) ↔
        (cycleGraph 5).Adj u v
      simp only [compl_adj,cycleGraph_adj]
      decide⟩
  rintro ⟨f⟩
  have f' := Embedding.complEquiv f
  rw [compl_compl] at f'
  exact h ⟨f'.comp i⟩

theorem hole (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hce : ¬ G.Adj c e) :
    Nonempty (cycleGraph 5 ↪g G) := by
  refine inducedOfRows ?_ ![a,b,c,d,e] ?_
  · simp only [cycleGraph_adj]; decide +kernel
  · intro i j
    have hca : ¬ G.Adj c a := fun h => hac h.symm
    have hda : ¬ G.Adj d a := fun h => had h.symm
    have hdb : ¬ G.Adj d b := fun h => hbd h.symm
    have heb : ¬ G.Adj e b := fun h => hbe h.symm
    have hec : ¬ G.Adj e c := fun h => hce h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hab,hbc,hcd,hde,hea,hab.symm,hbc.symm,hcd.symm,hde.symm,hea.symm,hac,had,
        hbd,hbe,hce,hca,hda,hdb,heb,hec,cycleGraph_adj] <;> decide

/-- The product bound is already known at smaller product. -/
def Smaller (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (m : ℕ) (K : SimpleGraph (Fin m)), Nonempty (K ↪g G) →
    prodNum K < prodNum G → m ≤ prodNum K ^ (r+2)

theorem noBlocks [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hM : (prodNum G:ℝ)^(r+2) < 2^r*M) (hm : 0 < M)
    (hsmall : Smaller G r) :
    ¬ HomogeneousBlockade G Finset.univ k (M/(k:ℝ)^2) := by
  intro hb
  obtain ⟨m,K,he,hm',hw,hk'⟩ := blockProduct (by omega : 0 < k) hb
  have : Nonempty (Fin m) := ⟨⟨0,hm'⟩⟩
  have hlt : prodNum K < prodNum G := by
    have hp := prodPos K
    exact lt_of_lt_of_le (by nlinarith) hk'
  have h₁ : (m:ℝ) ≤ (prodNum K:ℝ)^(r+2) := by exact_mod_cast hsmall _ _ he hlt
  have h₂ : (k:ℝ)*prodNum K ≤ prodNum G := by exact_mod_cast hk'
  have hk'' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)] at hw
  apply hM.not_ge
  calc
    _ ≤ (k:ℝ)^r*M := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hk'' _) hm.le
    _ ≤ (k:ℝ)^r*((prodNum K:ℝ)^(r+2)*(k:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))) (by positivity)
    _ = ((k:ℝ)*prodNum K)^(r+2) := by rw [mul_pow,pow_add (k:ℝ)];ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h₂ _

/-- A local size estimate, in a form using natural powers only. -/
theorem charge {p q m : ℝ} (hp : 2 ≤ p) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hM : 65536*p^(r+2) ≤ 2^r*M) (hd : 4096*m ≤ M)
    (hs : q < p → m ≤ q^(r+2)) :
    2*(m + 8*Real.sqrt (M*m))*p ≤ M*q := by
  have hp' : 0 < p := by linarith
  have hM' : 0 ≤ M := by linarith
  have h : 1024*p^2*m ≤ M*q^2 := by
    by_cases hq' : 2*q ≤ p
    · have hs' := hs (by linarith)
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
      calc
        _ ≤ 2^r*(1024*p^2*q^(r+2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (by positivity)) (by positivity)
        _ = (2*q)^r*(1024*p^2*q^2) := by rw [mul_pow,pow_add q];ring
        _ ≤ p^r*(1024*p^2*q^2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' _) (by positivity)
        _ = 1024*p^(r+2)*q^2 := by rw [pow_add p];ring
        _ ≤ 2^r*(M*q^2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ p^(r+2) by positivity]) (sq_nonneg _)
    · have h₁ : p^2 ≤ 4*q^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₁ hm,mul_le_mul_of_nonneg_right hd (sq_nonneg q)]
  have h₁ : m ≤ Real.sqrt (M*m) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h₂ : 32 * p * Real.sqrt (M*m) ≤ M*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hM']
  nlinarith [mul_le_mul_of_nonneg_right h₁ hp'.le,
    show 0 ≤ p * Real.sqrt (M*m) by positivity]

theorem privateInfo {I Y : Finset V} {a x : V} (h : x ∈ Cover.priv G Y I a) :
    x ∈ Y ∧ G.Adj a x ∧ ∀ z ∈ I, z ≠ a → ¬ G.Adj z x := Finset.mem_filter.mp h

/-- An edge between two private neighborhoods closes a pentagon through the root. -/
theorem smallLayer [Fintype V] {I Y : Finset V} {v : V} {d : ℝ}
    (hfree : Avoids G (cycleGraph 5))
    (hroot : ∀ u ∈ I, u = v ∨ G.Adj v u)
    (hfar : EmptyTo G v Y) (hi : G.IsIndepSet I)
    (hc : ∀ y ∈ Y, ∃ u ∈ I, G.Adj y u)
    (hd : 0 ≤ d) (hdeg : ∀ u ∈ I, (degIn G u Y:ℝ) ≤ d) (hd' : d < M)
    (hno : ∀ k : ℕ, 2 ≤ k → ¬ HomogeneousBlockade G Finset.univ k (M/(k:ℝ)^2)) :
    sz Y ≤ 8 * Real.sqrt (M*d) := by
  rcases Cover.covered hc hd hdeg hd' with h|⟨S,hs,hS,hpriv⟩
  · exact h
  exfalso
  let i : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e := fun j => (i j).val
  have he : Function.Injective e := Subtype.val_injective.comp i.injective
  have hem (j) : e j ∈ S := (i j).property
  let C := fun j => Cover.priv G Y S (e j)
  have hp : 0 < sz S := Count.pos (Finset.card_pos.mp (by omega))
  have hm : 0 < M := hd.trans_lt hd'
  apply hno S.card hS
  refine ⟨C,⟨fun j => ⟨Finset.subset_univ _,?_,hpriv _ (hem j)⟩,
    fun j k hjk => Cover.privDisjoint (hem k) (he.ne hjk)⟩,.inr ?_⟩
  · exact Count.nonempty ((by positivity : 0 < M / sz S^2).trans_le (hpriv _ (hem j)))
  · intro j k hjk x hx y hy hxy
    obtain ⟨hx,hx',hx''⟩ := privateInfo hx
    obtain ⟨hy,hy',hy''⟩ := privateInfo hy
    have hvj := (hroot _ (hs (hem j))).resolve_left (fun h => hfar x hx (h ▸ hx'))
    have hvk := (hroot _ (hs (hem k))).resolve_left (fun h => hfar y hy (h ▸ hy'))
    exact hfree (hole hvj hx' hxy hy'.symm hvk.symm (hfar _ hx) (hfar _ hy)
      (hy'' _ (hem j) (he.ne hjk)) (hi (hs (hem j)) (hs (hem k)) (he.ne hjk))
      (fun h => hx'' _ (hem k) (he.ne hjk.symm) h.symm))

/-- Bound the cost of deleting a closed neighborhood and its exterior layer
by a stable set in the neighborhood. -/
theorem takeStable [Fintype V] (hp : 2 ≤ prodNum G)
    (hM : 65536*(prodNum G:ℝ)^(r+2) ≤ 2^r*M) (hm : 0 < M)
    (hsmall : Smaller G r) (D : Finset V) (hd : 4096*sz D ≤ M) :
    ∃ I ⊆ D, G.IsIndepSet I ∧
      2*(sz D + 8*Real.sqrt (M*sz D))*prodNum G ≤ M*(sz I*G.cliqueNum) := by
  obtain ⟨K,f,hf⟩ := realise G D
  obtain ⟨C,hC⟩ := K.exists_isNIndepSet_indepNum
  let I := C.map f.toEmbedding
  have hI : I ⊆ D := by
    rw [← hf]
    exact Finset.map_subset_map.mpr (Finset.subset_univ C)
  have he : sz I = K.indepNum := by simp [sz,I,hC.card_eq]
  refine ⟨I,hI,?_,?_⟩
  · intro a ha b hb hn hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    exact hC.isIndepSet hx hy (fun h => hn (congrArg _ h)) (f.map_adj_iff.mp hab)
  · have hs : (prodNum K:ℝ) < prodNum G → sz D ≤ (prodNum K:ℝ)^(r+2) := by
      intro h
      unfold sz
      exact_mod_cast hsmall _ _ ⟨f⟩ (Nat.cast_lt.mp h)
    have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
    apply (charge hp' (Nat.cast_nonneg _) (Count.nn D) hM hd hs).trans
    apply mul_le_mul_of_nonneg_left _ hm.le
    rw [he,prodNum,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cliqueNum_le_embedding f)) (Nat.cast_nonneg _)

theorem stableUnion {I T : Finset V} (hi : G.IsIndepSet I) (ht : G.IsIndepSet T)
    (ha : Anticomplete G I T) : G.IsIndepSet (↑(I ∪ T) : Set V) := by
  intro x hx y hy hn
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact hi hx hy hn
  · exact ha x hx y hy
  · exact fun h => ha y hy x hx h.symm
  · exact ht hx hy hn

/-- The union of the selected stable sets pays for every vertex removed. -/
theorem sweep [Fintype V] (hfree : Avoids G (cycleGraph 5)) (hp : 2 ≤ prodNum G)
    (hM : 65536*(prodNum G:ℝ)^(r+2) ≤ 2^r*M) (hm : 0 < M)
    (hsmall : Smaller G r)
    (hno : ∀ k : ℕ, 2 ≤ k → ¬ HomogeneousBlockade G Finset.univ k (M/(k:ℝ)^2))
    (X : Finset V) (hX : ∀ v ∈ X, 4096*((degIn G v X:ℝ)+1) ≤ M) :
    ∃ I ⊆ X, G.IsIndepSet I ∧ 2*sz X*prodNum G ≤ M*(sz I*G.cliqueNum) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hx : X.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx]
      exact ⟨∅,Finset.empty_subset _,by simp [IsIndepSet],by simp [sz]⟩
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image X (fun a => degIn G a X) hx
    let D := insert v (trace G v X)
    have hd : D ⊆ X := Finset.insert_subset hv (Count.traceSub ..)
    have hv' : v ∈ D := Finset.mem_insert_self ..
    have hs : sz D = (degIn G v X:ℝ) + 1 := by simp [sz,D,degIn,trace]
    have hcost : 4096*sz D ≤ M := by rw [hs]; exact hX v hv
    obtain ⟨I,hI,hind,hw⟩ := takeStable hp hM hm hsmall D hcost
    let Y := (X \ D).filter (fun a => ∃ u ∈ I, G.Adj a u)
    let Z := (X \ D) \ Y
    have hy : Y ⊆ X \ D := Finset.filter_subset _ _
    have hz : Z ⊆ X \ D := Finset.sdiff_subset
    have hy' : Y ⊆ X := hy.trans Finset.sdiff_subset
    have hz' : Z ⊆ X := hz.trans Finset.sdiff_subset
    have hlt : Z ≠ X := fun h => (Finset.mem_sdiff.mp (hz (h.symm ▸ hv))).2 hv'
    have h₁ : ∀ u ∈ I, u = v ∨ G.Adj v u := by
      intro u hu
      exact (Finset.mem_insert.mp (hI hu)).imp_right (fun h => (Finset.mem_filter.mp h).2)
    have h₂ : EmptyTo G v Y := by
      intro y hy₁ hadj
      exact (Finset.mem_sdiff.mp (hy hy₁)).2 (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hy' hy₁,hadj⟩))
    have h₃ (u) (hu : u ∈ I) : (degIn G u Y:ℝ) ≤ sz D := by
      have he := (Count.degMono G u hy').trans (Nat.cast_le.mpr (hmax _ (hd (hI hu))))
      rw [hs];linarith
    have hb := smallLayer hfree h₁ h₂ hind (fun _ h => (Finset.mem_filter.mp h).2)
      (Count.nn D) h₃ (by linarith : sz D < M) hno
    have he : ∀ u ∈ Z, 4096*((degIn G u Z:ℝ)+1) ≤ M := by
      intro u hu
      linarith [hX u (hz' hu),Count.degMono G u hz']
    obtain ⟨T,ht,hT,ht'⟩ := ih Z (hz'.ssubset_of_ne hlt) he
    have had : Anticomplete G I T := by
      intro u hu y hy hadj
      obtain ⟨hy',hn⟩ := Finset.mem_sdiff.mp (ht hy)
      exact hn (Finset.mem_filter.mpr ⟨hy',u,hu,hadj.symm⟩)
    have hdis : Disjoint I T :=
      Finset.disjoint_left.mpr fun u hu ht' => (Finset.mem_sdiff.mp (hz (ht ht'))).2 (hI hu)
    refine ⟨I ∪ T,Finset.union_subset (hI.trans hd) (ht.trans hz'),stableUnion hind hT had,?_⟩
    have hsz : sz Z = sz X - sz D - sz Y := by unfold Z; rw [Count.sub hy,Count.sub hd]
    rw [Count.union hdis]
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (prodNum G)),
      congrArg (fun s => s*(prodNum G:ℝ)) hsz]

theorem impossible [Fintype V] (hfree : Avoids G (cycleGraph 5)) (hp : 2 ≤ prodNum G)
    (hsmall : Smaller G r) (X : Finset V)
    (hM : 65536*(prodNum G:ℝ)^(r+2) ≤ 2^r*sz X)
    (hs : Sparse G (1/65536) X) : False := by
  have hp' : (2:ℝ) ≤ prodNum G := by exact_mod_cast hp
  have hp₁ : 0 < (prodNum G:ℝ) := by linarith
  have hbig : 65536 ≤ sz X := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
    refine le_trans ?_ hM
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) hp' r).trans
      (pow_le_pow_right₀ (by linarith) (by omega))) (by norm_num)
  have hx : 0 < sz X := by linarith
  have hno (k : ℕ) (hk : 2 ≤ k) := noBlocks (G := G) (r := r) hk
    (show (prodNum G:ℝ)^(r+2) < 2^r*sz X by
      linarith [show 0 < (prodNum G:ℝ)^(r+2) by positivity]) hx hsmall
  obtain ⟨I,_,hi,hh⟩ := sweep hfree hp hM hx hsmall hno X
    (fun v hv => by linarith [hs v hv])
  have hle : sz I * G.cliqueNum ≤ (prodNum G:ℝ) := by
    rw [prodNum,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.card_le_indepNum) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hle hx.le,mul_pos hx hp₁]

theorem polynomial :
    ∃ u : ℕ, 0 < u ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      Avoids G (cycleGraph 5) → n ≤ prodNum G^u := by
  obtain ⟨μ,hμ,hfixed⟩ := lem_3_1 (cycleGraph 5) (1/65536) (by norm_num)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < μ/65536)
    (by norm_num : (1:ℝ)/2 < 1)
  have h₁ : 65536 ≤ 2^r*μ := by
    rw [div_pow,one_pow,div_lt_div_iff₀ (by positivity) (by norm_num)] at hr
    linarith
  refine ⟨r+2,by omega,?_⟩
  suffices hh : ∀ p : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), prodNum G = p →
      Avoids G (cycleGraph 5) → n ≤ prodNum G^(r+2) from fun n G => hh _ n G rfl
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro n G he hg
    by_cases hn : 2 ≤ n
    swap
    · by_cases h : n = 0
      · omega
      have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
      exact le_trans (by omega : n ≤ 1) (one_le_pow₀ (prodPos G))
    have hsm {K : SimpleGraph (Fin n)} (he : prodNum K = p) (hf : Avoids K (cycleGraph 5)) :
        Smaller K r := by
      rintro m L ⟨i⟩ hlt
      apply ih _ (hlt.trans_eq he) m L rfl
      rintro ⟨e⟩
      exact hf ⟨i.comp e⟩
    have hp := prodTwo G (by simpa using hn)
    by_contra! hbad
    obtain ⟨X,_,hx,hr⟩ := hfixed n (by omega) G hg
    have hbad' : (prodNum G:ℝ)^(r+2) ≤ n := by exact_mod_cast hbad.le
    have hM : 65536*(prodNum G:ℝ)^(r+2) ≤ 2^r * sz X := by
      calc
        _ ≤ 65536*(n:ℝ) := mul_le_mul_of_nonneg_left hbad' (by norm_num)
        _ ≤ (2:ℝ)^r*μ*n := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)
        _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hx (by positivity)
    rcases hr with h|h
    · exact impossible hg hp (hsm he hg) X hM h
    · have hc := freeCompl hg
      exact impossible hc (by rwa [prodCompl]) (hsm (by rwa [prodCompl]) hc) X
        (by rwa [prodCompl]) h

end Pentagon

/-- The second of the three prime cases used in Theorem 2.3, proved in Section 5. -/
theorem pentagon_eh : EH (cycleGraph 5) := by
  obtain ⟨u,hu,hh⟩ := Pentagon.polynomial
  have hp : 0 < (↑(2*u) : ℝ) := by positivity
  refine ⟨(↑(2*u) : ℝ)⁻¹, by positivity, ?_⟩
  intro n hn G hg
  have hb : Bootstrap.prodNum G ≤ homNum G ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
  have ht := (hh n G hg).trans (Nat.pow_le_pow_left hb u)
  rw [← pow_mul] at ht
  have hr : (n:ℝ) ≤ (homNum G:ℝ) ^ (2*u) := by exact_mod_cast ht
  have hr' := Real.rpow_le_rpow (by positivity) hr (inv_nonneg.mpr hp.le)
  rwa [← Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ hp.ne',Real.rpow_one] at hr'

end SixVertexEH
end
end

-- Source Bull.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V : Type}
namespace Reduction

/-- The small graph reduction before using any of the order-five cases. -/
theorem throughFour [Fintype V] [Nonempty V] (G : SimpleGraph V) (hn : Fintype.card V ≤ 4) :
    EH G := by
  suffices hh : ∀ n : ℕ, n ≤ 4 → ∀ {X : Type} [Fintype X] [Nonempty X],
      Fintype.card X = n → ∀ H : SimpleGraph X, EH H from hh _ hn rfl G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h4 X inst hx he H
    by_cases hprime : PrimeOn H Finset.univ
    · let p := (Fintype.equivFinOfCardEq he).symm
      let e := Iso.comap p H
      have hpos : 1 ≤ n := by rw [← he]; exact Fintype.card_pos
      apply ehPull e.symm.toEmbedding
      have hg := Census.primePull e hprime
      generalize H.comap p = K at hg ⊢
      have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases cases with rfl|rfl|rfl|rfl
      · exact oneVertex K
      · exact twoVertices K
      · exact (Census.Order3.noPrime K hg).elim
      · obtain ⟨A,hA,he⟩ := Census.Order4.cover K hg
        rw [List.mem_singleton] at hA
        subst A
        exact ehIsoOrCompl he pathFour
    · apply nonprime H hprime
      intro T i j ht K
      exact ih (Fintype.card T) (by omega) (by omega) rfl K

end Reduction

namespace LeafStep
variable {H : SimpleGraph V} {a p q : V}

/-- Delete the indicated leaf and realize the original graph as a leaf extension. -/
theorem byDeletion [Fintype V] (hl : ∀ u, H.Adj a u ↔ u = p)
    (hq : H.Adj p q) (hqa : q ≠ a)
    (he : ∀ {X : Type} [Fintype X] [Nonempty X], Fintype.card X + 1 = Fintype.card V →
      ∀ F : SimpleGraph X, EH F) : Side H := by
  let P := {u : V // u ≠ a}
  let F := H.induce {u | u ≠ a}
  let r : P := ⟨p,((hl p).mpr rfl).ne.symm⟩
  have : Nonempty P := ⟨r⟩
  have hc : Fintype.card P + 1 = Fintype.card V := by
    unfold P
    rw [Fintype.card_subtype_compl (fun u => u = a),Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨a⟩)
  refine sideOfLeaf (he hc F) (p := r) ⟨⟨q,hqa⟩,hq⟩ ?_
  let i : F ↪g H := ⟨⟨Subtype.val,Subtype.val_injective⟩,by intro x y; rfl⟩
  refine ⟨i,a,?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    exact x.property hx
  · intro v
    by_cases h : v = a
    · exact .inl h
    · exact .inr ⟨⟨v,h⟩,rfl⟩
  · intro u
    exact (hl u.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem primeCompl {X : Finset V} (h : PrimeOn H X) : PrimeOn Hᶜ X := by
  intro M hm hc
  apply h _ ⟨hm.1,?_⟩ hc
  intro v hv hvm
  rcases hm.2 v hv hvm with hh|hh
  · exact .inr fun u hu => ((H.compl_adj v u).mp (hh u hu)).2
  · left
    intro u hu
    by_contra h
    exact hh u hu ((H.compl_adj _ _).mpr ⟨fun e => hvm (e.symm ▸ hu),h⟩)

theorem degCompl [Fintype V] (H : SimpleGraph V) (a : V) :
    degIn Hᶜ a Finset.univ + (degIn H a Finset.univ + 1) = Fintype.card V := by
  have he : trace Hᶜ a Finset.univ = (insert a (trace H a Finset.univ))ᶜ := by
    ext v
    simp [trace,compl_adj,ne_comm]
  rw [degIn,degIn,he,← Finset.card_insert_of_notMem (a := a) (s := trace H a Finset.univ)
    (by simp [trace])]
  exact Finset.card_compl_add_card _

/-- In a prime graph on six vertices a leaf cannot form a two-vertex component. -/
theorem primeSide [Fintype V] (hn : Fintype.card V = 6) (hp : PrimeOn H Finset.univ)
    (ha : degIn H a Finset.univ = 1)
    (he : ∀ {X : Type} [Fintype X] [Nonempty X], Fintype.card X ≤ 5 → ∀ F : SimpleGraph X, EH F) :
    Side H := by
  obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp (show (trace H a Finset.univ).card = 1 from ha)
  have hl : ∀ u, H.Adj a u ↔ u = p := by
    intro u
    simpa [trace] using (show u ∈ trace H a Finset.univ ↔ u = p by rw [hp'];simp)
  have hap := ((hl p).mpr rfl).ne
  have hex : ∃ q, H.Adj p q ∧ q ≠ a := by
    by_contra! h
    have hm : ModuleOn H Finset.univ {a,p} := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro v _ hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      right
      intro u hu hadj
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact hv.2 ((hl v).mp hadj.symm)
      · obtain rfl := Finset.mem_singleton.mp hu
        exact hv.1 (h _ hadj.symm)
    have eq := hp _ hm (by simp [hap])
    have hcard := congrArg Finset.card eq
    simp [hap,hn] at hcard
  obtain ⟨q,hq,hqa⟩ := hex
  apply byDeletion hl hq hqa
  intro T inst hT ht K
  exact he (by omega) K

end LeafStep

/-- The first of the three prime cases used in Theorem 2.3, proved in Section 5. -/
theorem bull_eh : EH bull := by
  have he : ∀ {X : Type} [Fintype X] [Nonempty X], Fintype.card X + 1 = Fintype.card (Fin 5) →
      ∀ F : SimpleGraph X, EH F := by
    intro X inst hX hc F
    rw [Fintype.card_fin] at hc
    exact Reduction.throughFour F (by omega)
  apply LeafStep.both
  · exact LeafStep.byDeletion (a := 3) (p := 0) (q := 1) (by unfold bull; decide +kernel)
      (by unfold bull; decide) (by decide) he
  · exact LeafStep.byDeletion (a := 0) (p := 4) (q := 3) (by unfold bull; decide +kernel)
      (by unfold bull; decide) (by decide) he

/-- The two-orientation argument for Corollary 5.2, using the order-five theorem. -/
theorem LeafStep.orderSix [Fintype V] (H : SimpleGraph V)
    (hyp : Fintype.card V = 6 ∧ PrimeOn H Finset.univ ∧
      (∃ v, degIn H v Finset.univ = 1) ∧ (∃ v, degIn H v Finset.univ = 4))
    (he : ∀ {X : Type} [Fintype X] [Nonempty X], Fintype.card X ≤ 5 → ∀ F : SimpleGraph X, EH F) :
    EH H := by
  obtain ⟨hn,hp,⟨a,ha⟩,⟨b,hb⟩⟩ := hyp
  have hc := LeafStep.degCompl H b
  exact LeafStep.both (LeafStep.primeSide hn hp ha he)
    (LeafStep.primeSide (a := b) hn (LeafStep.primeCompl hp) (by omega) he)

end SixVertexEH
end
end

-- Source LocalTest.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}
/-- Condition (a) of Theorem 4.1, including its constraint on D. -/
def TraceCondition (H : SimpleGraph V) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ R P e r, Marker G R P e r →
      (sz (traces G R P)) ≤ (2 + sz P + (homOn G R : ℝ)) ^ D

/-- Condition (b) of Theorem 4.1. The bound at an edge of W is per vertex, in
both directions, since the statement quantifies over ordered pairs of indices. -/
def MixingCondition (H : SimpleGraph V) (K : SimpleGraph W) (x₀ : ℝ) : Prop :=
  0 < x₀ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ x : ℝ, 0 < x → x < x₀ → ∀ s : ℕ, 1 ≤ s →
    ∀ B : W → Finset (Fin n), Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, (B i).card = s ∧ (subgraphOn G (B i)).Connected) →
    (∀ i j, i ≠ j → ¬ K.Adj i j → Anticomplete G (B i) (B j)) →
    (∀ i j, K.Adj i j → ∀ v ∈ B i, (degIn Gᶜ v (B j) : ℝ) ≤ x * s) →
    ¬ ∃ v, (∀ i, v ∉ B i) ∧ ∀ i, s < 2 * degIn G v (B i) ∧ degIn G v (B i) < s

/-- An actual k-block blockade with density at most x on incomplete pairs. -/
def LayoutIn (G : SimpleGraph V) (X : Finset V) (k : ℕ) (w x : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧ Layout G x B


namespace LocalTest
variable {G : SimpleGraph V} {B : Finset V} {z : V}

/-- A vertex mixed on a connected set distinguishes ends of some edge. -/
theorem corner (hB : (subgraphOn G B).Connected) (h : Mixed G z B) :
    ∃ a ∈ B, ∃ b ∈ B, G.Adj z a ∧ ¬ G.Adj z b ∧ G.Adj a b := by
  obtain ⟨hn,hp⟩ := h
  unfold Full at hn
  unfold EmptyTo at hp
  push Not at hn hp
  obtain ⟨a,ha,h₁⟩ := hp
  obtain ⟨b,hb,h₂⟩ := hn
  by_contra! h
  have ht : ∀ u v : B, (subgraphOn G B).Reachable u v → G.Adj z u.val → G.Adj z v.val := by
    intro u v huv
    rw [reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => exact id
    | @tail u v _ huv ih =>
      intro hx
      by_contra hna
      exact h _ u.property _ v.property (ih hx) hna huv
  exact h₂ (ht ⟨a,ha⟩ ⟨b,hb⟩ (hB.preconnected _ _) h₁)

theorem isMixed {s : ℕ} (hb : B.card = s)
    (h : s < 2*degIn G z B ∧ degIn G z B < s) : Mixed G z B := by
  constructor
  · intro hf
    have he : trace G z B = B := Finset.filter_eq_self.mpr hf
    exact h.2.ne (by rw [degIn,he,hb])
  · intro he
    have he' : trace G z B = ∅ := Finset.filter_eq_empty_iff.mpr (fun _ => he _)
    have hh := h.1
    simp [degIn,he'] at hh

/-- Select one row for each trace. -/
theorem representatives (G : SimpleGraph V) (R P : Finset V) :
    ∃ X ⊆ R, X.card = (traces G R P).card ∧
      Set.InjOn (fun x => trace G x P) (X : Set V) := by
  obtain ⟨X,hX,h,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun x => trace G x P) (R : Set V) (traces G R P)
    (fun _ h => Finset.mem_image.mp h)
  exact ⟨X,hX,(Finset.card_image_of_injOn h).symm.trans (congrArg Finset.card he),h⟩

theorem homBound {X R : Finset V} (h : X ⊆ R)
    (hs : G.IsClique X ∨ G.IsIndepSet X) : X.card ≤ homOn G R := by
  let i : X ↪ R := ⟨fun x => ⟨x.val,h x.property⟩,fun x y he => Subtype.ext (congrArg (fun a : R => a.val) he)⟩
  let T := Finset.univ.map i
  have he : T.card = X.card := by simp [T]
  rw [← he]
  rcases hs with h|h
  · refine le_trans ?_ (le_max_right _ (subgraphOn G R).cliqueNum)
    apply IsClique.card_le_cliqueNum
    intro x hx y hy hn
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    exact h u.property v.property (fun e => hn (Subtype.ext e))
  · refine le_trans ?_ (le_max_left (subgraphOn G R).indepNum _)
    apply IsIndepSet.card_le_indepNum
    intro x hx y hy hn
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    exact h u.property v.property (fun e => hn (Subtype.ext e))

end LocalTest
end SixVertexEH
end
end
