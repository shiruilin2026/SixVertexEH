import ProofGraphs
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source ReductionDraft.lean
section
open SimpleGraph
namespace SixVertexEH
variable {U V W : Type}

/-- Replace p by B in A. The old vertices other than p and the new copy partition the
vertices of K. The embeddings preserve nonedges as well as edges (Section 2). -/
def Substitution (A : SimpleGraph U) (B : SimpleGraph V) (p : U) (K : SimpleGraph W) : Prop :=
  ∃ (i : A.induce {x | x ≠ p} ↪g K) (j : B ↪g K),
    Disjoint (Set.range i) (Set.range j) ∧
    (∀ z, z ∈ Set.range i ∨ z ∈ Set.range j) ∧
    ∀ x y, (K.Adj (i x) (j y) ↔ A.Adj x.val p)

namespace Reduction
/-- An induced embedding carries each finite clique to a clique of the same size. -/
theorem cliqueNum_le_embedding {V W : Type} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨X, hX⟩ := G.exists_isNClique_cliqueNum
  have hY : H.IsClique (X.map f.toEmbedding : Finset W) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact f.map_adj_iff.mpr (hX.isClique ha hb (fun e => h (congrArg _ e)))
  simpa only [Finset.card_map, hX.card_eq] using hY.card_le_cliqueNum

/-- Both kinds of homogeneous sets transfer through induced embeddings. -/
theorem homNum_le_embedding {V W : Type} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) : homNum G ≤ homNum H := by
  have hi : Gᶜ.cliqueNum ≤ Hᶜ.cliqueNum := cliqueNum_le_embedding (Embedding.complEquiv f)
  rw [cliqueNum_compl, cliqueNum_compl] at hi
  exact max_le_max hi (cliqueNum_le_embedding f)

-- Every finite graph can be relabelled on Fin n. The EH conclusion transfers
-- back to the actual host via invariance of clique and independence numbers.
theorem boundHost {U V : Type} [Fintype V] [Nonempty V] (H : SimpleGraph U) (G : SimpleGraph V)
    (c : ℝ) (h : Works H c) (hG : Avoids G H) :
    (Fintype.card V : ℝ) ^ c ≤ (homNum G : ℝ) := by
  let e := Fintype.equivFin V
  let K := G.comap e.symm
  let f : K ≃g G := ⟨e.symm, by intro i j; rfl⟩
  have ha : Avoids K H := by
    rintro ⟨g⟩
    exact hG ⟨f.toEmbedding.comp g⟩
  have hle := h.2 _ Fintype.card_pos K ha
  exact hle.trans (Nat.cast_le.mpr (homNum_le_embedding f.toEmbedding))

/-- A polynomial bound on the host order in terms of its homogeneous number. -/
def Poly (A : SimpleGraph U) (u : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] (G : SimpleGraph X), Avoids G A → Fintype.card X ≤ homNum G ^ u

theorem polyOfEH {A : SimpleGraph U} (h : EH A) : ∃ u : ℕ, 0 < u ∧ Poly A u := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, hu⟩ := exists_nat_gt (1 / c)
  have hc' := hc.1
  have hu' : 0 < (u : ℝ) := lt_trans (by positivity) hu
  refine ⟨u, by exact_mod_cast hu', ?_⟩
  intro X inst G hg
  rcases isEmpty_or_nonempty X with hx | hx
  · simp
  have h₁ : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have h₂ : 1 ≤ c * (u : ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hc').mp hu).le
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₁ h₂
  rw [Real.rpow_one, Real.rpow_mul_natCast (by positivity)] at h₃
  have h₄ := h₃.trans (pow_le_pow_left₀ (by positivity) (boundHost A G c hc hg) u)
  exact_mod_cast h₄

theorem ehOfPoly {A : SimpleGraph U} {u : ℕ} (hu : 0 < u) (hp : Poly A u) : EH A := by
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  refine ⟨(u : ℝ)⁻¹, by positivity, ?_⟩
  intro n hn G hg
  have h : n ≤ homNum G ^ u := by simpa using hp G hg
  have h' : (n : ℝ) ≤ (homNum G : ℝ) ^ u := by exact_mod_cast h
  have h'' := Real.rpow_le_rpow (by positivity) h' (inv_nonneg.mpr hu'.le)
  rwa [← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ hu'.ne', Real.rpow_one] at h''

/-- Every two distinct vertices form a clique or an independent set. -/
theorem homTwo [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) : 2 ≤ homNum G := by
  classical
  obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ : Finset V).card by simpa)
  have aux (H : SimpleGraph V) (h : H.Adj i j) : 2 ≤ H.cliqueNum := by
    have ht : H.IsClique (↑({i,j} : Finset V) : Set V) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      exact fun _ => h
    simpa [hij] using ht.card_le_cliqueNum
  by_cases h : G.Adj i j
  · exact le_max_of_le_right (aux G h)
  · have ha := aux Gᶜ ((G.compl_adj i j).mpr ⟨hij,h⟩)
    rw [cliqueNum_compl] at ha
    exact le_max_of_le_left ha

/-- A placement of a graph in a host larger than its polynomial bound exists. -/
theorem forceCopy {A : SimpleGraph U} {u : ℕ} [Fintype V] [Fintype W] (h : Poly A u)
    {G : SimpleGraph V} (f : W ↪ V) (hs : homNum G ^ u < Fintype.card W) :
    Nonempty (A ↪g (G.comap f)) := by
  by_contra hh
  have e : G.comap f ↪g G := ⟨f, by intro i j; rfl⟩
  exact hs.not_ge ((h _ hh).trans (Nat.pow_le_pow_left (homNum_le_embedding e) _))

/-- Reassemble the two embedded pieces of a substitution inside the target host. -/
theorem glue {X : Type} {A : SimpleGraph U} {B : SimpleGraph V} {p : U} {K : SimpleGraph W}
    {G : SimpleGraph X} (hk : Substitution A B p K)
    (f : A.induce {x | x ≠ p} ↪g G) (g : B ↪g G)
    (hd : ∀ x y, f x ≠ g y) (hc : ∀ x y, G.Adj (f x) (g y) ↔ A.Adj x.val p) :
    Nonempty (K ↪g G) := by
  classical
  obtain ⟨i, j, _, hall, hcross⟩ := hk
  let T := {x : U // x ≠ p} ⊕ V
  let a : T → W := Sum.elim i j
  let b : T → X := Sum.elim f g
  have ha : Function.Surjective a := by
    intro w
    rcases hall w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr y, rfl⟩
  have hb : Function.Injective b := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (hd x y h).elim
    · exact (hd y x h.symm).elim
    · exact congrArg Sum.inr (g.injective h)
  have hrel : ∀ x y, G.Adj (b x) (b y) ↔ K.Adj (a x) (a y) := by
    rintro (x|x) (y|y)
    · exact f.map_adj_iff.trans i.map_adj_iff.symm
    · exact (hc x y).trans (hcross x y).symm
    · rw [G.adj_comm, K.adj_comm]
      exact (hc y x).trans (hcross y x).symm
    · exact g.map_adj_iff.trans j.map_adj_iff.symm
  choose r hr using ha
  have hir : Function.Injective r := Function.LeftInverse.injective (g := a) hr
  refine ⟨⟨⟨b ∘ r, hb.comp hir⟩, ?_⟩⟩
  intro x y
  change G.Adj (b (r x)) (b (r y)) ↔ K.Adj x y
  rw [hrel, hr, hr]

/-- A pigeonhole argument for transversals. Record the chosen positions and every
coordinate except the one used for p. Members of a fibre agree elsewhere. -/
theorem focus [Fintype U] {s t b : ℕ} (p : U)
    (f : (Fin (s+1) → Fin t) → U → Fin (s+1))
    (ht : (s+1) ^ Fintype.card U * b < t) :
    ∃ T : Finset (Fin (s+1) → Fin t), b < T.card ∧
      ∃ r : U → Fin (s+1), ∀ a ∈ T, f a = r ∧
        ∀ a' ∈ T, ∀ i, i ≠ r p → a i = a' i := by
  classical
  let record (a : Fin (s+1) → Fin t) : (U → Fin (s+1)) × (Fin s → Fin t) :=
    (f a, a ∘ (f a p).succAbove)
  have ht' : 0 < t := lt_of_le_of_lt (Nat.zero_le _) ht
  have hc : Fintype.card ((U → Fin (s+1)) × (Fin s → Fin t)) * b <
      Fintype.card (Fin (s+1) → Fin t) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
    rw [mul_comm ((s+1)^_), mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht (pow_pos ht' _)
  obtain ⟨⟨r, u⟩, hr⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card record hc
  refine ⟨_, hr, r, ?_⟩
  intro a ha
  have ha' := (Finset.mem_filter.mp ha).2
  change (f a, a ∘ (f a p).succAbove) = (r, u) at ha'
  obtain ⟨ha₁,ha₂⟩ := Prod.mk.inj ha'
  refine ⟨ha₁, ?_⟩
  intro a' hb i hi
  have hb' := (Finset.mem_filter.mp hb).2
  change (f a', a' ∘ (f a' p).succAbove) = (r, u) at hb'
  obtain ⟨hb₁,hb₂⟩ := Prod.mk.inj hb'
  rw [ha₁] at ha₂
  rw [hb₁] at hb₂
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  exact congrFun (ha₂.trans hb₂.symm) j

/-- A rectangular array large enough to contain A on every transversal has
a copy of K once a single fibre contains B. -/
theorem grid [Fintype U] {X : Type} [Fintype X] {A : SimpleGraph U}
    {B : SimpleGraph V} {p : U} {K : SimpleGraph W} {G : SimpleGraph X}
    {u v s t : ℕ} (hA : Poly A u) (hB : Poly B v) (hk : Substitution A B p K)
    (hs : homNum G ^ u ≤ s) (ht : (s+1) ^ Fintype.card U * homNum G ^ v < t)
    (d : Fin (s+1) × Fin t ↪ X) : Nonempty (K ↪g G) := by
  classical
  let line (a : Fin (s+1) → Fin t) : Fin (s+1) ↪ X :=
    ⟨fun i => d (i, a i), fun _ _ h => (Prod.mk.inj (d.injective h)).1⟩
  have ha (a : Fin (s+1) → Fin t) : Nonempty (A ↪g G.comap (line a)) :=
    forceCopy hA (line a) (by rw [Fintype.card_fin]; omega)
  let f := fun a => Classical.choice (ha a)
  obtain ⟨T, hT, r, hr⟩ := focus p (fun a => ⇑(f a)) ht
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hT)
  have he (a : T) (x : U) : f a.val x = r x := congrFun (hr a.val a.property).1 x
  let col : T ↪ X := by
    refine ⟨fun a => d (r p, a.val (r p)), ?_⟩
    intro a b h
    apply Subtype.ext
    funext i
    by_cases hi : i = r p
    · subst i
      exact (Prod.mk.inj (d.injective h)).2
    · exact (hr a.val a.property).2 b.val b.property i hi
  obtain ⟨j⟩ := forceCopy (G := G) hB col (by simpa using hT)
  let g : B ↪g G := (show G.comap col ↪g G from ⟨col, by intro i k; rfl⟩).comp j
  let e : A.induce {x | x ≠ p} ↪g G :=
    ⟨⟨fun x => line a₀ (f a₀ x.val), fun _ _ h =>
      Subtype.ext ((f a₀).injective ((line a₀).injective h))⟩,
      by intro i k; exact (f a₀).map_adj_iff⟩
  have hne (x : {x : U // x ≠ p}) : r x.val ≠ r p := by
    rw [← he ⟨a₀, ha₀⟩, ← he ⟨a₀, ha₀⟩]
    exact (f a₀).injective.ne x.property
  refine glue hk e g ?_ ?_
  · intro x y eq
    apply hne x
    exact (he ⟨a₀,ha₀⟩ x.val).symm.trans (Prod.mk.inj (d.injective eq)).1
  · intro x y
    have hleft : e x = line (j y).val (f (j y).val x.val) := by
      change d (f a₀ x.val, a₀ (f a₀ x.val)) = d (f (j y).val x.val, (j y).val (f (j y).val x.val))
      have h₀ : f a₀ x.val = r x.val := he ⟨a₀,ha₀⟩ _
      rw [h₀, he, (hr a₀ ha₀).2 _ (j y).property _ (hne x)]
    have hright : g y = line (j y).val (f (j y).val p) := by
      rw [he]; rfl
    rw [hleft, hright]
    exact (f (j y).val).map_adj_iff

/-- Absorb the integer successors in the exponent, using h ≥ 2. -/
theorem succBound {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) : k + 1 ≤ k * h := by
  calc
    _ ≤ k * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left k hh

theorem gridSize {h : ℕ} (hh : 2 ≤ h) (u v a : ℕ) :
    (h ^ u + 1) * ((h ^ u + 1) ^ a * h ^ v + 1) ≤ h ^ ((u+1) + ((u+1)*a+v+1)) := by
  have hp : 0 < h := by omega
  have h₁ : h ^ u + 1 ≤ h ^ (u+1) := by
    rw [pow_succ]
    exact succBound hh (pow_pos hp u)
  rw [pow_add h (u+1)]
  apply Nat.mul_le_mul h₁
  refine (succBound hh (by positivity : 0 < (h ^ u + 1) ^ a * h ^ v)).trans ?_
  rw [pow_succ h ((u+1)*a+v), pow_add h ((u+1)*a), pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _))

end Reduction
open Reduction

/-- Theorem 2.1. Substitution preserves the one-sided Erdős–Hajnal property. -/
theorem thm_2_1 [Fintype U] [Fintype V] [Fintype W] (A : SimpleGraph U) (B : SimpleGraph V)
    (p : U) (K : SimpleGraph W)
    (hyp : EH A ∧
      EH B ∧
      Substitution A B p K) : EH K := by
  classical
  obtain ⟨hA,hB,hK⟩ := hyp
  obtain ⟨u,_,hu⟩ := polyOfEH hA
  obtain ⟨v,_,hv⟩ := polyOfEH hB
  let a := Fintype.card U
  apply ehOfPoly (u := (u+1) + ((u+1)*a+v+1)) (by omega)
  intro X inst G hG
  by_cases hn : 2 ≤ Fintype.card X
  · by_contra! hf
    let s := homNum G ^ u
    let t := (s+1)^a * homNum G ^ v + 1
    have hc : Fintype.card (Fin (s+1) × Fin t) ≤ Fintype.card X := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact (gridSize (homTwo G hn) u v a).trans hf.le
    obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le hc
    exact hG (grid hu hv hK (le_refl _) (Nat.lt_succ_self _) d)
  · rcases isEmpty_or_nonempty X with h | h
    · simp
    have hc : 1 ≤ homNum G := le_max_of_le_right (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
    exact le_trans (by omega : Fintype.card X ≤ 1) (one_le_pow₀ hc)

namespace Cog

theorem avoidCompl (G : SimpleGraph V) (hg : Avoids G (pathGraph 4)) : Avoids Gᶜ (pathGraph 4) := by
  let e : pathGraph 4 ↪g (pathGraph 4)ᶜ :=
    ⟨⟨![2,0,3,1], by
      change ∀ ⦃i j : Fin 4⦄, (![2,0,3,1] : Fin 4 → Fin 4) i = ![2,0,3,1] j → i = j
      decide⟩, by
      change ∀ ⦃i j : Fin 4⦄, (pathGraph 4)ᶜ.Adj (![2,0,3,1] i) (![2,0,3,1] j) ↔ (pathGraph 4).Adj i j
      simp only [compl_adj, pathGraph_adj]
      decide⟩
  rintro ⟨f⟩
  have f' := Embedding.complEquiv f
  rw [compl_compl] at f'
  exact hg ⟨f'.comp e⟩

/-- Three consecutive edges with the other three pairs missing yield an induced path. -/
theorem path {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d)
    (hne : a ≠ d) : Nonempty (pathGraph 4 ↪g G) := by
  have nac : a ≠ c := by rintro rfl; exact had hcd
  have nbd : b ≠ d := by rintro rfl; exact had hab
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  have hda : ¬ G.Adj d a := fun h => had h.symm
  have hdb : ¬ G.Adj d b := fun h => hbd h.symm
  refine ⟨⟨⟨![a,b,c,d], ?_⟩, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab.ne,hbc.ne,hcd.ne,nac,nbd,hne,Ne.symm hab.ne,Ne.symm hbc.ne,
        Ne.symm hcd.ne,Ne.symm nac,Ne.symm nbd,Ne.symm hne]
  · intro i j
    change G.Adj (![a,b,c,d] i) (![a,b,c,d] j) ↔ (pathGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj,hab,hbc,hcd,hab.symm,hbc.symm,hcd.symm,hac,had,hbd,hca,hda,hdb]

/-- A partition into two nonempty anticomplete sides. -/
def Cut [DecidableEq V] (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ Y Z : Finset V, Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧ Y ∪ Z = X ∧ Anticomplete G Y Z

variable [DecidableEq V]

theorem crossEdge {G : SimpleGraph V} {X Y : Finset V} (h : ¬ Cut G X)
    (hs : Y ⊆ X) (hy : Y.Nonempty) {z : V} (hz : z ∈ X) (hzy : z ∉ Y) :
    ∃ a ∈ Y, ∃ b ∈ X, b ∉ Y ∧ G.Adj a b := by
  by_contra he
  apply h
  refine ⟨Y,X \ Y,hy,⟨z,Finset.mem_sdiff.mpr ⟨hz,hzy⟩⟩,Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hs,?_⟩
  intro a ha b hb hab
  exact he ⟨a,ha,b,(Finset.mem_sdiff.mp hb).1,(Finset.mem_sdiff.mp hb).2,hab⟩

/-- If deletion separates Y and Z, connectivity forces the deleted vertex v
to see every vertex of Y, since a transition within Y would give a path. -/
theorem fullSide {G : SimpleGraph V} {X Y Z : Finset V} {v : V}
    (hg : Avoids G (pathGraph 4)) (hc : ¬ Cut G X) (hv : v ∈ X)
    (hz : Z.Nonempty) (hd : Disjoint Y Z) (hu : Y ∪ Z = X.erase v)
    (ha : Anticomplete G Y Z) : Full G v Y := by
  classical
  have sub : ∀ x, x ∈ Y ∨ x ∈ Z ↔ x ≠ v ∧ x ∈ X := by
    intro x
    rw [← Finset.mem_union, hu, Finset.mem_erase]
  have hnvZ : v ∉ Z := fun h => ((sub v).mp (.inr h)).1 rfl
  obtain ⟨z,hz',w,hw,hwn,hzw⟩ := crossEdge hc
    (fun i hi => ((sub i).mp (.inr hi)).2) hz hv hnvZ
  have heq : w = v := by
    by_contra hwv
    have hwy := ((sub w).mpr ⟨hwv,hw⟩).resolve_right hwn
    exact ha _ hwy _ hz' hzw.symm
  subst w
  intro x hx
  by_contra hvx
  let N := Y.filter (fun a => ¬ G.Adj v a)
  have hn : N.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hvx⟩⟩
  have hs : N ⊆ X := fun a h => ((sub a).mp (.inl (Finset.mem_filter.mp h).1)).2
  have hnv : v ∉ N := fun h => ((sub v).mp (.inl (Finset.mem_filter.mp h).1)).1 rfl
  obtain ⟨a,ha',b,hb,hbn,hab⟩ := crossEdge hc hs hn hv hnv
  obtain ⟨hay,hav⟩ := Finset.mem_filter.mp ha'
  have hbv : b ≠ v := by rintro rfl; exact hav hab.symm
  have hby := ((sub b).mpr ⟨hbv,hb⟩).resolve_right (fun h => ha _ hay _ h hab)
  have hvb : G.Adj v b := by
    by_contra h
    exact hbn (Finset.mem_filter.mpr ⟨hby,h⟩)
  exact hg (path hab hvb.symm hzw.symm (fun h => hav h.symm) (ha _ hay _ hz')
    (ha _ hby _ hz') (fun h => Finset.disjoint_left.mp hd hay (h.symm ▸ hz')))

theorem liftCut {G : SimpleGraph V} {X : Finset V} {v : V}
    (hg : Avoids G (pathGraph 4)) (hv : v ∈ X)
    (h : Cut G (X.erase v)) : Cut G X ∨ Cut Gᶜ X := by
  by_cases hc : Cut G X
  · exact .inl hc
  obtain ⟨Y,Z,hy,hz,hd,hu,ha⟩ := h
  have hh := fullSide hg hc hv hz hd hu ha
  have hh' := fullSide (Y := Z) hg hc hv hy hd.symm ((Finset.union_comm ..).trans hu)
    (fun x hx y hy h => ha y hy x hx h.symm)
  right
  refine ⟨{v}, X.erase v, Finset.singleton_nonempty _,
    hu ▸ ?_, by simp, by simp [hv], ?_⟩
  · exact hy.mono Finset.subset_union_left
  · intro a ha' b hb hab
    obtain rfl := Finset.mem_singleton.mp ha'
    have hn := ((G.compl_adj _ _).mp hab).2
    rw [← hu, Finset.mem_union] at hb
    exact hn (hb.elim (hh b) (hh' b))

theorem dichotomy (G : SimpleGraph V) (hg : Avoids G (pathGraph 4))
    (X : Finset V) (hn : 2 ≤ X.card) : Cut G X ∨ Cut Gᶜ X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨v,hv,w,hw,hvw⟩ := Finset.one_lt_card.mp hn
    by_cases hs : 2 ≤ (X.erase v).card
    · rcases ih _ (Finset.erase_ssubset hv) hs with h | h
      · exact liftCut hg hv h
      · have ht := liftCut (avoidCompl G hg) hv h
        rw [compl_compl] at ht
        exact ht.symm
    · have he : X.erase v = {w} := by
        have ht := Finset.mem_erase.mpr ⟨hvw.symm,hw⟩
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ht)
          (by rw [Finset.card_singleton]; omega)
      have haux (H : SimpleGraph V) (hnw : ¬ H.Adj v w) : Cut H X := by
        refine ⟨{v},{w},Finset.singleton_nonempty _,Finset.singleton_nonempty _,
          by simp [hvw], by rw [← he]; simp [hv], ?_⟩
        simpa [Anticomplete,EmptyTo]
      by_cases ht : G.Adj v w
      · exact .inr (haux _ (fun h => ((G.compl_adj _ _).mp h).2 ht))
      · exact .inl (haux _ ht)

theorem disconnected [Fintype V] {G : SimpleGraph V} (h : Cut G Finset.univ) : ¬ G.Connected := by
  obtain ⟨Y,Z,⟨a,ha⟩,⟨b,hb⟩,hd,hu,hc⟩ := h
  intro hg
  have ht : ∀ x y, G.Reachable x y → x ∈ Y → y ∈ Y := by
    intro x y hxy
    rw [reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact id
    | @tail u v _ huv ih =>
      intro h
      have hv : v ∈ Y ∪ Z := by rw [hu]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp hv).resolve_right (fun hz => hc u (ih h) v hz huv)
  exact Finset.disjoint_left.mp hd (ht a b (hg.preconnected _ _) ha) hb

/-- Witness the product inequality on X without changing the ambient vertex type. -/
def ProductBound (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ C D : Finset V, C ⊆ X ∧ D ⊆ X ∧ G.IsClique C ∧ G.IsIndepSet D ∧
    X.card ≤ C.card * D.card

omit [DecidableEq V] in
theorem flip {G : SimpleGraph V} {X : Finset V} (h : ProductBound G X) : ProductBound Gᶜ X := by
  obtain ⟨C,D,hc,hd,hC,hD,hn⟩ := h
  exact ⟨D,C,hd,hc,by simpa using hD,by simpa using hC,by rwa [mul_comm]⟩

theorem combine {G : SimpleGraph V} {Y Z : Finset V}
    (hd : Disjoint Y Z) (ha : Anticomplete G Y Z)
    (hy : ProductBound G Y) (hz : ProductBound G Z) : ProductBound G (Y ∪ Z) := by
  obtain ⟨C,D,hc,hd',hC,hD,h₁⟩ := hy
  obtain ⟨E,F,he,hf,hE,hF,h₂⟩ := hz
  have hind : G.IsIndepSet (↑(D ∪ F) : Set V) := by
    intro a ha' b hb' hn
    rcases Finset.mem_union.mp ha' with ha'|ha' <;> rcases Finset.mem_union.mp hb' with hb'|hb'
    · exact hD ha' hb' hn
    · exact ha _ (hd' ha') _ (hf hb')
    · exact fun h => ha _ (hd' hb') _ (hf ha') h.symm
    · exact hF ha' hb' hn
  have hh : (Y ∪ Z).card ≤ max C.card E.card * (D ∪ F).card := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint (hd.mono hd' hf), mul_add]
    exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (h₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  rcases le_total C.card E.card with h|h
  · rw [max_eq_right h] at hh
    exact ⟨E,D ∪ F,he.trans Finset.subset_union_right, Finset.union_subset_union hd' hf,hE,hind,hh⟩
  · rw [max_eq_left h] at hh
    exact ⟨C,D ∪ F,hc.trans Finset.subset_union_left, Finset.union_subset_union hd' hf,hC,hind,hh⟩

theorem productBound (G : SimpleGraph V) (hg : Avoids G (pathGraph 4)) (X : Finset V)
    (hx : X.Nonempty) : ProductBound G X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hn : 2 ≤ X.card
    · have step (H : SimpleGraph V) (ht : Cut H X)
          (hh : ∀ Y, Y ⊂ X → Y.Nonempty → ProductBound H Y) : ProductBound H X := by
        obtain ⟨Y,Z,hy,hz,hd,hu,ha⟩ := ht
        subst X
        have h₁ : Y ⊂ Y ∪ Z := by
          apply Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr
          obtain ⟨z,hz'⟩ := hz
          exact ⟨z,Finset.mem_union_right _ hz',fun h => Finset.disjoint_left.mp hd h hz'⟩
        have h₂ : Z ⊂ Y ∪ Z := by
          apply Finset.ssubset_iff_of_subset Finset.subset_union_right |>.mpr
          obtain ⟨y,hy'⟩ := hy
          exact ⟨y,Finset.mem_union_left _ hy',fun h => Finset.disjoint_left.mp hd hy' h⟩
        exact combine hd ha (hh _ h₁ hy) (hh _ h₂ hz)
      rcases dichotomy G hg X hn with h|h
      · exact step G h ih
      · simpa using flip (step Gᶜ h (fun Y hY hnY => flip (ih Y hY hnY)))
    · have hp := Finset.card_pos.mpr hx
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
      refine ⟨{x},{x},Finset.Subset.refl _,Finset.Subset.refl _,?_,?_,by simp⟩
      · simp
      · rw [← isClique_compl]; simp

end Cog

/-- Lemma 2.2. A nontrivial cograph disconnects in one orientation, and satisfies
both cardinality inequalities. -/
theorem lem_2_2 [Fintype V] (G : SimpleGraph V)
    (hyp : 2 ≤ Fintype.card V ∧
      Avoids G (pathGraph 4)) :
    (¬ G.Connected ∨ ¬ Gᶜ.Connected) ∧
    Fintype.card V ≤ G.indepNum * G.cliqueNum ∧
    G.indepNum * G.cliqueNum ≤ homNum G ^ 2 := by
  classical
  obtain ⟨hn,hg⟩ := hyp
  have hn' : 2 ≤ (Finset.univ : Finset V).card := by simpa using hn
  obtain ⟨C,D,_,_,hC,hD,ht⟩ := Cog.productBound G hg Finset.univ
    (Finset.card_pos.mp (by omega))
  rw [Finset.card_univ,mul_comm] at ht
  refine ⟨?_, ht.trans (Nat.mul_le_mul hD.card_le_indepNum hC.card_le_cliqueNum), ?_⟩
  · exact (Cog.dichotomy G hg _ hn').imp Cog.disconnected Cog.disconnected
  · rw [sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

namespace Reduction
/-- Complementation keeps the exponent. -/
theorem ehCompl {H : SimpleGraph U} (h : EH H) : EH Hᶜ := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun n hn G hG => ?_⟩
  have hg : Avoids Gᶜ H := by
    rintro ⟨f⟩
    apply hG
    have f' := Embedding.complEquiv f
    rw [compl_compl] at f'
    exact ⟨f'⟩
  simpa only [homNum, indepNum_compl, cliqueNum_compl, max_comm] using h n hn Gᶜ hg

/-- Passing to a smaller forbidden induced graph can only restrict the host class. -/
theorem ehPull {G : SimpleGraph U} {H : SimpleGraph V} (f : G ↪g H) (h : EH H) : EH G := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun n hn K hk => h n hn K ?_⟩
  rintro ⟨e⟩
  exact hk ⟨e.comp f⟩

theorem ehIsoOrCompl {G : SimpleGraph U} {H : SimpleGraph V}
    (h : Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H)) (he : EH H) : EH G := by
  rcases h with e|e
  · exact ehPull (Classical.choice e).toEmbedding he
  · simpa using ehCompl (ehPull (Classical.choice e).toEmbedding he)

/-- Contract a proper module to one of its members. Both resulting graphs are
strictly smaller than the original, so substitution gives the induction step. -/
theorem nonprime [Fintype V] (G : SimpleGraph V) (hn : ¬ PrimeOn G Finset.univ)
    (ih : ∀ {T : Type} [Fintype T] [Nonempty T], Fintype.card T < Fintype.card V →
      ∀ H : SimpleGraph T, EH H) : EH G := by
  classical
  unfold PrimeOn at hn
  push Not at hn
  obtain ⟨M,hm,hcard,hne⟩ := hn
  obtain ⟨v,hv,w,hw,hvw⟩ := Finset.one_lt_card.mp hcard
  let Q := insert v (Finset.univ \ M)
  have hvq : v ∈ Q := Finset.mem_insert_self _ _
  have hwq : w ∉ Q := by simp [Q, hvw.symm, hw]
  have hqm : ∀ x ∈ Q, x ≠ v → x ∉ M := by
    intro x hx hxv
    exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hx).resolve_left hxv)).2
  let p : Q := ⟨v,hvq⟩
  have : Nonempty Q := ⟨p⟩
  have : Nonempty M := ⟨⟨v,hv⟩⟩
  have hQ : Fintype.card Q < Fintype.card V := by
    rw [Fintype.card_coe, ← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ _,fun h => hwq (h (Finset.mem_univ _))⟩
  have hM : Fintype.card M < Fintype.card V := by
    rw [Fintype.card_coe, ← Finset.card_univ]
    exact Finset.card_lt_card ((Finset.subset_univ _).ssubset_of_ne hne)
  refine thm_2_1 (subgraphOn G Q) (subgraphOn G M) p G ⟨ih hQ _, ih hM _, ?_⟩
  let i : (subgraphOn G Q).induce {x | x ≠ p} ↪g G :=
    ⟨⟨fun x => x.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩, by intro x y; rfl⟩
  let j : subgraphOn G M ↪g G := ⟨⟨Subtype.val,Subtype.val_injective⟩, by intro x y; rfl⟩
  have hi (x : {x : Q // x ≠ p}) : i x ∉ M :=
    hqm _ x.val.property (fun h => x.property (Subtype.ext h))
  refine ⟨i,j,?_,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact hi x (h ▸ (show j y ∈ M from y.property))
  · intro z
    by_cases hz : z ∈ M
    · exact .inr ⟨⟨z,hz⟩,rfl⟩
    · have hzq : z ∈ Q := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩)
      have hzp : (⟨z,hzq⟩ : Q) ≠ p := fun h => hz (by have he : z = v := congrArg Subtype.val h; rwa [he])
      exact .inl ⟨⟨⟨z,hzq⟩,hzp⟩,rfl⟩
  · intro x y
    change G.Adj (i x) y.val ↔ G.Adj (i x) v
    rcases hm.2 _ (Finset.mem_univ _) (hi x) with h|h
    · exact iff_of_true (h _ y.property) (h _ hv)
    · exact iff_of_false (h _ y.property) (h _ hv)

theorem pathFour : EH (pathGraph 4) := by
  apply ehOfPoly (u := 2) (by decide)
  intro X inst G ha
  by_cases hn : 2 ≤ Fintype.card X
  · have h := lem_2_2 G ⟨hn,ha⟩
    exact h.2.1.trans h.2.2
  · rcases isEmpty_or_nonempty X with h|h
    · simp
    have hc : 1 ≤ homNum G := le_max_of_le_right (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
    exact le_trans (by omega : Fintype.card X ≤ 1) (one_le_pow₀ hc)
end Reduction

namespace Reduction

theorem oneVertex (G : SimpleGraph (Fin 1)) : EH G := by
  refine ehPull (H := pathGraph 4) ⟨⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩, ?_⟩ pathFour
  intro i j
  rw [Subsingleton.elim i j]
  exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)

theorem twoVertices (G : SimpleGraph (Fin 2)) : EH G := by
  by_cases h : G.Adj 0 1
  · refine ehPull (H := pathGraph 4) ⟨⟨![0,1], ?_⟩, ?_⟩ pathFour
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i j
      change (pathGraph 4).Adj (![0,1] i) (![0,1] j) ↔ G.Adj i j
      fin_cases i <;> fin_cases j <;> simp [pathGraph_adj,h,h.symm]
  · have h' : ¬ G.Adj 1 0 := fun e => h e.symm
    refine ehPull (H := pathGraph 4) ⟨⟨![0,2], ?_⟩, ?_⟩ pathFour
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i j
      change (pathGraph 4).Adj (![0,2] i) (![0,2] j) ↔ G.Adj i j
      fin_cases i <;> fin_cases j <;> simp [pathGraph_adj,h,h']

end Reduction
end SixVertexEH
end

-- Source CensusDraft.lean
section
open SimpleGraph
namespace SixVertexEH.Census
noncomputable section
variable {n : ℕ} {V W : Type}

/-- Transport a module to the original graph to preserve primeness. -/
theorem primePull {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : H ≃g G) (hp : PrimeOn G Finset.univ) : PrimeOn H Finset.univ := by
  classical
  intro M hm hM
  have hi : ModuleOn G Finset.univ (M.image e) := by
    refine ⟨Finset.subset_univ _, ?_⟩
    intro x _ hx
    obtain ⟨y,rfl⟩ := e.surjective x
    have hy : y ∉ M := fun h => hx (Finset.mem_image_of_mem _ h)
    rcases hm.2 y (Finset.mem_univ _) hy with ha | ha
    · left
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact e.map_rel_iff.mpr (ha w hw)
    · right
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact fun adj => ha w hw (e.map_rel_iff.mp adj)
  have h := hp _ hi (by rwa [Finset.card_image_of_injective _ e.injective])
  apply Finset.eq_univ_of_forall
  intro x
  have hx : e x ∈ M.image e := by rw [h]; exact Finset.mem_univ _
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
  exact e.injective he ▸ hy

/-- Complement both graphs of an induced isomorphism. -/
def complIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro i j
    change Hᶜ.Adj (e i) (e j) ↔ Gᶜ.Adj i j
    rw [compl_adj, compl_adj, e.injective.ne_iff, e.map_rel_iff]

/-- A finite permutation from the two inverse tables. -/
def perm (p q : Fin n → Fin n) (h : (∀ i, q (p i) = i) ∧ (∀ i, p (q i) = i)) :
    Equiv.Perm (Fin n) := ⟨p, q, h.1, h.2⟩

/-- Encode one adjacency as a bit. -/
def entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : Bool := decide (G.Adj i j)

theorem entry_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    entry G i j = entry G j i := by
  simp [entry, G.adj_comm i j]

/-- Primeness prohibits agreement with one fixed column on all rows outside M. -/
theorem noModule [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : PrimeOn G Finset.univ) (M : Finset V) (r : V)
    (hn : 2 ≤ M.card) (hproper : M ≠ Finset.univ)
    (h : ∀ i, i ∉ M → ∀ j ∈ M, entry G i j = entry G i r) : False := by
  apply hproper
  refine hp M ⟨Finset.subset_univ _, ?_⟩ hn
  intro i _ hi
  have hh := h i hi
  simp only [entry, decide_eq_decide] at hh
  by_cases hr : G.Adj i r
  · exact Or.inl (fun j hj => (hh j hj).mpr hr)
  · exact Or.inr (fun j hj adj => hr ((hh j hj).mp adj))

/-- A labelling minimizing a finite score is minimal against every further permutation. -/
theorem minimal {k : ℕ}
    (score : (Fin n → Fin n) → BitVec k) :
    ∃ p : Equiv.Perm (Fin n), ∀ q : Equiv.Perm (Fin n), score p ≤ score (p ∘ q) := by
  classical
  have he : ∃ m : ℕ, ∃ p : Equiv.Perm (Fin n), (score p).toNat = m :=
    ⟨_, Equiv.refl _, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec he
  refine ⟨p, fun q => ?_⟩
  rw [BitVec.le_def, hp]
  exact Nat.find_min' he ⟨q.trans p, rfl⟩

/-- Check both branches of a binary choice, with a small elimination rule. -/
def every (f : Bool → Bool) : Bool := f false && f true

theorem ofEvery {f : Bool → Bool} (h : every f = true) (x : Bool) : f x = true := by
  rw [every, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

namespace Order3
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- Bits of the upper triangle, in lexicographic order. -/
def pack (a01 a02 a12 : Bool) : BitVec 3 :=
  BitVec.ofBoolListBE [a01, a02, a12]

/-- Score of the labelling f, smaller meaning earlier in lexicographic order. -/
def score (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (f : Fin 3 → Fin 3) : BitVec 3 :=
  pack (entry G (f 0) (f 1))
    (entry G (f 0) (f 2))
    (entry G (f 1) (f 2))

def test (a01 a02 a12 : Bool) : Bool :=
  decide (pack a01 a02 a12 ≤
      pack a01 a12 a02 →
    pack a01 a02 a12 ≤
      pack a02 a01 a12 →
    ¬ (a12 = a02) →
    ¬ (a02 = a01) →
      False)

theorem allTests : (every fun a01 =>  every fun a02 =>  every fun a12 => test a01 a02 a12) = true := by
  decide +kernel

/-- The finite elimination step uses only selected permutations and module tests. -/
theorem bits (a01 a02 a12 : Bool)
    (h0 : pack a01 a02 a12 ≤
      pack a01 a12 a02)
    (h1 : pack a01 a02 a12 ≤
      pack a02 a01 a12)
    (h2 : ¬ (a12 = a02))
    (h3 : ¬ (a02 = a01))
    : False := by
  have h := ofEvery (ofEvery (ofEvery (allTests) a01) a02) a12
  unfold test at h
  exact of_decide_eq_true h h0 h1 h2 h3

theorem minCases (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hp : PrimeOn G Finset.univ)
    (h : ∀ p : Equiv.Perm (Fin 3), score G id ≤ score G p) :
    False := by
  apply bits (entry G 0 1) (entry G 0 2) (entry G 1 2)
  · have hm := h (perm ![1,0,2] ![1,0,2] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 0 2) at hm
    rw [entry_symm G 1 0] at hm
    exact hm
  · have hm := h (perm ![0,2,1] ![0,2,1] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 2 1) at hm
    rw [entry_symm G 2 1] at hm
    exact hm
  · intro e21
    apply noModule G hp {0, 1} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]
  · intro e02
    apply noModule G hp {1, 2} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption

theorem noPrime (G : SimpleGraph (Fin 3)) (hp : PrimeOn G Finset.univ) : False := by
  classical
  obtain ⟨p, hmin⟩ := minimal (score G)
  exact minCases (G.comap p) (primePull (Iso.comap p G) hp) hmin

end Order3

namespace Order4
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- Bits of the upper triangle, in lexicographic order. -/
def pack (a01 a02 a03 a12 a13 a23 : Bool) : BitVec 6 :=
  BitVec.ofBoolListBE [a01, a02, a03, a12, a13, a23]

/-- Score of the labelling f, smaller meaning earlier in lexicographic order. -/
def score (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (f : Fin 4 → Fin 4) : BitVec 6 :=
  pack (entry G (f 0) (f 1))
    (entry G (f 0) (f 2))
    (entry G (f 0) (f 3))
    (entry G (f 1) (f 2))
    (entry G (f 1) (f 3))
    (entry G (f 2) (f 3))

theorem unpack (a01 a02 a03 a12 a13 a23 b01 b02 b03 b12 b13 b23 : Bool)
    (h : pack a01 a02 a03 a12 a13 a23 = pack b01 b02 b03 b12 b13 b23) :
    a01 = b01 ∧ a02 = b02 ∧ a03 = b03 ∧ a12 = b12 ∧ a13 = b13 ∧ a23 = b23 := by
  unfold pack at h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 0) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 1) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 2) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 3) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 4) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 5) h

/-- Equality of the scores determines the entire induced isomorphism. -/
theorem matchScore (G H : SimpleGraph (Fin 4)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (q : Equiv.Perm (Fin 4)) (h : score G id = score H q) : Nonempty (G ≃g H) := by
  obtain ⟨e01, e02, e03, e12, e13, e23⟩ := unpack _ _ _ _ _ _ _ _ _ _ _ _ h
  simp only [entry, decide_eq_decide, id_eq] at *
  refine ⟨⟨q, ?_⟩⟩
  intro i j
  change H.Adj (q i) (q j) ↔ G.Adj i j

  fin_cases i <;> fin_cases j <;> first
    | exact iff_of_false (by exact fun h => h.ne rfl) (by exact fun h => h.ne rfl)
    | exact Iff.symm (by assumption)
    | rw [H.adj_comm, G.adj_comm]; exact Iff.symm (by assumption)

def test (a01 a02 a03 a12 a13 a23 : Bool) : Bool :=
  decide (pack a01 a02 a03 a12 a13 a23 ≤
      pack a01 a12 a13 a02 a03 a23 →
    pack a01 a02 a03 a12 a13 a23 ≤
      pack a02 a01 a03 a12 a23 a13 →
    pack a01 a02 a03 a12 a13 a23 ≤
      pack a01 a03 a02 a13 a12 a23 →
    ¬ (a02 = a01 ∧ a23 = a13) →
    ¬ (a12 = a02 ∧ a13 = a03) →
      pack a01 a02 a03 a12 a13 a23 = 13)

theorem allTests : (every fun a01 =>  every fun a02 =>  every fun a03 =>  every fun a12 =>  every fun a13 =>  every fun a23 => test a01 a02 a03 a12 a13 a23) = true := by
  decide +kernel

/-- The finite elimination step uses only selected permutations and module tests. -/
theorem bits (a01 a02 a03 a12 a13 a23 : Bool)
    (h0 : pack a01 a02 a03 a12 a13 a23 ≤
      pack a01 a12 a13 a02 a03 a23)
    (h1 : pack a01 a02 a03 a12 a13 a23 ≤
      pack a02 a01 a03 a12 a23 a13)
    (h2 : pack a01 a02 a03 a12 a13 a23 ≤
      pack a01 a03 a02 a13 a12 a23)
    (h3 : ¬ (a02 = a01 ∧ a23 = a13))
    (h4 : ¬ (a12 = a02 ∧ a13 = a03))
    : pack a01 a02 a03 a12 a13 a23 = 13 := by
  have h := ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (allTests) a01) a02) a03) a12) a13) a23
  unfold test at h
  exact of_decide_eq_true h h0 h1 h2 h3 h4

theorem minCases (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (hp : PrimeOn G Finset.univ)
    (h : ∀ p : Equiv.Perm (Fin 4), score G id ≤ score G p) :
    score G id = 13 := by
  apply bits (entry G 0 1) (entry G 0 2) (entry G 0 3) (entry G 1 2) (entry G 1 3) (entry G 2 3)
  · have hm := h (perm ![1,0,2,3] ![1,0,2,3] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 1 3) (entry G 0 2) (entry G 0 3) (entry G 2 3) at hm
    rw [entry_symm G 1 0] at hm
    exact hm
  · have hm := h (perm ![0,2,1,3] ![0,2,1,3] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 0 3) (entry G 2 1) (entry G 2 3) (entry G 1 3) at hm
    rw [entry_symm G 2 1] at hm
    exact hm
  · have hm := h (perm ![0,1,3,2] ![0,1,3,2] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 3) (entry G 0 2) (entry G 1 3) (entry G 1 2) (entry G 3 2) at hm
    rw [entry_symm G 3 2] at hm
    exact hm
  · rintro ⟨e02, e32⟩
    apply noModule G hp {1, 2} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 1, entry_symm G _ _]
  · rintro ⟨e21, e31⟩
    apply noModule G hp {0, 1} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]

/-- Coverage by the explicit list and its complements. -/
theorem cover (G : SimpleGraph (Fin 4)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [pathGraph 4], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) := by
  classical
  obtain ⟨p, hmin⟩ := minimal (score G)
  let K := G.comap p
  let e : K ≃g G := Iso.comap p G
  have hk : ∀ q : Equiv.Perm (Fin 4), score K id ≤ score K q := by
    intro q
    exact hmin q
  rcases minCases K (primePull e hp) hk with h
  · refine ⟨pathGraph 4, by simp, ?_⟩
    have he : Nonempty (K ≃g (pathGraph 4)) := by
      apply matchScore K _ (perm ![0,3,2,1] ![0,3,2,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
end Order4

namespace Order5
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- Bits of the upper triangle, in lexicographic order. -/
def pack (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool) : BitVec 10 :=
  BitVec.ofBoolListBE [a01, a02, a03, a04, a12, a13, a14, a23, a24, a34]

/-- Score of the labelling f, smaller meaning earlier in lexicographic order. -/
def score (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (f : Fin 5 → Fin 5) : BitVec 10 :=
  pack (entry G (f 0) (f 1))
    (entry G (f 0) (f 2))
    (entry G (f 0) (f 3))
    (entry G (f 0) (f 4))
    (entry G (f 1) (f 2))
    (entry G (f 1) (f 3))
    (entry G (f 1) (f 4))
    (entry G (f 2) (f 3))
    (entry G (f 2) (f 4))
    (entry G (f 3) (f 4))

theorem unpack (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool)
    (h : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = pack b01 b02 b03 b04 b12 b13 b14 b23 b24 b34) :
    a01 = b01 ∧ a02 = b02 ∧ a03 = b03 ∧ a04 = b04 ∧ a12 = b12 ∧ a13 = b13 ∧ a14 = b14 ∧ a23 = b23 ∧ a24 = b24 ∧ a34 = b34 := by
  unfold pack at h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 0) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 1) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 2) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 3) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 4) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 5) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 6) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 7) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 8) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 9) h

/-- Equality of the scores determines the entire induced isomorphism. -/
theorem matchScore (G H : SimpleGraph (Fin 5)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (q : Equiv.Perm (Fin 5)) (h : score G id = score H q) : Nonempty (G ≃g H) := by
  obtain ⟨e01, e02, e03, e04, e12, e13, e14, e23, e24, e34⟩ := unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  simp only [entry, decide_eq_decide, id_eq] at *
  refine ⟨⟨q, ?_⟩⟩
  intro i j
  change H.Adj (q i) (q j) ↔ G.Adj i j

  fin_cases i <;> fin_cases j <;> first
    | exact iff_of_false (by exact fun h => h.ne rfl) (by exact fun h => h.ne rfl)
    | exact Iff.symm (by assumption)
    | rw [H.adj_comm, G.adj_comm]; exact Iff.symm (by assumption)

def test (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool) : Bool :=
  decide (pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a12 a13 a14 a02 a03 a04 a23 a24 a34 →
    pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a02 a01 a03 a04 a12 a23 a24 a13 a14 a34 →
    pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a03 a02 a04 a13 a12 a14 a23 a34 a24 →
    pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a02 a04 a03 a12 a14 a13 a24 a23 a34 →
    ¬ (a02 = a01 ∧ a23 = a13 ∧ a24 = a14) →
    ¬ (a03 = a02 ∧ a13 = a12 ∧ a34 = a24) →
    pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a13 a12 a14 a03 a02 a04 a23 a34 a24 →
    ¬ (a12 = a02 ∧ a13 = a03 ∧ a14 = a04) →
    ¬ (a14 = a04 ∧ a24 = a04 ∧ a34 = a04) →
    ¬ (a02 = a01 ∧ a03 = a01 ∧ a04 = a01) →
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 87 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 236 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 86 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 237)

theorem allTests : (every fun a01 =>  every fun a02 =>  every fun a03 =>  every fun a04 =>  every fun a12 =>  every fun a13 =>  every fun a14 =>  every fun a23 =>  every fun a24 =>  every fun a34 => test a01 a02 a03 a04 a12 a13 a14 a23 a24 a34) = true := by
  decide +kernel

/-- The finite elimination step uses only selected permutations and module tests. -/
theorem bits (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool)
    (h0 : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a12 a13 a14 a02 a03 a04 a23 a24 a34)
    (h1 : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a02 a01 a03 a04 a12 a23 a24 a13 a14 a34)
    (h2 : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a03 a02 a04 a13 a12 a14 a23 a34 a24)
    (h3 : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a02 a04 a03 a12 a14 a13 a24 a23 a34)
    (h4 : ¬ (a02 = a01 ∧ a23 = a13 ∧ a24 = a14))
    (h5 : ¬ (a03 = a02 ∧ a13 = a12 ∧ a34 = a24))
    (h6 : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 ≤
      pack a01 a13 a12 a14 a03 a02 a04 a23 a34 a24)
    (h7 : ¬ (a12 = a02 ∧ a13 = a03 ∧ a14 = a04))
    (h8 : ¬ (a14 = a04 ∧ a24 = a04 ∧ a34 = a04))
    (h9 : ¬ (a02 = a01 ∧ a03 = a01 ∧ a04 = a01))
    : pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 87 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 236 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 86 ∨
      pack a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 = 237 := by
  have h := ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (allTests) a01) a02) a03) a04) a12) a13) a14) a23) a24) a34
  unfold test at h
  exact of_decide_eq_true h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem minCases (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hp : PrimeOn G Finset.univ)
    (h : ∀ p : Equiv.Perm (Fin 5), score G id ≤ score G p) :
    score G id = 87 ∨
      score G id = 236 ∨
      score G id = 86 ∨
      score G id = 237 := by
  apply bits (entry G 0 1) (entry G 0 2) (entry G 0 3) (entry G 0 4) (entry G 1 2) (entry G 1 3) (entry G 1 4) (entry G 2 3) (entry G 2 4) (entry G 3 4)
  · have hm := h (perm ![1,0,2,3,4] ![1,0,2,3,4] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 1 3) (entry G 1 4) (entry G 0 2) (entry G 0 3) (entry G 0 4) (entry G 2 3) (entry G 2 4) (entry G 3 4) at hm
    rw [entry_symm G 1 0] at hm
    exact hm
  · have hm := h (perm ![0,2,1,3,4] ![0,2,1,3,4] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 0 3) (entry G 0 4) (entry G 2 1) (entry G 2 3) (entry G 2 4) (entry G 1 3) (entry G 1 4) (entry G 3 4) at hm
    rw [entry_symm G 2 1] at hm
    exact hm
  · have hm := h (perm ![0,1,3,2,4] ![0,1,3,2,4] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 3) (entry G 0 2) (entry G 0 4) (entry G 1 3) (entry G 1 2) (entry G 1 4) (entry G 3 2) (entry G 3 4) (entry G 2 4) at hm
    rw [entry_symm G 3 2] at hm
    exact hm
  · have hm := h (perm ![0,1,2,4,3] ![0,1,2,4,3] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 2) (entry G 0 4) (entry G 0 3) (entry G 1 2) (entry G 1 4) (entry G 1 3) (entry G 2 4) (entry G 2 3) (entry G 4 3) at hm
    rw [entry_symm G 4 3] at hm
    exact hm
  · rintro ⟨e02, e32, e42⟩
    apply noModule G hp {1, 2} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 1, entry_symm G _ _]
  · rintro ⟨e03, e13, e43⟩
    apply noModule G hp {2, 3} 2 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 2, entry_symm G _ _]
  · have hm := h (perm ![1,0,3,2,4] ![1,0,3,2,4] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 3) (entry G 1 2) (entry G 1 4) (entry G 0 3) (entry G 0 2) (entry G 0 4) (entry G 3 2) (entry G 3 4) (entry G 2 4) at hm
    rw [entry_symm G 1 0, entry_symm G 3 2] at hm
    exact hm
  · rintro ⟨e21, e31, e41⟩
    apply noModule G hp {0, 1} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]
  · rintro ⟨e41, e42, e43⟩
    apply noModule G hp {0, 1, 2, 3} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl | rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]
  · rintro ⟨e02, e03, e04⟩
    apply noModule G hp {1, 2, 3, 4} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl | rfl | rfl
    all_goals first | rfl | assumption

/-- Coverage by the explicit list and its complements. -/
theorem cover (G : SimpleGraph (Fin 5)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [bull, cycleGraph 5, pathGraph 5], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) := by
  classical
  obtain ⟨p, hmin⟩ := minimal (score G)
  let K := G.comap p
  let e : K ≃g G := Iso.comap p G
  have hk : ∀ q : Equiv.Perm (Fin 5), score K id ≤ score K q := by
    intro q
    exact hmin q
  rcases minCases K (primePull e hp) hk with h | h | h | h
  · refine ⟨bull, by simp, ?_⟩
    have he : Nonempty (K ≃g (bull)) := by
      unfold bull
      apply matchScore K _ (perm ![3,4,2,1,0] ![4,3,2,0,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨cycleGraph 5, by simp, ?_⟩
    have he : Nonempty (K ≃g (cycleGraph 5)) := by
      apply matchScore K _ (perm ![0,2,3,4,1] ![0,4,1,2,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨pathGraph 5, by simp, ?_⟩
    have he : Nonempty (K ≃g (pathGraph 5)) := by
      apply matchScore K _ (perm ![0,4,2,3,1] ![0,4,2,3,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨pathGraph 5, by simp, ?_⟩
    have he : Nonempty (K ≃g (pathGraph 5)ᶜ) := by
      apply matchScore K _ (perm ![2,1,3,0,4] ![3,1,0,2,4] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
end Order5

namespace Order6
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- Bits of the upper triangle, in lexicographic order. -/
def pack (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : Bool) : BitVec 15 :=
  BitVec.ofBoolListBE [a01, a02, a03, a04, a05, a12, a13, a14, a15, a23, a24, a25, a34, a35, a45]

/-- Score of the labelling f, smaller meaning earlier in lexicographic order. -/
def score (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (f : Fin 6 → Fin 6) : BitVec 15 :=
  pack (entry G (f 0) (f 1))
    (entry G (f 0) (f 2))
    (entry G (f 0) (f 3))
    (entry G (f 0) (f 4))
    (entry G (f 0) (f 5))
    (entry G (f 1) (f 2))
    (entry G (f 1) (f 3))
    (entry G (f 1) (f 4))
    (entry G (f 1) (f 5))
    (entry G (f 2) (f 3))
    (entry G (f 2) (f 4))
    (entry G (f 2) (f 5))
    (entry G (f 3) (f 4))
    (entry G (f 3) (f 5))
    (entry G (f 4) (f 5))

theorem unpack (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool)
    (h : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = pack b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45) :
    a01 = b01 ∧ a02 = b02 ∧ a03 = b03 ∧ a04 = b04 ∧ a05 = b05 ∧ a12 = b12 ∧ a13 = b13 ∧ a14 = b14 ∧ a15 = b15 ∧ a23 = b23 ∧ a24 = b24 ∧ a25 = b25 ∧ a34 = b34 ∧ a35 = b35 ∧ a45 = b45 := by
  unfold pack at h
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 0) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 1) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 2) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 3) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 4) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 5) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 6) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 7) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 8) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 9) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 10) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 11) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 12) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 13) h
  · simpa [List.getD] using congrArg (fun x => x.getMsbD 14) h

/-- Equality of the scores determines the entire induced isomorphism. -/
theorem matchScore (G H : SimpleGraph (Fin 6)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (q : Equiv.Perm (Fin 6)) (h : score G id = score H q) : Nonempty (G ≃g H) := by
  obtain ⟨e01, e02, e03, e04, e05, e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩ := unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  simp only [entry, decide_eq_decide, id_eq] at *
  refine ⟨⟨q, ?_⟩⟩
  intro i j
  change H.Adj (q i) (q j) ↔ G.Adj i j

  fin_cases i <;> fin_cases j <;> first
    | exact iff_of_false (by exact fun h => h.ne rfl) (by exact fun h => h.ne rfl)
    | exact Iff.symm (by assumption)
    | rw [H.adj_comm, G.adj_comm]; exact Iff.symm (by assumption)

def test (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : Bool) : Bool :=
  decide (pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a13 a14 a15 a02 a03 a04 a05 a23 a24 a25 a34 a35 a45 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a03 a04 a05 a12 a23 a24 a25 a13 a14 a15 a34 a35 a45 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a03 a02 a04 a05 a13 a12 a14 a15 a23 a34 a35 a24 a25 a45 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a02 a04 a03 a05 a12 a14 a13 a15 a24 a23 a25 a34 a45 a35 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a02 a03 a05 a04 a12 a13 a15 a14 a23 a25 a24 a35 a34 a45 →
    ¬ (a02 = a01 ∧ a23 = a13 ∧ a24 = a14 ∧ a25 = a15) →
    ¬ (a03 = a02 ∧ a13 = a12 ∧ a34 = a24 ∧ a35 = a25) →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a14 a15 a12 a13 a04 a05 a02 a03 a45 a24 a34 a25 a35 a23 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a04 a03 a05 a12 a24 a23 a25 a14 a13 a15 a34 a45 a35 →
    ¬ (a12 = a02 ∧ a13 = a03 ∧ a14 = a04 ∧ a15 = a05) →
    ¬ (a15 = a05 ∧ a25 = a05 ∧ a35 = a05 ∧ a45 = a05) →
    ¬ (a02 = a01 ∧ a03 = a01 ∧ a04 = a01 ∧ a05 = a01) →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a13 a12 a14 a15 a03 a02 a04 a05 a23 a34 a35 a24 a25 a45 →
    ¬ (a04 = a03 ∧ a14 = a13 ∧ a24 = a23 ∧ a45 = a35) →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a13 a15 a14 a02 a03 a05 a04 a23 a25 a24 a35 a34 a45 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a14 a13 a15 a02 a04 a03 a05 a24 a23 a25 a34 a45 a35 →
    pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a03 a05 a04 a12 a23 a25 a24 a13 a15 a14 a35 a34 a45 →
    ¬ (a05 = a04 ∧ a15 = a14 ∧ a25 = a24 ∧ a35 = a34) →
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1199 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1271 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1469 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1261 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1187 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3959 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1198 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3453 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1270 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3449 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1196 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 7917 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1191 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3447 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3440 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 7916 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1197 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3887 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1260 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3958 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1465 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3443 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3448 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3885 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3441 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3452)

theorem allTests : (every fun a01 =>  every fun a02 =>  every fun a03 =>  every fun a04 =>  every fun a05 =>  every fun a12 =>  every fun a13 =>  every fun a14 =>  every fun a15 =>  every fun a23 =>  every fun a24 =>  every fun a25 =>  every fun a34 =>  every fun a35 =>  every fun a45 => test a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45) = true := by
  decide +kernel

/-- The finite elimination step uses only selected permutations and module tests. -/
theorem bits (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : Bool)
    (h0 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a13 a14 a15 a02 a03 a04 a05 a23 a24 a25 a34 a35 a45)
    (h1 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a03 a04 a05 a12 a23 a24 a25 a13 a14 a15 a34 a35 a45)
    (h2 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a03 a02 a04 a05 a13 a12 a14 a15 a23 a34 a35 a24 a25 a45)
    (h3 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a02 a04 a03 a05 a12 a14 a13 a15 a24 a23 a25 a34 a45 a35)
    (h4 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a02 a03 a05 a04 a12 a13 a15 a14 a23 a25 a24 a35 a34 a45)
    (h5 : ¬ (a02 = a01 ∧ a23 = a13 ∧ a24 = a14 ∧ a25 = a15))
    (h6 : ¬ (a03 = a02 ∧ a13 = a12 ∧ a34 = a24 ∧ a35 = a25))
    (h7 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a14 a15 a12 a13 a04 a05 a02 a03 a45 a24 a34 a25 a35 a23)
    (h8 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a04 a03 a05 a12 a24 a23 a25 a14 a13 a15 a34 a45 a35)
    (h9 : ¬ (a12 = a02 ∧ a13 = a03 ∧ a14 = a04 ∧ a15 = a05))
    (h10 : ¬ (a15 = a05 ∧ a25 = a05 ∧ a35 = a05 ∧ a45 = a05))
    (h11 : ¬ (a02 = a01 ∧ a03 = a01 ∧ a04 = a01 ∧ a05 = a01))
    (h12 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a13 a12 a14 a15 a03 a02 a04 a05 a23 a34 a35 a24 a25 a45)
    (h13 : ¬ (a04 = a03 ∧ a14 = a13 ∧ a24 = a23 ∧ a45 = a35))
    (h14 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a13 a15 a14 a02 a03 a05 a04 a23 a25 a24 a35 a34 a45)
    (h15 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a01 a12 a14 a13 a15 a02 a04 a03 a05 a24 a23 a25 a34 a45 a35)
    (h16 : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≤
      pack a02 a01 a03 a05 a04 a12 a23 a25 a24 a13 a15 a14 a35 a34 a45)
    (h17 : ¬ (a05 = a04 ∧ a15 = a14 ∧ a25 = a24 ∧ a35 = a34))
    : pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1199 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1271 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1469 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1261 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1187 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3959 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1198 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3453 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1270 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3449 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1196 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 7917 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1191 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3447 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3440 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 7916 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1197 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3887 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1260 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3958 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 1465 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3443 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3448 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3885 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3441 ∨
      pack a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 = 3452 := by
  have h := ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (ofEvery (allTests) a01) a02) a03) a04) a05) a12) a13) a14) a15) a23) a24) a25) a34) a35) a45
  unfold test at h
  exact of_decide_eq_true h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17

theorem minCases (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hp : PrimeOn G Finset.univ)
    (h : ∀ p : Equiv.Perm (Fin 6), score G id ≤ score G p) :
    score G id = 1199 ∨
      score G id = 1271 ∨
      score G id = 1469 ∨
      score G id = 1261 ∨
      score G id = 1187 ∨
      score G id = 3959 ∨
      score G id = 1198 ∨
      score G id = 3453 ∨
      score G id = 1270 ∨
      score G id = 3449 ∨
      score G id = 1196 ∨
      score G id = 7917 ∨
      score G id = 1191 ∨
      score G id = 3447 ∨
      score G id = 3440 ∨
      score G id = 7916 ∨
      score G id = 1197 ∨
      score G id = 3887 ∨
      score G id = 1260 ∨
      score G id = 3958 ∨
      score G id = 1465 ∨
      score G id = 3443 ∨
      score G id = 3448 ∨
      score G id = 3885 ∨
      score G id = 3441 ∨
      score G id = 3452 := by
  apply bits (entry G 0 1) (entry G 0 2) (entry G 0 3) (entry G 0 4) (entry G 0 5) (entry G 1 2) (entry G 1 3) (entry G 1 4) (entry G 1 5) (entry G 2 3) (entry G 2 4) (entry G 2 5) (entry G 3 4) (entry G 3 5) (entry G 4 5)
  · have hm := h (perm ![1,0,2,3,4,5] ![1,0,2,3,4,5] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 1 3) (entry G 1 4) (entry G 1 5) (entry G 0 2) (entry G 0 3) (entry G 0 4) (entry G 0 5) (entry G 2 3) (entry G 2 4) (entry G 2 5) (entry G 3 4) (entry G 3 5) (entry G 4 5) at hm
    rw [entry_symm G 1 0] at hm
    exact hm
  · have hm := h (perm ![0,2,1,3,4,5] ![0,2,1,3,4,5] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 0 3) (entry G 0 4) (entry G 0 5) (entry G 2 1) (entry G 2 3) (entry G 2 4) (entry G 2 5) (entry G 1 3) (entry G 1 4) (entry G 1 5) (entry G 3 4) (entry G 3 5) (entry G 4 5) at hm
    rw [entry_symm G 2 1] at hm
    exact hm
  · have hm := h (perm ![0,1,3,2,4,5] ![0,1,3,2,4,5] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 3) (entry G 0 2) (entry G 0 4) (entry G 0 5) (entry G 1 3) (entry G 1 2) (entry G 1 4) (entry G 1 5) (entry G 3 2) (entry G 3 4) (entry G 3 5) (entry G 2 4) (entry G 2 5) (entry G 4 5) at hm
    rw [entry_symm G 3 2] at hm
    exact hm
  · have hm := h (perm ![0,1,2,4,3,5] ![0,1,2,4,3,5] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 2) (entry G 0 4) (entry G 0 3) (entry G 0 5) (entry G 1 2) (entry G 1 4) (entry G 1 3) (entry G 1 5) (entry G 2 4) (entry G 2 3) (entry G 2 5) (entry G 4 3) (entry G 4 5) (entry G 3 5) at hm
    rw [entry_symm G 4 3] at hm
    exact hm
  · have hm := h (perm ![0,1,2,3,5,4] ![0,1,2,3,5,4] (by decide))
    change score G id ≤ pack (entry G 0 1) (entry G 0 2) (entry G 0 3) (entry G 0 5) (entry G 0 4) (entry G 1 2) (entry G 1 3) (entry G 1 5) (entry G 1 4) (entry G 2 3) (entry G 2 5) (entry G 2 4) (entry G 3 5) (entry G 3 4) (entry G 5 4) at hm
    rw [entry_symm G 5 4] at hm
    exact hm
  · rintro ⟨e02, e32, e42, e52⟩
    apply noModule G hp {1, 2} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 1, entry_symm G _ _]
  · rintro ⟨e03, e13, e43, e53⟩
    apply noModule G hp {2, 3} 2 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 2, entry_symm G _ _]
  · have hm := h (perm ![1,0,4,5,2,3] ![1,0,4,5,2,3] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 4) (entry G 1 5) (entry G 1 2) (entry G 1 3) (entry G 0 4) (entry G 0 5) (entry G 0 2) (entry G 0 3) (entry G 4 5) (entry G 4 2) (entry G 4 3) (entry G 5 2) (entry G 5 3) (entry G 2 3) at hm
    rw [entry_symm G 1 0, entry_symm G 4 2, entry_symm G 4 3, entry_symm G 5 2, entry_symm G 5 3] at hm
    exact hm
  · have hm := h (perm ![0,2,1,4,3,5] ![0,2,1,4,3,5] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 0 4) (entry G 0 3) (entry G 0 5) (entry G 2 1) (entry G 2 4) (entry G 2 3) (entry G 2 5) (entry G 1 4) (entry G 1 3) (entry G 1 5) (entry G 4 3) (entry G 4 5) (entry G 3 5) at hm
    rw [entry_symm G 2 1, entry_symm G 4 3] at hm
    exact hm
  · rintro ⟨e21, e31, e41, e51⟩
    apply noModule G hp {0, 1} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]
  · rintro ⟨e51, e52, e53, e54⟩
    apply noModule G hp {0, 1, 2, 3, 4} 0 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | rwa [entry_symm G _ 0, entry_symm G _ _]
  · rintro ⟨e02, e03, e04, e05⟩
    apply noModule G hp {1, 2, 3, 4, 5} 1 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | assumption
  · have hm := h (perm ![1,0,3,2,4,5] ![1,0,3,2,4,5] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 3) (entry G 1 2) (entry G 1 4) (entry G 1 5) (entry G 0 3) (entry G 0 2) (entry G 0 4) (entry G 0 5) (entry G 3 2) (entry G 3 4) (entry G 3 5) (entry G 2 4) (entry G 2 5) (entry G 4 5) at hm
    rw [entry_symm G 1 0, entry_symm G 3 2] at hm
    exact hm
  · rintro ⟨e04, e14, e24, e54⟩
    apply noModule G hp {3, 4} 3 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption | rwa [entry_symm G _ 3, entry_symm G _ _]
  · have hm := h (perm ![1,0,2,3,5,4] ![1,0,2,3,5,4] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 1 3) (entry G 1 5) (entry G 1 4) (entry G 0 2) (entry G 0 3) (entry G 0 5) (entry G 0 4) (entry G 2 3) (entry G 2 5) (entry G 2 4) (entry G 3 5) (entry G 3 4) (entry G 5 4) at hm
    rw [entry_symm G 1 0, entry_symm G 5 4] at hm
    exact hm
  · have hm := h (perm ![1,0,2,4,3,5] ![1,0,2,4,3,5] (by decide))
    change score G id ≤ pack (entry G 1 0) (entry G 1 2) (entry G 1 4) (entry G 1 3) (entry G 1 5) (entry G 0 2) (entry G 0 4) (entry G 0 3) (entry G 0 5) (entry G 2 4) (entry G 2 3) (entry G 2 5) (entry G 4 3) (entry G 4 5) (entry G 3 5) at hm
    rw [entry_symm G 1 0, entry_symm G 4 3] at hm
    exact hm
  · have hm := h (perm ![0,2,1,3,5,4] ![0,2,1,3,5,4] (by decide))
    change score G id ≤ pack (entry G 0 2) (entry G 0 1) (entry G 0 3) (entry G 0 5) (entry G 0 4) (entry G 2 1) (entry G 2 3) (entry G 2 5) (entry G 2 4) (entry G 1 3) (entry G 1 5) (entry G 1 4) (entry G 3 5) (entry G 3 4) (entry G 5 4) at hm
    rw [entry_symm G 2 1, entry_symm G 5 4] at hm
    exact hm
  · rintro ⟨e05, e15, e25, e35⟩
    apply noModule G hp {4, 5} 4 (by decide) (by decide)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> try exact (hi (by decide)).elim
    all_goals rcases hj with rfl | rfl
    all_goals first | rfl | assumption

/-- Coverage by the explicit list and its complements. -/
theorem cover (G : SimpleGraph (Fin 6)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [graphN, graphJ, graphE, bird, graphF, sixPath, net, sixCycle, squareLeaves, pentagonLeaf, houseLeaf, domino, graphA], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) := by
  classical
  obtain ⟨p, hmin⟩ := minimal (score G)
  let K := G.comap p
  let e : K ≃g G := Iso.comap p G
  have hk : ∀ q : Equiv.Perm (Fin 6), score K id ≤ score K q := by
    intro q
    exact hmin q
  rcases minCases K (primePull e hp) hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨graphN, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphN)) := by
      unfold graphN
      apply matchScore K _ (perm ![2,4,0,5,3,1] ![2,5,0,4,1,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨graphN, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphN)ᶜ) := by
      unfold graphN
      apply matchScore K _ (perm ![1,5,3,0,2,4] ![3,0,4,2,5,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨graphJ, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphJ)) := by
      unfold graphJ
      apply matchScore K _ (perm ![4,0,2,1,5,3] ![1,3,2,5,0,4] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨graphJ, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphJ)ᶜ) := by
      unfold graphJ
      apply matchScore K _ (perm ![5,2,1,3,0,4] ![4,2,1,3,5,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨graphE, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphE)) := by
      unfold graphE
      apply matchScore K _ (perm ![5,0,4,3,1,2] ![1,4,5,3,2,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨graphE, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphE)ᶜ) := by
      unfold graphE
      apply matchScore K _ (perm ![2,1,3,5,0,4] ![4,1,0,2,5,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨bird, by simp, ?_⟩
    have he : Nonempty (K ≃g (bird)) := by
      unfold bird
      apply matchScore K _ (perm ![0,4,5,2,3,1] ![0,5,3,4,1,2] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨bird, by simp, ?_⟩
    have he : Nonempty (K ≃g (bird)ᶜ) := by
      unfold bird
      apply matchScore K _ (perm ![2,1,5,3,0,4] ![4,1,0,3,5,2] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨graphF, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphF)) := by
      unfold graphF
      apply matchScore K _ (perm ![4,2,0,5,1,3] ![2,4,1,5,0,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨graphF, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphF)ᶜ) := by
      unfold graphF
      apply matchScore K _ (perm ![5,1,0,3,2,4] ![2,1,4,3,5,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨sixPath, by simp, ?_⟩
    have he : Nonempty (K ≃g (sixPath)) := by
      unfold sixPath
      apply matchScore K _ (perm ![0,5,2,3,4,1] ![0,5,2,3,4,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨sixPath, by simp, ?_⟩
    have he : Nonempty (K ≃g (sixPath)ᶜ) := by
      unfold sixPath
      apply matchScore K _ (perm ![2,3,1,4,0,5] ![4,2,0,1,3,5] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨net, by simp, ?_⟩
    have he : Nonempty (K ≃g (net)) := by
      unfold net
      apply matchScore K _ (perm ![3,4,5,2,1,0] ![5,4,3,0,1,2] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨net, by simp, ?_⟩
    have he : Nonempty (K ≃g (net)ᶜ) := by
      unfold net
      apply matchScore K _ (perm ![0,1,2,3,4,5] ![0,1,2,3,4,5] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨sixCycle, by simp, ?_⟩
    have he : Nonempty (K ≃g (sixCycle)) := by
      unfold sixCycle
      apply matchScore K _ (perm ![0,2,4,3,5,1] ![0,5,1,3,2,4] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨sixCycle, by simp, ?_⟩
    have he : Nonempty (K ≃g (sixCycle)ᶜ) := by
      unfold sixCycle
      apply matchScore K _ (perm ![0,1,5,2,4,3] ![0,1,3,5,4,2] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨squareLeaves, by simp, ?_⟩
    have he : Nonempty (K ≃g (squareLeaves)) := by
      unfold squareLeaves
      apply matchScore K _ (perm ![4,5,3,2,1,0] ![5,4,3,2,0,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨squareLeaves, by simp, ?_⟩
    have he : Nonempty (K ≃g (squareLeaves)ᶜ) := by
      unfold squareLeaves
      apply matchScore K _ (perm ![0,1,3,4,2,5] ![0,1,4,2,3,5] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨pentagonLeaf, by simp, ?_⟩
    have he : Nonempty (K ≃g (pentagonLeaf)) := by
      unfold pentagonLeaf
      apply matchScore K _ (perm ![5,1,4,3,2,0] ![5,1,4,3,2,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨pentagonLeaf, by simp, ?_⟩
    have he : Nonempty (K ≃g (pentagonLeaf)ᶜ) := by
      unfold pentagonLeaf
      apply matchScore K _ (perm ![0,1,4,5,2,3] ![0,1,4,5,2,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨houseLeaf, by simp, ?_⟩
    have he : Nonempty (K ≃g (houseLeaf)) := by
      unfold houseLeaf
      apply matchScore K _ (perm ![5,2,4,3,1,0] ![5,4,1,3,2,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨houseLeaf, by simp, ?_⟩
    have he : Nonempty (K ≃g (houseLeaf)ᶜ) := by
      unfold houseLeaf
      apply matchScore K _ (perm ![1,4,0,2,3,5] ![2,0,3,4,1,5] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨domino, by simp, ?_⟩
    have he : Nonempty (K ≃g (domino)) := by
      unfold domino
      apply matchScore K _ (perm ![1,5,3,4,2,0] ![5,0,4,2,3,1] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨domino, by simp, ?_⟩
    have he : Nonempty (K ≃g (domino)ᶜ) := by
      unfold domino
      apply matchScore K _ (perm ![0,3,1,5,2,4] ![0,2,4,1,5,3] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
  · refine ⟨graphA, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphA)) := by
      unfold graphA
      apply matchScore K _ (perm ![5,2,4,3,0,1] ![4,5,1,3,2,0] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    exact Or.inl ⟨e.symm.trans f⟩
  · refine ⟨graphA, by simp, ?_⟩
    have he : Nonempty (K ≃g (graphA)ᶜ) := by
      unfold graphA
      apply matchScore K _ (perm ![0,1,5,4,2,3] ![0,1,4,5,3,2] (by decide))
      rw [h]; decide +kernel
    obtain ⟨f⟩ := he
    right
    have hc := complIso (e.symm.trans f)
    rw [compl_compl] at hc
    exact ⟨hc⟩
end Order6

end
end SixVertexEH.Census

namespace SixVertexEH
/-- Coverage needed from the unnumbered census in Section 2. The host here
is the candidate prime graph itself. The statement includes its complement. -/
theorem primeSixCases (G : SimpleGraph (Fin 6)) (hp : PrimeOn G Finset.univ) :
    ∃ H ∈ [graphN, graphJ, graphE, bird, graphF, sixPath, net, sixCycle, squareLeaves,
      pentagonLeaf, houseLeaf, domino, graphA], Nonempty (G ≃g H) ∨ Nonempty (Gᶜ ≃g H) := by
  exact Census.Order6.cover G hp

end SixVertexEH
end

-- Source AssemblyDraft.lean
section
open SimpleGraph
namespace SixVertexEH
namespace Reduction
variable {U V : Type}

/-- Reduce an arbitrary small prime graph to the checked list. -/
theorem smallPrime (hb : EH bull) (hc : EH (cycleGraph 5)) (hp : EH (pathGraph 5))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) (hn' : n ≤ 5)
    (hg : PrimeOn G Finset.univ) : EH G := by
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact oneVertex G
  · exact twoVertices G
  · exact (Census.Order3.noPrime G hg).elim
  · obtain ⟨H,hH,he⟩ := Census.Order4.cover G hg
    rw [List.mem_singleton] at hH
    subst H
    exact ehIsoOrCompl he pathFour
  · obtain ⟨H,hH,he⟩ := Census.Order5.cover G hg
    apply ehIsoOrCompl he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with rfl|rfl|rfl <;> assumption

/-- Theorem 2.3 reduced to the three prime inputs proved in Section 5. -/
theorem fiveFromPrimes (hb : EH bull) (hc : EH (cycleGraph 5)) (hp : EH (pathGraph 5))
    [Fintype V] [Nonempty V] (G : SimpleGraph V) (hn : Fintype.card V ≤ 5) : EH G := by
  suffices hh : ∀ n : ℕ, n ≤ 5 → ∀ {X : Type} [Fintype X] [Nonempty X],
      Fintype.card X = n → ∀ H : SimpleGraph X, EH H from hh _ hn rfl G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h5 X inst hx he H
    by_cases hprime : PrimeOn H Finset.univ
    · let p := (Fintype.equivFinOfCardEq he).symm
      let e := Iso.comap p H
      have hpos : 1 ≤ n := by rw [← he]; exact Fintype.card_pos
      exact ehPull e.symm.toEmbedding (smallPrime hb hc hp _ hpos h5 (Census.primePull e hprime))
    · apply nonprime H hprime
      intro T i j ht K
      exact ih (Fintype.card T) (by omega) (by omega) rfl K

end Reduction
end SixVertexEH


namespace SixVertexEH
namespace Reduction

/-- The positive implication of Theorem 1.1 reduced to the prime inputs,
including the smaller graphs used for nonprime contractions. -/
theorem sufficient {V : Type} [Fintype V] (H : SimpleGraph V) (hn : Fintype.card V = 6)
    (hb : EH bull) (hc : EH (cycleGraph 5)) (hp : EH (pathGraph 5))
    (hN : EH graphN) (hJ : EH graphJ) (hE : EH graphE) (hbird : EH bird)
    (hF : EH graphF) (hP : EH sixPath) (hnet : EH net) (hs : EH squareLeaves)
    (hpl : EH pentagonLeaf) (hhl : EH houseLeaf) (hd : EH domino)
    (ok : (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA))) : EH H := by
  classical
  by_cases h : PrimeOn H Finset.univ
  · let p := (Fintype.equivFinOfCardEq hn).symm
    let e := Iso.comap p H
    obtain ⟨K,hk,hi⟩ := primeSixCases _ (Census.primePull e h)
    have iso : Nonempty (H ≃g K) ∨ Nonempty (Hᶜ ≃g K) := by
      rcases hi with f|f
      · exact .inl ⟨e.symm.trans (Classical.choice f)⟩
      · exact .inr ⟨(Census.complIso e.symm).trans (Classical.choice f)⟩
    have hcy : K ≠ sixCycle := by
      rintro rfl
      exact iso.elim ok.1 ok.2.2.1
    have ha : K ≠ graphA := by
      rintro rfl
      exact iso.elim ok.2.1 ok.2.2.2
    apply ehIsoOrCompl iso
    simp only [List.mem_cons,List.not_mem_nil,or_false,hcy,ha,false_or] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · apply nonprime H h
    intro X inst hx hx' G
    exact fiveFromPrimes hb hc hp G (by omega)
end Reduction
end SixVertexEH
end
