import Proof26
import ErdosHajnal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import SixCycle
import SixCycle.AllowedPairs
import SixCycle.Alphabet
import SixCycle.ColouredGraph
import SixCycle.Degree
import SixCycle.Labels
import SixCycle.Sampling
import SixCycle.Verification
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Source XObstruction.lean
section
/-!
# The joint obstruction for the negative side of the six-vertex paper

The two main checks are SixVertexEH.jointWitnessTest and
SixVertexEH.classificationNecessary. The latter proves only the forward
implication of Theorem 1.1. The common definitions and the sufficient implication come from HEnd.

Source of the sampled word construction and the apex lemmas: T. Dai, J. Ma,
Y. Wang and Z. Zhao, dct-cell/graph-theory-results, erdos-hajnal/lean.
The revision is identified in the source of the sampling argument below.
The local word obstruction, including the two-square argument, is taken
from the earlier Lean development of the six-vertex project.

We keep the fixed-distance word witness in the construction, rule out A
using the two-square argument, and use invariance of the apex along token
slides to rule out rotations on that very same graph. Induced exclusions
use graph embeddings throughout. No hypothesis about simultaneous exclusion
is assumed. No theorem with a proof placeholder is imported from the draft.
-/

section
open SimpleGraph
namespace SixCycle

/-- Occurrence in a fixed-distance word graph, without any requirement on its order. -/
def WordTarget {V : Type} (H : SimpleGraph V) : Prop :=
  ∃ (Ω α : Type) (_ : DecidableEq Ω) (_ : Fintype Ω)
    (d R D E r k kJ : ℕ) (X : GraphData Ω α d R D E r k kJ)
    (W : Finset (Ω → α)),
      Geo.FixedDistance (X.parts.rowSets X.h) (X.parts.indices X.h) X.f W ∧
      Nonempty (H ↪g X.induced W)

theorem WordTarget.pull {V U : Type} {H : SimpleGraph V} {G : SimpleGraph U}
    (hw : WordTarget G) (g : H ↪g G) : WordTarget H := by
  obtain ⟨Ω, α, dec, ft, d, R, D, E, r, k, kJ, X, W, hd, ⟨f⟩⟩ := hw
  exact ⟨Ω, α, dec, ft, d, R, D, E, r, k, kJ, X, W, hd, ⟨f.comp g⟩⟩

end SixCycle

end

section

/- Adapted from Tianyue Dai, Jie Ma, Yanmohan Wang and Ziyuan Zhao,
   dct-cell/graph-theory-results, erdos-hajnal/lean, commit
   a3a690cb91b5e7598a9222cd6c4045dc8edc2e20.
   Retain the embedding of the complement into a word graph using the same sample. -/
open SimpleGraph Finset Filter
namespace SixCycle
namespace Params
variable {ε : ℝ} (p : Params ε)

theorem exists_word_graph : ∃ b, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ n ≤ (r ^ b) ^ p.a,
    ∃ G : SimpleGraph (Fin n), (∀ l, 6 ≤ l → IsEmpty (cycleGraph l ↪g G)) ∧
      WordTarget Gᶜ ∧ G.indepNum ≤ 2 ^ p.R ∧ G.cliqueNum < 3 * (r ^ b) ^ (3 * p.h + 1) := by
  classical
  obtain ⟨T, hpos, dec, hdec⟩ := p.exists_decoder
  -- the length `E = 1000 * D * e` of the vectors `f_{P,u}(x)`
  obtain ⟨e, he, hi, hc⟩ : ∃ e, 0 < e ∧
      Fintype.card (Family p.Points × Finset p.Points) + 1 ≤ p.D * e ∧
      3 * 2 ^ p.d * (p.D + 1) ^ 2 ≤ 1000 * p.D * e := by
    refine ⟨Fintype.card (Family p.Points × Finset p.Points) + 1 + 3 * 2 ^ p.d * (p.D + 1) ^ 2,
      by omega, ?_, ?_⟩
    · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p.D_pos)
    · exact (Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) p.D_pos))
  obtain ⟨E, hE⟩ : ∃ E, E = 1000 * p.D * e := ⟨_, rfl⟩
  rw [← hE] at hc
  have hb : 0 < E * p.μ * p.B := Nat.mul_pos (Nat.mul_pos
    (hE ▸ Nat.mul_pos (Nat.mul_pos (by norm_num) p.D_pos) he) (Nat.pow_pos p.D_pos)) p.B_pos
  refine ⟨E * p.μ * p.B, hb, ?_⟩
  -- the maps `f_{P,u}`, the allowed pairs and the graph `J`
  filter_upwards [exists_alphabet p T he hE hc hpos,
    exists_allowedPairs (Family p.Points) (Family p.Points × Finset p.Points) (Finset p.Points)
      hE hi,
    eventually_ge_atTop (20 + 12 * Fintype.card (Family p.Points)),
    (tendsto_pow_atTop hb.ne').eventually (eventually_pow_le (2 * p.a))]
    with r ⟨A⟩ ⟨allowed⟩ hr hexp n hn
  obtain ⟨J⟩ : Nonempty
      (ColouredGraph (Family p.Points) (Geo.Grid E r) (p.qRoot e r ^ 19)) := by
    obtain ⟨J⟩ := exists_colouredGraph (Family p.Points) (p.qRoot e r) (hr.trans
      (Nat.le_self_pow (Nat.mul_pos (Nat.mul_pos (by norm_num) p.D_pos) he).ne' _))
    exact ⟨J.comap (Fintype.equivFinOfCardEq (A.card_values.trans A.qRoot_pow.symm)).toEmbedding⟩
  -- the graph on all words, and a large set `V` of words with constant distances
  let X : GraphData p.Points (Fin (p.N (r ^ E))) p.d p.R p.D E r (p.qRoot e r)
      (p.qRoot e r ^ 19) :=
    { parts := T
      h := p.h
      dec := dec
      f := A.f
      isLocal := A.isLocal
      card_le := (Fintype.card_fin p.D).le
      q0 := fun _ => ⟨0, Nat.zero_lt_of_lt A.one_lt_base⟩
      index := Geo.index (Fintype.card_fin p.D).le p.D_pos
      index_inj := Geo.index_inj (Fintype.card_fin p.D).le p.D_pos T p.h
      J := J
      allowed := allowed }
  obtain ⟨V, hV, hlo⟩ := X.exists_distance_class p.d_pos (Nat.zero_lt_of_lt A.one_lt_rowSize)
    A.card_words A.distance_vectors_le
  rw [← A.rowSize_eq] at hexp hn ⊢
  have hhi : #V ≤ p.rowSize E r ^ p.d := by
    rw [← A.card_words, ← Fintype.card_fun]
    exact card_le_univ _
  -- a subset of `V` with `n` elements
  obtain ⟨Y, hY, hK⟩ := exists_subset_indepSet_lt (X.induced V) (a := p.a) (d := p.d)
    (e := 3 * p.h) A.one_lt_rowSize (by have := p.enough_for_sampling; omega)
    (by have := p.a_small; omega) hexp (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe]) hn
    fun W hW => by
      obtain ⟨x, hx, h⟩ := X.exists_large_degree p rfl A.card_letters A.hitLoss_le A.one_lt_base
        he hE A.pow_le_base A.qRoot_pow le_rfl A.lists hdec A.one_lt_card_letters A.listBound_pos
        A.logb_listBound (W.map (Function.Embedding.subtype _)) (by rwa [card_map])
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      refine ⟨v, hv, ?_⟩
      rw [card_map, filter_map, card_map] at h
      exact h
  obtain ⟨H, ⟨f⟩, hα, hω⟩ := exists_numbering (X.induced V)ᶜ hY fun K hK' hcl =>
    hK K hK' ((isClique_compl _).1 hcl)
  refine ⟨H, fun l hl => ⟨fun g => (X.no_long_cycle V hV l hl).false (f.comp g)⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, X, V, hV, ⟨by
      have fe := SimpleGraph.Embedding.complEquiv f
      rw [compl_compl] at fe
      exact fe⟩⟩, ?_, hω⟩
  exact hα.trans (indepNum_compl.trans_le (X.cliqueNum_le V hV))


end Params

theorem no_long_cycle_and_word {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∀ l, 6 ≤ l → IsEmpty (cycleGraph l ↪g G)) ∧ WordTarget Gᶜ ∧ G.indepNum ≤ K ∧
        (G.cliqueNum : ℝ) < (n : ℝ) ^ ε := by
  obtain ⟨p⟩ := exists_params hε
  obtain ⟨b, hb, h⟩ := p.exists_word_graph
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨2 ^ p.R, (eventually_exists_base p.a_pos hb (max M 6)).mono ?_⟩
  rintro n ⟨r, hr, hlo, hhi⟩
  obtain ⟨G, hG, hL, hα, hω⟩ :=
    hM (r + 1) (((le_max_left _ _).trans hr).trans (Nat.le_succ r)) n hhi
  refine ⟨G, hG, hL, hα, (Nat.cast_lt.2 hω).trans
    (clique_bound hε hb (Nat.succ_pos _) ?_ ((le_max_right _ _).trans hr) hlo)⟩
  have := p.exponent
  push_cast
  linarith


end SixCycle

end

section

open SimpleGraph
namespace SixCycle

def F151Step (a b : Fin 6) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 4)) ∨ (a = 1 ∧ (b = 2 ∨ b = 5)) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (a = 4 ∧ b = 5)

def F151 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ (F151Step a b ∨ F151Step b a)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

instance : DecidableRel F151.Adj := by
  intro a b
  change Decidable (a ≠ b ∧ (F151Step a b ∨ F151Step b a))
  unfold F151Step
  infer_instance

variable {V Ω : Type} {G : SimpleGraph V} {D : Labels Ω V}

private theorem wing {b f t w : V} (r : Rules G D) (s : FourCycle G b f t w) :
    (D.label b f = D.label f t ∧ D.label w b = D.label w t) ∨
    (D.label w t = D.label f t ∧ D.label b f = D.label w b) := by
  rcases r.square s with h|h
  · right
    exact ⟨(r.symm w t).trans (h.2.symm.trans (r.symm t f)), h.1.trans (r.symm b w)⟩
  · left
    exact ⟨(r.symm b f).trans h.1, h.2⟩

private theorem no_side_apex {b f t w s : V} (r : Rules G D)
    (c : FourCycle G b f t w) (hst : G.Adj s t)
    (hsf : G.Adj s f) (nsb : ¬ G.Adj s b) (nsw : ¬ G.Adj s w)
    (h : D.Apex s t f) : False := by
  have fl : Smaller (D.label f s) (D.label f t) := by
    rw [r.symm f s, r.symm f t, ← h.1]
    exact h.2
  rcases wing r c with a|a
  · apply nsb
    apply r.nested hsf.symm c.xy.symm
    rw [r.symm f b, a.1]
    exact fl
  · apply nsw
    apply r.nested hst.symm c.zw
    rw [r.symm t s, r.symm t w, a.1, r.symm f t]
    exact h.2

theorem force151 (r : Rules G D) (g : F151 ↪g G) :
    D.label (g 0) (g 1) = D.label (g 0) (g 4) ∧
    D.label (g 1) (g 2) = D.label (g 2) (g 3) ∧
    D.label (g 1) (g 5) = D.label (g 3) (g 5) ∧
    D.label (g 1) (g 5) = D.label (g 4) (g 5) ∧
    Smaller (D.label (g 1) (g 5)) (D.label (g 3) (g 4)) := by
  have yes {i j : Fin 6} (h : F151.Adj i j) : G.Adj (g i) (g j) := g.map_rel_iff.mpr h
  have no {i j : Fin 6} (h : ¬ F151.Adj i j) : ¬ G.Adj (g i) (g j) := mt g.map_rel_iff.mp h
  have c : FourCycle G (g 1) (g 5) (g 3) (g 2) :=
    ⟨yes (by decide),yes (by decide),yes (by decide),yes (by decide),
     no (by decide),no (by decide),g.injective.ne (by decide),g.injective.ne (by decide)⟩
  have d : FourCycle G (g 1) (g 5) (g 4) (g 0) :=
    ⟨yes (by decide),yes (by decide),yes (by decide),yes (by decide),
     no (by decide),no (by decide),g.injective.ne (by decide),g.injective.ne (by decide)⟩
  have he : G.Adj (g 3) (g 4) := yes (by decide)
  have apex : D.Apex (g 5) (g 3) (g 4) := by
    rcases r.triangle c.yz d.yz he with h|h|h
    · exact h
    · exact (no_side_apex r d he c.yz.symm (no (by decide)) (no (by decide)) h).elim
    · exact (no_side_apex r c he.symm d.yz.symm (no (by decide)) (no (by decide))
        (r.apex_swap h)).elim
  have leftEq : D.label (g 1) (g 5) = D.label (g 5) (g 3) ∧
      D.label (g 2) (g 1) = D.label (g 2) (g 3) := by
    rcases wing r c with h|h
    · exact h
    · exfalso
      apply no (i := 2) (j := 4) (by decide)
      apply r.nested c.zw he
      rw [r.symm (g 3) (g 2), h.1]
      exact apex.2
  have rightEq : D.label (g 0) (g 1) = D.label (g 0) (g 4) := by
    rcases wing r d with h|h
    · exact h.2
    · exact h.2.symm.trans (leftEq.1.trans (apex.1.trans h.1.symm))
  refine ⟨rightEq, (r.symm _ _).trans leftEq.2, leftEq.1.trans (r.symm _ _),
    leftEq.1.trans (apex.1.trans (r.symm _ _)), ?_⟩
  rw [leftEq.1]
  exact apex.2


end SixCycle

end

section

/-!
A geometric obstruction in the pre-complement graph of Dai, Ma, Wang and Zhao.
Cancellation uses only the block coordinates. -/

open SimpleGraph Finset
namespace SixCycle.GraphData
open Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d₀ R D E r k kJ : ℕ}
    {G : GraphData Ω α d₀ R D E r k kJ} {V : Finset (Ω → α)}
    {P Q L M : Family Ω} {x y z m : Ω → α}

/-- Two same-label edges based at x with an equal coordinate on one outside
block have equal coordinates on all blocks. -/
private theorem cancel151 (e : G.Edge P L x y) (e' : G.Edge P M x z)
    (hs : cover L = cover M)
    {u : Finset Ω} (hu : u ∈ G.outside P L) (h : G.f P u y = G.f P u z) :
    ∀ v ∈ G.parts.blocks (levelOf G.h P), G.f P v y = G.f P v z := by
  have same : L = M := by
    ext v
    constructor
    · intro hv
      exact e'.mem_blocks_iff.2 ⟨e.admissible.sub hv,
        fun a ha => e'.agrees a (hs.subset (subset_cover_of_mem hv ha))⟩
    · intro hv
      exact e.mem_blocks_iff.2 ⟨e'.admissible.sub hv,
        fun a ha => e.agrees a (hs.symm.subset (subset_cover_of_mem hv ha))⟩
  subst M
  obtain ⟨a, _, ha, _⟩ := e.direction
  obtain ⟨b, _, hb, _⟩ := e'.direction
  have heq : a = b := by
    have h' : G.values P L y ⟨u,hu⟩ = G.values P L z ⟨u,hu⟩ := h
    rw [← ha.scaled_sub ⟨u,hu⟩, ← hb.scaled_sub ⟨u,hu⟩, h']
  subst b
  intro v hv
  by_cases hv' : v ∈ L
  · exact G.isLocal _ _ _ _ fun i hi =>
      (e.agrees i (subset_cover_of_mem hv' hi)).symm.trans
       (e'.agrees i (subset_cover_of_mem hv' hi))
  let j : ↥(G.outside P L) := ⟨v, mem_sdiff.2 ⟨hv,hv'⟩⟩
  have ht : G.values P L y j = G.values P L z j :=
    scaled_injective (G.coeff P L j) (sub_left_inj.mp ((ha.scaled_sub j).trans
      (hb.scaled_sub j).symm))
  exact ht

/-- Absence of an outside block on which the path ends agree forces
containment of both the rows and the supported positions of the path. -/
private theorem covered151 (e : G.Edge P L y z) (e' : G.Edge Q M m y)
    (h : ∀ u ∈ cover M, x u = y u)
    (hn : ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, x i = y i) :
    Q ⊆ P ∧ cover M ⊆ cover L := by
  have sub : Q ⊆ P := by
    intro v hv
    by_contra hnv
    obtain ⟨w, hw, hsub⟩ := e.exists_outside_row (e'.mem_rows_iff.mp hv).1 hnv
    exact hn ⟨w,hw,fun i hi => h i (e'.row_subset_cover hv (hsub hi))⟩
  refine ⟨sub, ?_⟩
  intro i hi
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp hi
  by_contra hni
  obtain ⟨w, hw, hsub⟩ := e.exists_outside (e'.admissible.sub hv)
    (levelOf_mono sub) (fun H => hni (H hiv))
  exact hn ⟨w,hw,fun j hj => h j (subset_cover_of_mem hv (hsub hj))⟩

/-- On each arm an absent outside-block agreement forces equality of all
the block coordinates at the level of the middle edge. -/
private theorem arm151 {b c d e f : Ω → α} {S T K B : Family Ω}
    (de : G.Edge P L d e) (cb : G.Edge Q M c b) (cd : G.Edge S T c d)
    (bf : G.Edge K B b f)
    (ce : ¬ G.graph.Adj c e) (cf : ¬ G.graph.Adj c f)
    (hr : Q = S) (ht : cover M = cover T)
    (hp : ∀ i ∈ cover B, b i = d i) (hlt : K ⊂ P)
    (hn : ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, b i = d i) :
    ∀ v ∈ G.parts.blocks (levelOf G.h P), G.f P v b = G.f P v d := by
  subst S
  have hbd : ∀ i ∈ cover T, b i = d i := fun i hi =>
    (cb.agrees i (ht.symm.subset hi)).symm.trans (cd.agrees i hi)
  obtain ⟨hs,hu⟩ := covered151 de cd hbd hn
  have hQP : Q = P := by
    by_contra hne
    exact ce (cd.symm.nested de (ssubset_of_subset_of_ne hs hne) hu).symm.adj
  subst Q
  have hbad : ¬ cover B ⊆ cover M := fun h => cf (bf.nested cb.symm hlt h).adj
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hbad
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp hi
  obtain ⟨u,hu',huv⟩ := cb.exists_outside (bf.admissible.sub hv)
    (levelOf_mono hlt.1) (fun h => hi' (h hiv))
  exact cancel151 cb cd ht hu'
    (G.isLocal _ _ _ _ fun j hj => hp j (subset_cover_of_mem hv (huv hj)))

private theorem noVisible151 (e : G.Edge P L y z)
    (he : ∀ v ∈ G.parts.blocks (levelOf G.h P), G.f P v x = G.f P v y) :
    ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, x i = z i := by
  rintro ⟨v,hv,h⟩
  exact e.value_ne hv ((he v (mem_sdiff.mp hv).1).symm.trans (G.isLocal _ _ _ _ h))


private theorem outside151 (e : G.Edge P L y z) : (G.outside P L).Nonempty := by
  by_contra h
  apply e.ne
  funext i
  have cov := (G.parts.equal _ e.level_le).cover
  obtain ⟨v,hv,hi⟩ := mem_biUnion.mp (cov ▸ mem_univ i :
    i ∈ (G.parts.blocks (levelOf G.h P)).biUnion id)
  have hv' : v ∈ L := by
    by_contra hm
    exact h ⟨v,mem_sdiff.2 ⟨hv,hm⟩⟩
  exact e.agrees i (subset_cover_of_mem hv' hi)

variable [DecidableEq α]
theorem no151geometry (hd : FixedDistance (G.parts.rowSets G.h) (G.parts.indices G.h) G.f V)
    (a b c d e f : ↥V)
    (ab : (G.induced V).Adj a b) (ae : (G.induced V).Adj a e)
    (bc : (G.induced V).Adj b c) (bf : (G.induced V).Adj b f)
    (cd : (G.induced V).Adj c d) (de : (G.induced V).Adj d e)
    (ad : ¬ (G.induced V).Adj a d) (af : ¬ (G.induced V).Adj a f)
    (ce : ¬ (G.induced V).Adj c e) (cf : ¬ (G.induced V).Adj c f)
    (hq : (G.labels V).label a b = (G.labels V).label a e)
    (hr : (G.labels V).label b c = (G.labels V).label c d)
    (hp : (G.labels V).label b f = (G.labels V).label d f)
    (hp' : (G.labels V).label b f = (G.labels V).label e f)
    (hlt : Smaller ((G.labels V).label b f) ((G.labels V).label d e)) : False := by
  have E := G.edge_of_adj de
  have EQ := G.edge_of_adj ab
  have ER := G.edge_of_adj bc.symm
  have EF := G.edge_of_adj bf
  have hrc : (G.labels V).label c b = (G.labels V).label c d :=
    (G.labels_symm c b).trans hr
  have hfd : (G.labels V).label f b = (G.labels V).label f d :=
    ((G.labels_symm f b).trans hp).trans (G.labels_symm d f)
  have hfe : (G.labels V).label f b = (G.labels V).label f e :=
    ((G.labels_symm f b).trans hp').trans (G.labels_symm e f)
  have hbd : ∀ i ∈ (G.labels V).set b f, b.val i = d.val i :=
    fun _ hi => G.eq_of_label_eq hfd ((congrArg Prod.snd (G.labels_symm b f)).subset hi)
  have hbe : ∀ i ∈ (G.labels V).set b f, b.val i = e.val i :=
    fun _ hi => G.eq_of_label_eq hfe ((congrArg Prod.snd (G.labels_symm b f)).subset hi)
  have Hr := arm151 E ER (G.edge_of_adj cd) EF ce cf
    (congrArg Prod.fst hrc) (congrArg Prod.snd hrc) hbd hlt.1
  have Hq := arm151 E.symm EQ (G.edge_of_adj ae) EF ad af
    (congrArg Prod.fst hq) (congrArg Prod.snd hq) hbe hlt.1
  let P := (G.labels V).rows d e
  let L := (G.labels V).blocks d e
  have hn : ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, b.val i = d.val i := by
    rintro ⟨u,hu,hub⟩
    have hne : ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, b.val i = e.val i := by
      rintro ⟨v,hv,hvb⟩
      exact E.no_mixing hd d.2 e.2 b.2 (mem_sdiff.mp hu).1 (le_refl _)
        (fun h => E.value_ne hu (G.isLocal _ _ _ _ h)) (mem_sdiff.mp hv).1 (le_refl _)
        (fun h => E.value_ne hv (G.isLocal _ _ _ _ h)) hub hvb
    exact noVisible151 E.symm (Hq hne) ⟨u,hu,hub⟩
  have hr' := Hr hn
  have hq' := Hq (noVisible151 E hr')
  obtain ⟨u,hu⟩ := outside151 E
  exact E.value_ne hu ((hr' u (mem_sdiff.mp hu).1).symm.trans (hq' u (mem_sdiff.mp hu).1))



end SixCycle.GraphData


end

section
open SimpleGraph ErdosHajnal
namespace SixCycle

theorem not_word151 : ¬ WordTarget F151 := by
  classical
  rintro ⟨Ω, α, instD, instF, d, R, D, E, r, k, kJ, X, W, hd, ⟨g⟩⟩
  obtain ⟨hq, hr, hp, hp', hlt⟩ := force151 (X.rules W hd) g
  have yes {i j : Fin 6} (h : F151.Adj i j) : (X.induced W).Adj (g i) (g j) := g.map_rel_iff.mpr h
  have no {i j : Fin 6} (h : ¬ F151.Adj i j) : ¬ (X.induced W).Adj (g i) (g j) := mt g.map_rel_iff.mp h
  exact GraphData.no151geometry (G := X) (V := W) hd (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    (yes (by decide)) (yes (by decide)) (yes (by decide)) (yes (by decide))
    (yes (by decide)) (yes (by decide))
    (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
    hq hr hp hp' hlt

end SixCycle

end

section
open SimpleGraph Filter SixCycle ErdosHajnal
namespace SixVertexEH

/-- The labelling in the previously replayed Lean development uses the complement of A. -/
def labelling151 : graphAᶜ ≃g F151 where
  toFun := ![0,2,4,1,3,5]
  invFun := ![0,3,1,4,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
  map_rel_iff' := by
    intro i j
    rw [compl_adj]
    revert i j
    unfold graphA
    decide

/-- Test the paper's exclusion predicate against the fixed-distance word construction. -/
theorem word_avoids_A {V : Type} {G : SimpleGraph V} (h : WordTarget Gᶜ) : Avoids G graphA := by
  rintro ⟨g⟩
  exact not_word151 (h.pull ((Embedding.complEquiv g).comp labelling151.symm.toEmbedding))



/-- A token which is at the apex before a slide remains there afterwards. -/
theorem preserveApex {V Ω : Type} {G : SimpleGraph V} {L : Labels Ω V}
    (r : Rules Gᶜ L) (t u : Fin 3 → V) (ht : Placed G t) (hu : Slide G t u)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : L.Apex (t i) (t j) (t k)) : L.Apex (u i) (u j) (u k) := by
  obtain ⟨hp, a, hadj, heq⟩ := hu
  have h₁ : Gᶜ.Adj (t i) (t j) := (G.compl_adj _ _).mpr (ht i j hij)
  have h₂ : Gᶜ.Adj (t i) (t k) := (G.compl_adj _ _).mpr (ht i k hik)
  have h₃ : Gᶜ.Adj (t j) (t k) := (G.compl_adj _ _).mpr (ht j k hjk)
  have g₁ : Gᶜ.Adj (u i) (u j) := (G.compl_adj _ _).mpr (hp i j hij)
  have g₂ : Gᶜ.Adj (u i) (u k) := (G.compl_adj _ _).mpr (hp i k hik)
  have g₃ : Gᶜ.Adj (u j) (u k) := (G.compl_adj _ _).mpr (hp j k hjk)
  have hn : ¬ Gᶜ.Adj (t a) (u a) := fun h => ((G.compl_adj _ _).mp h).2 hadj
  by_cases hi : i = a
  · subst a
    rw [heq j hij.symm, heq k hik.symm] at *
    exact r.apex_move_first ha h₁ h₂ h₃ g₁ g₂ hn
  by_cases hj : j = a
  · subst a
    rw [heq i hi, heq k hjk.symm] at *
    exact r.apex_swap (r.apex_move_third (r.apex_swap ha) h₂ h₁ g₁ g₃.symm hn)
  by_cases hk : k = a
  · subst a
    rw [heq i hi, heq j hj] at *
    exact r.apex_move_third ha h₁ h₂ g₂ g₃ hn
  · rw [heq i hi, heq j hj, heq k hk]
    exact ha

/-- The cyclic permutation of the tokens is incompatible with a unique fixed apex. -/
theorem noRotation_of_rules {V Ω : Type} {G : SimpleGraph V} {L : Labels Ω V}
    (r : Rules Gᶜ L) : ¬ AdmitsRotation G := by
  rintro ⟨t, ht, path⟩
  have fixApex (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ha : L.Apex (t i) (t j) (t k)) {u : Fin 3 → V}
      (hu : Relation.ReflTransGen (Slide G) t u) : Placed G u ∧ L.Apex (u i) (u j) (u k) := by
    induction hu with
    | refl => exact ⟨ht, ha⟩
    | tail _ hs ih => exact ⟨hs.1, preserveApex r _ _ ih.1 hs i j k hij hik hjk ih.2⟩
  have bad {x y z : V} (a : L.Apex x y z) (b : L.Apex y z x) : False := by
    have h := a.2.1
    rw [b.1, r.symm y x] at h
    exact h.2 (by exact fun _ h => h)
  have adj (i j : Fin 3) (hij : i ≠ j) : Gᶜ.Adj (t i) (t j) := (G.compl_adj _ _).mpr (ht i j hij)
  rcases r.triangle (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide)) with a|a|a
  · exact bad a (fixApex 0 1 2 (by decide) (by decide) (by decide) a path).2
  · exact bad a (fixApex 1 2 0 (by decide) (by decide) (by decide) a path).2
  · exact bad a (fixApex 2 0 1 (by decide) (by decide) (by decide) a path).2

/-- Test the rotation convention on any induced subgraph of the complementary
fixed-distance word construction. -/
theorem noRotation_of_word {V : Type} {G : SimpleGraph V} (h : WordTarget Gᶜ) :
    ¬ AdmitsRotation G := by
  classical
  obtain ⟨Ω, α, dec, ft, d, R, D, E, r, k, kJ, X, W, hd, ⟨f⟩⟩ := h
  have hn : ¬ AdmitsRotation (X.induced W)ᶜ := by
    apply noRotation_of_rules
    rw [compl_compl]
    exact X.rules W hd
  intro hr
  have g := Embedding.complEquiv f
  rw [compl_compl] at g
  exact hn (hr.map g)



/-- Compatibility check of all four outputs on a single host, using the token
convention from the local six-cycle development. -/
theorem jointWitnessTest {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      ¬ AdmitsRotation G ∧ Avoids G graphA ∧ (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
        G.indepNum ≤ K ∧ (G.cliqueNum : ℝ) < (n : ℝ) ^ ε := by
  obtain ⟨K, hK⟩ := no_long_cycle_and_word hε
  refine ⟨K, hK.mono ?_⟩
  rintro n ⟨G, hc, hW, hi, hl⟩
  refine ⟨G, noRotation_of_word hW, word_avoids_A hW, ?_, hi, hl⟩
  rintro l hl' ⟨g⟩
  exact (hc l hl').false g



/-- Checking the direction from EH to absence from the exceptional list.
The same witness works for all four exceptional isomorphism classes,
using its complement for the two complemented obstructions. -/
theorem classificationNecessary {V : Type} (H : SimpleGraph V) (he : EH H) :
    (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
    (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA)) := by
  obtain ⟨c, hc, hw⟩ := he
  obtain ⟨K, hK⟩ := jointWitnessTest hc
  have hb : ∀ᶠ n : ℕ in atTop, (K : ℝ) < (n : ℝ) ^ c :=
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨n, ⟨G, _, hA, hC, hi, hl⟩, hlarge, hn⟩ :=
    (hK.and (hb.and (eventually_gt_atTop 0))).exists
  have small : (homNum G : ℝ) < (n : ℝ) ^ c := by
    rw [homNum, Nat.cast_max, max_lt_iff]
    exact ⟨(Nat.cast_le.mpr hi).trans_lt hlarge, hl⟩
  have hit : Nonempty (H ↪g G) := by
    by_contra h
    exact small.not_ge (hw n hn G h)
  have hit' : Nonempty (Hᶜ ↪g G) := by
    suffices hh : Nonempty (H ↪g Gᶜ) by
      obtain ⟨f⟩ := hh
      have g := Embedding.complEquiv f
      rw [compl_compl] at g
      exact ⟨g⟩
    by_contra h
    apply small.not_ge
    simpa only [homNum, indepNum_compl, cliqueNum_compl, max_comm] using hw n hn Gᶜ h
  have hx : sixCycle = cycleGraph 6 := by
    ext i j
    revert i j
    unfold sixCycle
    decide
  rw [hx]
  obtain ⟨f⟩ := hit
  obtain ⟨g⟩ := hit'
  exact ⟨fun ⟨e⟩ => hC 6 le_rfl ⟨f.comp e.symm.toEmbedding⟩,
    fun ⟨e⟩ => hA ⟨f.comp e.symm.toEmbedding⟩,
    fun ⟨e⟩ => hC 6 le_rfl ⟨g.comp e.symm.toEmbedding⟩,
    fun ⟨e⟩ => hA ⟨g.comp e.symm.toEmbedding⟩⟩


end SixVertexEH

end
end

-- Source XThreshold.lean
section
/-!
# Sampling at fixed independence threshold

This proof uses the fixed H version of the parameter construction
of Dai, Ma, Wang and Zhao (same revision as XObstruction). Only the choice
of H and the returned equality differ from the proof of exists_params.
-/
open Filter SimpleGraph ErdosHajnal
namespace SixCycle

/-- Retain the input H in the parameter construction, with ε chosen to be one. -/
theorem paramsWithH (H : ℕ) (hH : 200 ≤ H) : ∃ p : Params 1, p.H = H := by
  have hεH : (7 : ℝ) ≤ 1 * H := by
    rw [one_mul]
    exact_mod_cast (show 7 ≤ H by omega)
  obtain ⟨R, hR⟩ : ∃ R, R = 5 * H := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 100 ^ (R + 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = H * h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = R * h := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 20 ^ R := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 101 + 4 * a + s + 4 * h + 2000 * (a + 1) ^ 2 +
    8000 * (2 ^ h * h.factorial) + 3 * e + 32 * 2 ^ s := ⟨_, rfl⟩
  have hh5 : 5 ≤ h := hh ▸ (show 5 ≤ 100 by decide).trans (Nat.le_self_pow (Nat.succ_ne_zero R) _)
  have he20 : 20 ≤ e := he ▸ Nat.le_self_pow (by omega) _
  have heh : 27 * e + 1 ≤ h := by
    have h1 : 20 ^ R ≤ 100 ^ R := Nat.pow_le_pow_left (by decide) R
    rw [Nat.pow_succ] at hh
    omega
  have hkd : k ≤ k ^ 3 := Nat.le_self_pow (by decide) _
  have hdD : k ^ 3 ≤ numBlocks (k ^ 3) R := Nat.le_self_pow (Nat.pow_pos (by decide)).ne' _
  exact ⟨{
    H := H
    R := R
    h := h
    a := a
    s := s
    k := k
    d := k ^ 3
    D := numBlocks (k ^ 3) R
    B := blockSize (k ^ 3) R 0
    c := (k ^ 3) ^ 2
    R_eq := hR
    h_eq := hh
    a_eq := ha
    s_eq := hs
    d_eq := rfl
    D_eq := rfl
    B_eq := rfl
    H_ge := hH
    h_pos := by omega
    a_pos := ha ▸ Nat.mul_pos (by omega) (by omega)
    d_ge := by omega
    a_small := by omega
    s_small := by omega
    h_small := by omega
    k_big := by omega
    exponent := by
      have h1 : (5 : ℝ) ≤ h := by exact_mod_cast hh5
      have h2 := mul_le_mul_of_nonneg_right hεH (Nat.cast_nonneg (α := ℝ) h)
      rw [ha]
      push_cast
      linarith
    hit_count := hit_count_of_large (by omega) (by omega) heh (by rw [he, numBlocks])
    uniform_width := uniform_width_of_large (by omega)
    c_le := Nat.pow_le_pow_right (by omega) (by omega)
    c_small := by
      have h1 : 16 ≤ (k ^ 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by decide) (k ^ 3))
      calc
        16 * (k ^ 3) ^ 2 ≤ (k ^ 3) ^ 3 * (k ^ 3) ^ 2 := Nat.mul_le_mul_right _ h1
        _ = (k ^ 3) ^ 5 := (Nat.pow_add _ 3 2).symm
    decoder := decoder_of_large (e := e) (by omega) (by omega) (by rw [he, numBlocks]) }, rfl⟩


end SixCycle
open SixCycle
namespace SixVertexEH

/-- The order can be interpolated between any two strict power bounds.
A single integer r is selected for each sufficiently large integer t. -/
theorem chooseBase (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (p : ℝ) (hp : 0 < p)
    (gap : p * B < A) (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ r : ℕ, M ≤ r ∧ (t : ℝ) ^ p ≤ ((r ^ A : ℕ) : ℝ) ∧
        3 * r ^ B ≤ t := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have key : p / A < 1 / (B : ℝ) := by
    rw [div_lt_div_iff₀ ha hb, one_mul]
    exact gap
  obtain ⟨z, h₁, h₂⟩ := exists_between key
  have hz : 0 < z := lt_trans (by positivity) h₁
  have he : 0 < z * A - p := sub_pos.mpr ((div_lt_iff₀ ha).mp h₁)
  have hf : 0 < 1 - z * B := sub_pos.mpr ((lt_div_iff₀ hb).mp h₂)
  have big (x c : ℝ) (hx : 0 < x) : ∀ᶠ t : ℕ in atTop, c ≤ (t : ℝ) ^ x :=
    ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)
  filter_upwards [eventually_gt_atTop 0, big z M hz, big z 2 hz,
    big _ (2 ^ A) he, big _ 3 hf] with t ht htM ht2 hte htf
  let r : ℕ := ⌊(t : ℝ) ^ z⌋₊
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlo : (t : ℝ) ^ z / 2 ≤ (r : ℝ) := by
    have hh : (t : ℝ) ^ z < r + 1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (r : ℝ) ≤ (t : ℝ) ^ z := Nat.floor_le (by positivity)
  refine ⟨r, Nat.le_floor htM, ?_, ?_⟩
  · rw [Nat.cast_pow]
    calc
      (t : ℝ) ^ p ≤ ((t : ℝ) ^ z / 2) ^ A := by
        rw [div_pow, le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ A)]
        calc
          _ ≤ (t : ℝ) ^ p * (t : ℝ) ^ (z * A - p) :=
            mul_le_mul_of_nonneg_left hte (by positivity)
          _ = _ := by
            rw [← Real.rpow_add ht', add_sub_cancel, Real.rpow_mul_natCast ht'.le]
      _ ≤ (r : ℝ) ^ A := pow_le_pow_left₀ (by positivity) hlo _
  · have h : (3:ℝ) * (r : ℝ) ^ B ≤ (t : ℝ) := by
      calc
        _ ≤ (t : ℝ) ^ (1 - z * B) * ((t : ℝ) ^ z) ^ B :=
          mul_le_mul htf (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi _) (by positivity) (by positivity)
        _ = _ := by
          rw [← Real.rpow_mul_natCast ht'.le, ← Real.rpow_add ht', sub_add_cancel, Real.rpow_one]
    exact_mod_cast h

/-- Choose the parameter of the construction and verify the strict exponent gap. -/
theorem chooseParameter (s : ℕ) (hs : 2 ^ 1001 ≤ s) :
    ∃ q : Params 1, 2 ^ q.R < s ∧ 0 < Real.logb 2 (s : ℝ) / 16 ∧
      Real.logb 2 (s : ℝ) / 16 * (3 * (q.h : ℝ) + 1) < (q.a : ℝ) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hs)
  let L := Real.logb 2 (s : ℝ)
  have hL : 1001 ≤ L := by
    have h : (1001 : ℕ) ≤ Real.logb 2 (s : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hs', Real.rpow_natCast]
      exact_mod_cast hs
    exact_mod_cast h
  let g := ⌊(L - 1) / 5⌋₊
  have hg : 200 ≤ g := Nat.le_floor (by norm_num; linarith)
  have hlo : (g : ℝ) ≤ (L - 1) / 5 := Nat.floor_le (by linarith)
  have hhi : (L - 1) / 5 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨q, hq⟩ := paramsWithH g hg
  refine ⟨q, ?_, ?_, ?_⟩
  · have hr : (q.R : ℝ) < L := by rw [q.R_eq, hq]; push_cast; linarith
    have hn := (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) hs').mp hr
    rw [Real.rpow_natCast] at hn
    exact_mod_cast hn
  · change 0 < L / 16
    linarith
  · have hh : 100 ≤ q.h := by
      rw [q.h_eq]
      exact Nat.le_self_pow (Nat.succ_ne_zero _) _
    have hr : (100:ℝ) ≤ q.h := by exact_mod_cast hh
    have hgr : (200:ℝ) ≤ g := by exact_mod_cast hg
    rw [q.a_eq, hq, Nat.cast_mul]
    change L / 16 * (3 * (q.h : ℝ) + 1) < (g : ℝ) * q.h
    nlinarith [mul_nonneg (sub_nonneg.mpr hgr) (sub_nonneg.mpr hr),
      mul_lt_mul_of_pos_right (show L < 5 * g + 6 by linarith)
        (show (0:ℝ) < 3 * (q.h : ℝ) + 1 by linarith)]

/-- The sampling assertion of Proposition 20.2 with the height and the number
of rows written in terms of g. The lower bound n ≥ 1 is kept explicitly. -/
theorem samplingFixed (g : ℕ) (hg : 200 ≤ g) :
    let R := 5 * g
    let h : ℕ := 100 ^ (R + 1)
    let a := g * h
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ (r ^ b) ^ a →
    ∃ G : SimpleGraph (Fin n), ¬ AdmitsRotation G ∧ Avoids G graphA ∧
      (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
      G.indepNum ≤ 2 ^ R ∧ G.cliqueNum < 3 * (r ^ b) ^ (3 * h + 1) := by
  obtain ⟨q, hq⟩ := paramsWithH g hg
  obtain ⟨b, hb, H⟩ := q.exists_word_graph
  have hr : q.R = 5 * g := q.R_eq.trans (by rw [hq])
  have hh : q.h = 100 ^ (5 * g + 1) := q.h_eq.trans (by rw [hr])
  have ha : q.a = g * 100 ^ (5 * g + 1) := q.a_eq.trans (by rw [hq, hh])
  rw [hr, hh, ha] at H
  refine ⟨b, hb, H.mono ?_⟩
  intro r hf n _ hn
  obtain ⟨G, hc, hw, hi, hl⟩ := hf n hn
  refine ⟨G, noRotation_of_word hw, word_avoids_A hw, ?_, hi, hl⟩
  rintro l hl' ⟨f⟩
  exact (hc l hl').false f

/-- Theorem 20.3. Fixed independence threshold, base-two logarithm, and a single
host satisfying all exclusions. -/
theorem fixedThreshold (s : ℕ) (hs : 2 ^ 1001 ≤ s) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (t : ℝ) ^ (Real.logb 2 (s : ℝ) / 16) ≤ (n : ℝ) ∧
      G.indepNum < s ∧ G.cliqueNum < t ∧ ¬ AdmitsRotation G ∧ Avoids G graphA ∧
      ∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l) := by
  obtain ⟨q, hq, hp, hgap⟩ := chooseParameter s hs
  obtain ⟨b, hb, he⟩ := q.exists_word_graph
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let p := Real.logb 2 (s : ℝ) / 16
  have h : p * ((b * (3 * q.h + 1) : ℕ) : ℝ) < ((b * q.a : ℕ) : ℝ) := by
    push_cast
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hgap (by exact_mod_cast hb)
  apply eventually_atTop.mp
  filter_upwards [chooseBase (b * q.a) (b * (3 * q.h + 1)) (Nat.mul_pos hb q.a_pos)
    (Nat.mul_pos hb (Nat.succ_pos _)) p hp h M] with t ht
  obtain ⟨r, hr, hsize, hcl⟩ := ht
  rw [pow_mul] at hsize hcl
  obtain ⟨G, hc, hw, hi, hl⟩ := hM r hr ((r ^ b) ^ q.a) le_rfl
  refine ⟨_, G, hsize, hi.trans_lt hq, hl.trans_le hcl,
    noRotation_of_word hw, word_avoids_A hw, ?_⟩
  rintro l hl' ⟨f⟩
  exact (hc l hl').false f




end SixVertexEH
end

-- Source XMain.lean
section
/-!
# The label arguments for arbitrary partially ordered labels
The two rules lemmas and the joint witness use precisely the statements in the
candidate formalization. Both directions use the shared definitions of the positive development.
-/

noncomputable section
open SimpleGraph Filter
namespace SixVertexEH
variable {V L : Type}

/-- An independent placement of three distinct tokens. -/
def Placed (H : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j → t i ≠ t j ∧ ¬ H.Adj (t i) (t j)

/-- One token slides along an edge, leaving a valid placement. -/
def Slide (H : SimpleGraph V) (t u : Fin 3 → V) : Prop :=
  Placed H u ∧ ∃ i, H.Adj (t i) (u i) ∧ ∀ j, j ≠ i → u j = t j

/-- Three tokens return to the same set with a cyclic permutation. -/
def Rotation (H : SimpleGraph V) : Prop :=
  ∃ t, Placed H t ∧ Relation.ReflTransGen (Slide H) t (fun i => t (i + 1))

/-- Theorem 17.1. One host witnesses all three exclusions and both size bounds. -/
theorem thm_17_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      ¬ Rotation G ∧ Avoids G graphA ∧ (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
      G.indepNum ≤ K ∧ (G.cliqueNum : ℝ) < (n : ℝ) ^ ε := by
  exact jointWitnessTest hε

/-- Label each edge in both orientations. Nonedges have no label. -/
structure Labelling (F : SimpleGraph V) (L : Type) where
  val : ∀ x y, F.Adj x y → L
  symm : ∀ x y (h : F.Adj x y), val x y h = val y x h.symm

/-- A pair has a particular label. Both endpoints are vertices of F. -/
def HasLabel {F : SimpleGraph V} (f : Labelling F L) (x y : V) (l : L) : Prop :=
  ∃ h : F.Adj x y, f.val x y h = l

/-- Triangle, nested edges and square rules (A)–(C). -/
structure ThreeRules [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) : Prop where
  triangle : ∀ x y z a b c, HasLabel f x y a → HasLabel f y z b → HasLabel f z x c →
    (a = c ∧ a < b) ∨ (a = b ∧ a < c) ∨ (b = c ∧ b < a)
  nested : ∀ x y z a b, HasLabel f x y a → HasLabel f x z b → a < b → F.Adj y z
  square : ∀ x y z w a b c d, HasLabel f x y a → HasLabel f y z b →
    HasLabel f z w c → HasLabel f w x d → x ≠ z → y ≠ w → ¬ F.Adj x z → ¬ F.Adj y w →
    (a = d ∧ b = c) ∨ (a = b ∧ c = d)


open SixCycle
namespace Labelling
open scoped Classical
variable [Fintype V] [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L)

/-- Encode a label by the set of oriented edges below it. Only attained
labels need to be reflected, even if the partial order itself is infinite. -/
def lower (a : L) : Finset (Finset (V × V)) :=
  Finset.univ.filter fun r => ∃ x y h, r = {(x,y)} ∧ f.val x y h ≤ a

theorem lower_sub {x y : V} {a b : L} (ha : HasLabel f x y a) :
    f.lower a ⊆ f.lower b ↔ a ≤ b := by
  obtain ⟨e, rfl⟩ := ha
  constructor
  · intro h
    have hx : ({(x,y)} : Finset (V × V)) ∈ f.lower (f.val x y e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, e, rfl, le_rfl⟩
    obtain ⟨_, u, v, h', eq, le⟩ := Finset.mem_filter.mp (h hx)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective eq)
    exact le
  · intro h r hr
    obtain ⟨hm,u,v,h',eq,le⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hm,u,v,h',eq,le.trans h⟩

/-- Nonedges get a dummy value. All comparisons will be on actual edges. -/
def encode : Labels (V × V) V where
  rows x y := if h : F.Adj x y then f.lower (f.val x y h) else ∅
  blocks _ _ := ∅
  set _ _ := ∅

theorem atEdge {x y : V} {a : L} (h : HasLabel f x y a) :
    f.encode.label x y = (f.lower a, ∅) := by
  obtain ⟨e, rfl⟩ := h
  simp [Labels.label, encode, e]

theorem eqLabel {x y u v : V} {a b : L} (ha : HasLabel f x y a) (hb : HasLabel f u v b) :
    f.encode.label x y = f.encode.label u v ↔ a = b := by
  rw [f.atEdge ha, f.atEdge hb, Prod.mk.injEq]
  constructor
  · intro h
    exact le_antisymm ((f.lower_sub ha).mp h.1.subset) ((f.lower_sub hb).mp h.1.symm.subset)
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem ltLabel {x y u v : V} {a b : L} (ha : HasLabel f x y a) (hb : HasLabel f u v b) :
    Smaller (f.encode.label x y) (f.encode.label u v) ↔ a < b := by
  rw [f.atEdge ha, f.atEdge hb]
  change ((f.lower a ⊆ f.lower b ∧ ¬ f.lower b ⊆ f.lower a) ∧
    (∅ : Finset (V × V)) ⊆ ∅) ↔ a < b
  rw [f.lower_sub ha, f.lower_sub hb, ← lt_iff_le_not_ge]
  exact and_iff_left (Finset.empty_subset _)

end Labelling

theorem HasLabel.rev {F : SimpleGraph V} {f : Labelling F L} {x y : V} {a : L}
    (h : HasLabel f x y a) : HasLabel f y x a := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, (f.symm _ _ e).symm⟩

theorem ThreeRules.toRules [Fintype V] [PartialOrder L] {F : SimpleGraph V}
    {f : Labelling F L} (h : ThreeRules f) : Rules F f.encode := by
  have edge {x y : V} (e : F.Adj x y) : HasLabel f x y (f.val x y e) := ⟨e,rfl⟩
  constructor
  · intro x y
    by_cases e : F.Adj x y
    · exact (f.eqLabel (edge e) (edge e).rev).mpr rfl
    · have ne : ¬ F.Adj y x := fun a => e a.symm
      simp [Labels.label, Labelling.encode, e, ne]
  · intro x y z e g k
    have a := edge e
    have b := edge k
    have c := edge g
    rcases h.triangle x y z _ _ _ a b c.rev with p|p|p
    · exact Or.inl ⟨(f.eqLabel a c).mpr p.1, (f.ltLabel a b).mpr p.2⟩
    · have t := p.2
      rw [p.1] at t
      exact Or.inr (Or.inl ⟨(f.eqLabel b a.rev).mpr p.1.symm, (f.ltLabel b c.rev).mpr t⟩)
    · have t := p.2
      rw [p.1] at t
      exact Or.inr (Or.inr ⟨(f.eqLabel c.rev b.rev).mpr p.1.symm, (f.ltLabel c.rev a).mpr t⟩)
  · intro x y z e g ht
    exact h.nested x y z _ _ (edge e) (edge g) ((f.ltLabel (edge e) (edge g)).mp ht)
  · intro x y z w q
    have a := edge q.xy
    have b := edge q.yz
    have c := edge q.zw
    have d := edge q.wx
    rcases h.square x y z w _ _ _ _ a b c d q.ne_xz q.ne_yw q.not_xz q.not_yw with p|p
    · exact .inl ⟨(f.eqLabel a d.rev).mpr p.1,(f.eqLabel b.rev c).mpr p.2⟩
    · exact .inr ⟨(f.eqLabel a.rev b).mpr p.1,(f.eqLabel d c.rev).mpr p.2.symm⟩

/-- Lemma 17.2. The complement of a graph satisfying the three rules. -/
theorem lem_17_2 [Fintype V] [PartialOrder L] (F : SimpleGraph V)
    (f : Labelling F L) (h : ThreeRules f) :
    ¬ Rotation Fᶜ ∧ ∀ l : ℕ, 6 ≤ l → Avoids Fᶜ (cycleGraph l) := by
  have r := h.toRules
  constructor
  · change ¬ ErdosHajnal.AdmitsRotation Fᶜ
    apply noRotation_of_rules (L := f.encode)
    rwa [compl_compl]
  · rintro l hl ⟨e⟩
    exact (r.no_long_cycle l hl).false e

/-- Membership in the threshold component Cₐ(x), with paths of length zero allowed. -/
def Above [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) (a : L) (x y : V) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ l, HasLabel f u v l ∧ a ≤ l) x y

/-- The additional intersection prohibition (D). The two thresholds q and r
are not required to be different and need not be edge labels. -/
def RuleD [PartialOrder L] {F : SimpleGraph V} (f : Labelling F L) : Prop :=
  ∀ y z s, HasLabel f y z s → ∀ p q r, p < s → ¬ p ≤ q → ¬ q ≤ s → ¬ p ≤ r → ¬ r ≤ s →
    ¬ ∃ x, Above f p y x ∧ Above f q y x ∧ Above f r z x

/-- Existence of labels in some partially ordered set satisfying (A)–(C). -/
def AdmitsThree (F : SimpleGraph V) : Prop :=
  ∃ (L : Type) (_ : PartialOrder L) (f : Labelling F L), ThreeRules f



/-- A three-element suborder in the product order, with precisely one
comparable pair of distinct elements. The exceptional edge is the base
opposite vertex 5 in the unique triangle. -/
def paint (i j x y : Fin 6) : Fin 3 × Fin 3 :=
  if x = 5 ∨ y = 5 then (0,1) else
  if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then (1,1) else (2,0)

/-- A finite test using the edge labels directly, with no enumeration of
additional unused colours. -/
def tests (G : SimpleGraph (Fin 6)) (c : Fin 6 → Fin 6 → Fin 3 × Fin 3) : Prop :=
  (∀ x y, c x y = c y x) ∧
  (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      ((c x y = c z x ∧ c x y < c y z) ∨ (c x y = c y z ∧ c x y < c z x) ∨
        (c y z = c z x ∧ c y z < c x y))) ∧
  (∀ x y z, G.Adj x y → G.Adj x z → c x y < c x z → G.Adj y z) ∧
  (∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x →
    x ≠ z → y ≠ w → ¬ G.Adj x z → ¬ G.Adj y w →
    ((c x y = c w x ∧ c y z = c z w) ∨ (c x y = c y z ∧ c z w = c w x)))

theorem ofTests (G : SimpleGraph (Fin 6)) (c : Fin 6 → Fin 6 → Fin 3 × Fin 3)
    (h : tests G c) : AdmitsThree G := by
  let f : Labelling G (Fin 3 × Fin 3) := ⟨fun x y _ => c x y, fun x y _ => h.1 x y⟩
  refine ⟨_, inferInstanceAs (PartialOrder (Fin 3 × Fin 3)), f, ?_⟩
  constructor
  · rintro x y z a b d ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact h.2.1 _ _ _ u v w
  · rintro x y z a b ⟨u, rfl⟩ ⟨v, rfl⟩
    exact h.2.2.1 _ _ _ u v
  · rintro x y z w a b d e ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact h.2.2.2 _ _ _ _ u v s t

theorem notBetween {α : Type} [PartialOrder α] {p s q : α}
    (h : p < s) (u : ¬ p < q) (v : ¬ q < s) : ¬ p ≤ q ∧ ¬ q ≤ s := by
  constructor
  · intro e
    have a : q ≤ p := by by_contra w; exact u (lt_of_le_not_ge e w)
    exact v (a.trans_lt h)
  · intro e
    have a : s ≤ q := by by_contra w; exact v (lt_of_le_not_ge e w)
    exact u (h.trans_le a)

theorem twoSteps {F : SimpleGraph V} [PartialOrder L] {f : Labelling F L}
    {a : L} {x y z : V} (h : HasLabel f x y a) (g : HasLabel f y z a) : Above f a x z :=
  .tail (.single ⟨a,h,le_rfl⟩) ⟨a,g,le_rfl⟩

/-- The forced labels from the two squares produce three length-two walks
from the ends of 34 to vertex 1 in the three threshold subgraphs. -/
theorem violateD [PartialOrder L] {f : Labelling graphAᶜ L}
    (h : ThreeRules f) (d : RuleD f) : False := by
  let g : F151 ↪g graphAᶜ := labelling151.symm.toEmbedding
  have no {i j : Fin 6} (e : ¬ F151.Adj i j) : ¬ graphAᶜ.Adj (g i) (g j) :=
    mt g.map_rel_iff.mp e
  have yes (i j : Fin 6) (e : F151.Adj i j) :
      HasLabel f (g i) (g j) (f.val _ _ (g.map_rel_iff.mpr e)) := ⟨_,rfl⟩
  have a := yes 0 1 (by decide)
  have b := yes 0 4 (by decide)
  have c := yes 1 2 (by decide)
  have e := yes 2 3 (by decide)
  have t := yes 1 5 (by decide)
  have u := yes 3 5 (by decide)
  have v := yes 4 5 (by decide)
  have w := yes 3 4 (by decide)
  obtain ⟨i,j,k,l,m⟩ := force151 h.toRules g
  have lt := (f.ltLabel t w).mp m
  rw [← (f.eqLabel a b).mp i] at b
  rw [← (f.eqLabel c e).mp j] at e
  rw [← (f.eqLabel t u).mp k] at u
  rw [← (f.eqLabel t v).mp l] at v
  have q := notBetween (q := f.val _ _ (g.map_rel_iff.mpr (show F151.Adj 1 2 by decide)))
    lt (fun hl => no (by decide) (h.nested _ _ _ _ _ u e.rev hl))
       (fun hl => no (by decide) (h.nested _ _ _ _ _ e.rev w hl))
  have r := notBetween (q := f.val _ _ (g.map_rel_iff.mpr (show F151.Adj 0 1 by decide)))
    lt (fun hl => no (by decide) (h.nested _ _ _ _ _ v b.rev hl))
       (fun hl => no (by decide) (h.nested _ _ _ _ _ b.rev w.rev hl))
  exact d _ _ _ w _ _ _ lt q.1 q.2 r.1 r.2
    ⟨g 1, twoSteps u t.rev, twoSteps e.rev c.rev, twoSteps b.rev a⟩

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 6000000 in
/-- Lemma 17.3. Both orientations satisfy the first three rules. Rule (D)
excludes the complement of A. -/
theorem lem_17_3 :
    AdmitsThree graphA ∧ AdmitsThree graphAᶜ ∧
      ¬ ∃ (L : Type) (_ : PartialOrder L) (f : Labelling graphAᶜ L), ThreeRules f ∧ RuleD f := by
  refine ⟨ofTests _ (paint 0 1) ?_, ofTests _ (paint 2 4) ?_, ?_⟩
  · unfold tests graphA
    simp only [lt_iff_le_not_ge, Prod.le_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold tests graphA
    simp only [compl_adj, lt_iff_le_not_ge, Prod.le_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · rintro ⟨L, inst, f, h, d⟩
    exact violateD h d


/-- Proposition 20.2. The same β works for all sufficiently large r and all
host orders n between 1 and the stated power of m. -/
theorem prop_20_2 (g : ℕ) (hg : 200 ≤ g) :
    let R := 5 * g
    let h : ℕ := 100 ^ (R + 1)
    let a := g * h
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ (r ^ b) ^ a →
    ∃ G : SimpleGraph (Fin n), ¬ Rotation G ∧ Avoids G graphA ∧
      (∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l)) ∧
      G.indepNum ≤ 2 ^ R ∧ G.cliqueNum < 3 * (r ^ b) ^ (3 * h + 1) := by
  exact samplingFixed g hg

/-- Theorem 20.3. The threshold t₀ can depend on s. All conclusions are
required of a single host, whose order is bounded below. -/
theorem thm_20_3 (s : ℕ) (hs : 2 ^ 1001 ≤ s) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (t : ℝ) ^ (Real.logb 2 (s : ℝ) / 16) ≤ (n : ℝ) ∧
      G.indepNum < s ∧ G.cliqueNum < t ∧ ¬ Rotation G ∧ Avoids G graphA ∧
      ∀ l : ℕ, 6 ≤ l → Avoids G (cycleGraph l) := by
  exact fixedThreshold s hs









/-- Theorem 1.1. Exactly the six-cycle, A, and their complements are exceptional
among graphs on six vertices. No primeness hypothesis on H is needed. -/
theorem thm_1_1 {V : Type} [Fintype V] (H : SimpleGraph V) (hn : Fintype.card V = 6) :
    EH H ↔ (¬ Nonempty (H ≃g sixCycle)) ∧ (¬ Nonempty (H ≃g graphA)) ∧
      (¬ Nonempty (Hᶜ ≃g sixCycle)) ∧ (¬ Nonempty (Hᶜ ≃g graphA)) := by
  exact ⟨classificationNecessary H,classificationSufficient H hn⟩


end SixVertexEH
end
end
