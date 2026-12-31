import Proof09

-- Source AllPins.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

abbrev Pos (u : Fin 5) (f : Entry G) := f u

structure Fixed (G : SimpleGraph V) (R P : Finset V) (T : Finset (Entry G)) : Prop
    extends Archive G R P T where
  distinct : ∀ u, Set.InjOn (fun f => trace G (Pos u f) P) (T:Set (Entry G))
  pins : ∀ u v : Fin 5, u ≠ v → ∃ p ∈ P, ∀ f ∈ T, G.Adj p (f u) ∧ ¬ G.Adj p (f v)

theorem Fixed.sub (h : Fixed G R P T) (hs : U ⊆ T) : Fixed G R P U where
  mem := fun _ hf => h.mem _ (hs hf)
  inj := fun u _ hf _ hg => h.inj u (hs hf) (hs hg)
  sep := fun _ hf _ hg => h.sep _ (hs hf) _ (hs hg)
  distinct := fun u _ hf _ hg => h.distinct u (hs hf) (hs hg)
  pins u v hn := by
    obtain ⟨p,hp,he⟩ := h.pins u v hn
    exact ⟨p,hp,fun _ hf => he _ (hs hf)⟩

abbrev Pairs := {x : Fin 5 × Fin 5 // x.1 ≠ x.2}

theorem pinClasses (h : TraceSetting G pentagonLeaf R P e r)
    (hx : X ⊆ R) (hi : Set.InjOn (fun x => trace G x P) (X:Set V))
    (he : ∀ x ∈ X, ∀ y ∈ X, (trace G x P).card = (trace G y P).card)
    (ht : Archive G X P T) (hb : ∀ U ⊆ T, Fixed G R P U → U.card ≤ m) :
    T.card ≤ P.card^Fintype.card Pairs * m := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h.pins
  have sep (f : Entry G) (q : Pairs) : ∃ p : P, f ∈ T →
      G.Adj p.val (f q.val.1) ∧ ¬ G.Adj p.val (f q.val.2) := by
    by_cases hf : f ∈ T
    · have h₁ := ht.mem _ hf q.val.1
      have h₂ := ht.mem _ hf q.val.2
      obtain ⟨x,hx,ha,hb⟩ := equalSize (he _ h₁ _ h₂)
        (fun hh => q.property (f.injective (hi h₁ h₂ hh)))
      exact ⟨⟨x,hx⟩,fun _ => ⟨ha,hb⟩⟩
    exact ⟨⟨p,hp⟩,fun hh => (hf hh).elim⟩
  choose c hc using sep
  apply classes (T:=Finset.univ) T c (fun _ _ => Finset.mem_univ _) (by simp)
  intro U hu hd
  rcases U.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  obtain ⟨g,hg⟩ := h₀
  apply hb U hu
  refine { mem := fun _ hf u => hx (ht.mem _ (hu hf) u)
           inj := fun u _ hf _ hg => ht.inj u (hu hf) (hu hg)
           sep := fun _ hf _ hg => ht.sep _ (hu hf) _ (hu hg)
           distinct := ?_
           pins := ?_ }
  · intro u i h₁ j h₂ hh
    exact ht.inj u (hu h₁) (hu h₂)
      (hi (ht.mem _ (hu h₁) u) (ht.mem _ (hu h₂) u) hh)
  intro u v hn
  let q : Pairs := ⟨(u,v),hn⟩
  refine ⟨_,(c g q).property,?_⟩
  intro f hf
  rw [hd _ hg _ hf]
  exact hc f q (hu hf)

def cost (G : SimpleGraph V) (R P : Finset V) (η : ℝ) (k : ℕ) :=
  q G R η * (3*k*q G R η * primeLoss G R P) * k

theorem regularPair (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (ht : Fixed G R P T) (hn : u ≠ v) :
    ∃ U ⊆ T, Regular G (Pos u) (Pos v) U ∧ T.card ≤ cost G R P η U.card := by
  let a (i : T) := i.val u
  let b (i : T) := i.val v
  obtain ⟨p,hp,hp'⟩ := ht.pins _ _ hn
  obtain ⟨t,ht',ht''⟩ := ht.pins _ _ hn.symm
  have l := make (G:=G) (a:=a) (b:=b)
    (fun i j he => Subtype.ext (ht.inj u i.property j.property he))
    (P:=P) (R:=R) (fun i j he => Subtype.ext (ht.distinct u i.property j.property he))
    (fun i => ht.mem _ i.property _) (fun i => ht.mem _ i.property _)
    ⟨_,hp,fun i => hp' _ i.property⟩
    ⟨_,ht',fun i => (ht'' _ i.property).symm⟩
    (fun i j => i.val.map_adj_iff.trans j.val.map_adj_iff.symm)
  obtain ⟨A,_,⟨d,hd⟩,hc⟩ := l.best h hw Finset.univ
  rw [Finset.card_univ,Fintype.card_coe] at hc
  refine ⟨A.image Subtype.val,?_,⟨d,?_⟩,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact i.property
  · intro f hf g hg hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    exact hd i hi j hj (fun he => hn (congrArg Subtype.val he))
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hc

end SixVertexEH.Records
end
end

-- Source SwapRow.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

def Off (T : Finset (Entry G)) (u v : Fin 5) : Prop :=
  ∀ f ∈ T, ∀ g ∈ T, f ≠ g → G.Adj (f u) (g v)

theorem Off.swap (ho : Off T u v) : Off T v u :=
  fun _ hf _ hg hn => (ho _ hg _ hf hn.symm).symm

def Ready (T : Finset (Entry G)) : Prop :=
  ∀ u v, u ≠ v → Regular G (Pos u) (Pos v) T

theorem Ready.off (h : Ready T) (hn : u ≠ v) (ho : ¬ Off T u v)
    (hf : f ∈ T) (hg : g ∈ T) (hne : f ≠ g) : ¬ G.Adj (f u) (g v) := by
  obtain ⟨d,hd⟩ := h u v hn
  intro he
  exact ho (fun _ hi _ hj hn => (hd _ hi _ hj hn).mpr ((hd _ hf _ hg hne).mp he))

theorem forceEdge (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (ht : Fixed G R P T) (hu : Ready T) (hc : q G R η < T.card)
    (he : C.Adj u v) : Off T u v := by
  by_contra hn
  apply hc.not_ge
  apply indexBound h.free hw (ht.inj u) (fun _ hi => ht.mem _ hi u)
  intro i hi
  exact ⟨i v,i.map_adj_iff.mpr he.symm,
    fun _ hj hj' => hu.off he.ne.symm (fun h => hn h.swap) hi hj hj'.symm⟩

theorem replace (h : Avoids G pentagonLeaf) (hs : Witness P f g)
    (he : ∀ j, j ≠ u → (G.Adj (f u) (g j) ↔ C.Adj u j)) : False := by
  obtain ⟨p,_,hp,hn⟩ := hs u
  let z (i : Fin 5) := if i = u then f u else g i
  have z₀ : z u = f u := by simp [z]
  have z₁ (i) (hne : i ≠ u) : z i = g i := by simp [z,hne]
  refine noOne h (f:=z) ?_ p u (by rw [z₀];exact hp)
    (fun i hi => by rw [z₁ i hi];exact hn i)
  intro i j
  by_cases hi : i = u
  · subst i
    by_cases hj : j = u
    · subst j;simp
    rw [z₀,z₁ _ hj]
    exact he j hj
  by_cases hj : j = u
  · subst j
    rw [G.adj_comm,C.adj_comm,z₀,z₁ _ hi]
    exact he i hi
  rw [z₁ _ hi,z₁ _ hj]
  exact g.map_adj_iff

theorem extra (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (ht : Fixed G R P T) (hu : Ready T) (hc : q G R η < T.card) (u : Fin 5) :
    ∃ v, u ≠ v ∧ ¬ C.Adj u v ∧ Off T u v := by
  by_contra! hn
  obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp ((qpos h.rows hw).trans_lt hc)
  have same (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) (v) (hv : v ≠ u) :
      G.Adj (i u) (j v) ↔ C.Adj u v := by
    by_cases he : C.Adj u v
    · exact iff_of_true (forceEdge h hw ht hu hc he _ hi _ hj hne) he
    exact iff_of_false (hu.off hv.symm (hn _ hv.symm he) hi hj hne) he
  rcases ht.sep _ hf _ hg hne with hs|hs
  · exact replace h.free hs (same _ hf _ hg hne)
  exact replace h.free hs (same _ hg _ hf hne.symm)

set_option maxHeartbeats 2000000 in
theorem odd (p : Fin 5 → Fin 5) (hn : ∀ i, p i ≠ i) : ∃ i, p (p i) ≠ i := by
  have h : ∀ a b c d e : Fin 5, let f := ![a,b,c,d,e]
      (∀ i, f i ≠ i) → ∃ i, f (f i) ≠ i := by decide +kernel
  have he : ![p 0,p 1,p 2,p 3,p 4] = p := by funext i;fin_cases i <;> rfl
  have hh := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rw [he] at hh
  exact hh hn

theorem opposite (u v w : Fin 5) (h₁ : u ≠ v) (h₂ : u ≠ w)
    (h₃ : ¬ C.Adj u v) (h₄ : ¬ C.Adj u w) (h₅ : v ≠ w) : C.Adj v w := by
  revert u v w
  simp only [C,cycleGraph_adj]
  decide +kernel

theorem center (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (ht : Fixed G R P T) (hu : Ready T) (hc : q G R η < T.card) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ ¬ C.Adj u v ∧ ¬ C.Adj u w ∧ C.Adj v w ∧
      Off T u v ∧ Off T u w := by
  choose p hp hn ho using extra h hw ht hu hc
  obtain ⟨i,hi⟩ := odd p (fun i => (hp i).symm)
  have h₁ := (hp i).symm
  have h₂ := hp (p i)
  have h₃ : ¬ C.Adj (p i) i := fun h => hn i h.symm
  have h₄ := hn (p i)
  exact ⟨p i,i,p (p i),h₁,h₂,h₃,h₄,opposite _ _ _ h₁ h₂ h₃ h₄ hi.symm,(ho i).swap,ho _⟩

end SixVertexEH.Records
end
end

-- Source Exception.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

def Arc (G : SimpleGraph V) (u : Fin 5) (p : V) (f g : Entry G) : Prop :=
  G.Adj p (f u) ∧ (∀ i, ¬ G.Adj p (g i)) ∧ ¬ G.Adj (f u) (g u)

theorem exception (h : TraceSetting G pentagonLeaf R P e r) (ht : Fixed G R P T)
    (huv : u ≠ v) (hn : ¬ C.Adj u v) (ho : Off T u v)
    (hf : f ∈ T) (hg : g ∈ T) (hl : l ∈ T) (hp : p ∈ P) (hv : G.Adj p (f v))
    (ha : Arc G u p f g) (hb : Arc G u p f l) : g = l := by
  by_contra hne
  have hfg : f ≠ g := fun he => ha.2.1 u (he ▸ ha.1)
  have hfl : f ≠ l := fun he => hb.2.1 u (he ▸ hb.1)
  have hf' : ¬ G.Adj (f u) (f v) := mt f.map_adj_iff.mp hn
  have hg' : ¬ G.Adj (g u) (g v) := mt g.map_adj_iff.mp hn
  have he := Split.noEndsPent h.free h.marker
  obtain ⟨t,ht',hpin⟩ := ht.pins _ _ huv
  have hm : ¬ G.Adj (g v) (f v) := fun had => ha.2.2
    (matchBit he ht' (ht.mem _ hf u) (ht.mem _ hg u) (ht.mem _ hg v) (ht.mem _ hf v)
      (hpin _ hf).1 (hpin _ hg).1 (hpin _ hg).2 (hpin _ hf).2
      (ho _ hf _ hg hfg) hf' hg' (ho _ hg _ hf hfg.symm) had)
  exact he _ hp _ (ht.mem _ hf u) _ (ht.mem _ hg v) _ (ht.mem _ hl u) _ (ht.mem _ hf v)
    ha.1 (ha.2.1 _) (hb.2.1 _) hv (ho _ hf _ hg hfg) (ho.swap _ hg _ hl hne)
    (ho _ hl _ hf hfl.symm) hb.2.2 hf' hm

def Choice (G : SimpleGraph V) (u v w : Fin 5) (p : V) (f : Entry G) : Prop :=
  G.Adj p (f u) ∧ ¬ G.Adj p (f v) ∧ ¬ G.Adj p (f w)

theorem clique (h : TraceSetting G pentagonLeaf R P e r) (ht : Fixed G R P T)
    (hv : ¬ C.Adj u v) (hw : ¬ C.Adj u w) (ho : Off T u v) (ho' : Off T u w)
    (he : Off T v w) (hp : p ∈ P) : (T.filter (Choice G u v w p)).card ≤ homOn G R := by
  apply cliqueIndices (Pos u) (fun _ hi => ht.mem _ (Finset.mem_filter.mp hi).1 u)
  intro f hf g hg hne
  obtain ⟨hf,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hf
  obtain ⟨hg,h₄,h₅,h₆⟩ := Finset.mem_filter.mp hg
  by_contra hn
  exact Split.noEndsPent h.free h.marker _ hp _ (ht.mem _ hf u) _ (ht.mem _ hg v)
    _ (ht.mem _ hf w) _ (ht.mem _ hg u) h₁ h₅ h₃ h₄
    (ho _ hf _ hg hne) (he _ hg _ hf hne.symm) (ho'.swap _ hf _ hg hne)
    (mt f.map_adj_iff.mp hw) hn (fun h => hv (g.map_adj_iff.mp h.symm))

end SixVertexEH.Records
end
end

-- Source FewCycles.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

theorem cover [DecidableEq I] {B : Finset I} {F : V → Finset I} (hs : B ⊆ P.biUnion F)
    (h : ∀ p ∈ P, (F p).card ≤ k) : B.card ≤ P.card*k := by
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum h

def Against (P : Finset V) (u : Fin 5) (f g : Entry G) : Prop :=
  ∃ p ∈ P, Arc G u p f g

set_option maxHeartbeats 1000000 in
theorem bounded (h : TraceSetting G pentagonLeaf R P e r) (ht : Fixed G R P T)
    (hc : U ⊆ T) (huv : u ≠ v) (huw : u ≠ w) (hv : ¬ C.Adj u v) (hw : ¬ C.Adj u w)
    (ho : Off T u v) (ho' : Off T u w) (hf : f ∈ U)
    (hn : ∀ p ∈ P, ¬ Choice G u v w p f) : (U.filter (Against P u f)).card ≤ P.card := by
  let F (p : V) := U.filter (Arc G u p f)
  have hs : U.filter (Against P u f) ⊆ P.biUnion F := by
    intro g hg
    obtain ⟨hg,p,hp,ha⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hg,ha⟩⟩
  rw [← Nat.mul_one P.card]
  apply cover (F:=F) hs
  intro p hp
  apply Finset.card_le_one.mpr
  intro g hg l hl
  obtain ⟨hg,ha⟩ := Finset.mem_filter.mp hg
  obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hl
  by_cases he : G.Adj p (f v)
  · exact exception h ht huv hv ho (hc hf) (hc hg) (hc hl) hp he ha hb
  have he' : G.Adj p (f w) := by by_contra hh;exact hn p hp ⟨ha.1,he,hh⟩
  exact exception h ht huw hw ho' (hc hf) (hc hg) (hc hl) hp he' ha hb

theorem readyBound (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    (ht : Fixed G R P T) (hu : Ready T) :
    T.card ≤ max (q G R η) ((3*P.card+1)*homOn G R) := by
  by_cases hc : T.card ≤ q G R η
  · exact le_max_of_le_left hc
  obtain ⟨u,v,w,huv,huw,hv,hw',he,ho,ho'⟩ := center h hw ht hu (lt_of_not_ge hc)
  let F (p : V) := T.filter (Choice G u v w p)
  let D := P.biUnion F
  have hd : D.card ≤ P.card * homOn G R :=
    cover (F:=F) (Finset.Subset.refl D) (fun _ hp => clique h ht hv hw' ho ho'
      (forceEdge h hw ht hu (lt_of_not_ge hc) he) hp)
  let B := T \ D
  have hb : B ⊆ T := Finset.sdiff_subset
  have h₁ (f) (hf : f ∈ B) : (B.filter (Against P u f)).card ≤ P.card := by
    apply bounded h ht hb huv huw hv hw' ho ho' hf
    intro p hp hh
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_biUnion.mpr
      ⟨p,hp,Finset.mem_filter.mpr ⟨hb hf,hh⟩⟩)
  obtain ⟨A,ha,hc',hh⟩ := thinRelation (Against P u) B h₁
  have hs := ha.trans hb
  have hA : A.card ≤ homOn G R := by
    apply cliqueIndices (Pos u) (fun _ hf => ht.mem _ (hs hf) u)
    intro f hf g hg hn
    by_contra hd
    rcases ht.sep _ (hs hf) _ (hs hg) hn with hfg|hgf
    · obtain ⟨p,hp,hx,hp'⟩ := hfg u
      exact hh _ hf _ hg hn ⟨p,hp,hx,hp',hd⟩
    obtain ⟨p,hp,hx,hp'⟩ := hgf u
    exact hh _ hg _ hf hn.symm ⟨p,hp,hx,hp',fun h => hd h.symm⟩
  apply le_max_of_le_right
  have hs' : T ⊆ D ∪ B := fun f hf => by
    by_cases he : f ∈ D
    · exact Finset.mem_union_left _ he
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf,he⟩)
  exact (Finset.card_le_card hs').trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add hd (hc'.trans (Nat.mul_le_mul_left _ hA))).trans_eq (by ring)))

end SixVertexEH.Records
end
end

-- Source Iteration.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

def budget (t : ℕ) : ℕ → ℕ
  | 0 => t + 3
  | n+1 => t + (1 + budget t n + t + 5) + budget t n

theorem iterate (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    {t : ℕ} (hq : q G R η ≤ base G R P^t) (ht : Fixed G R P T) (D : Finset Pairs)
    (hr : ∀ d : Pairs, d ∉ D → Regular G (Pos d.val.1) (Pos d.val.2) T) :
    T.card ≤ (base G R P)^budget t D.card := by
  let b := base G R P
  obtain ⟨hu,hp,hh⟩ := small h
  have hb : 1 ≤ b := (show 1 ≤ 4 by decide).trans hu
  induction D using Finset.induction_on generalizing T with
  | empty =>
    have hs : Ready T := fun u v hn => hr ⟨(u,v),hn⟩ (by simp)
    rw [Finset.card_empty,budget]
    apply (readyBound h hw ht hs).trans
    apply max_le
    · exact hq.trans (Nat.pow_le_pow_right hb (by omega))
    have h₁ : P.card+1 ≤ b := by unfold b base;omega
    have h₂ : 3*P.card+1 ≤ b^2 :=
      (show 3*P.card+1 ≤ 4*b by omega).trans (by rw [sq];exact Nat.mul_le_mul_right _ hu)
    exact (Nat.mul_le_mul h₂ hh).trans (by
      change b^2*b ≤ b^(t+3)
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hb (by omega))
  | @insert d D hd ih =>
    obtain ⟨U,hs,⟨c,hc⟩,he⟩ := regularPair h hw ht d.property
    have hU : U.card ≤ b^budget t D.card := by
      apply ih (ht.sub hs)
      intro i hi
      by_cases hn : i = d
      · subst i;exact ⟨c,hc⟩
      obtain ⟨p,hp⟩ := hr i (by simp [hn,hi])
      exact ⟨p,fun _ hf _ hg => hp _ (hs hf) _ (hs hg)⟩
    rw [Finset.card_insert_of_notMem hd,budget]
    refine he.trans ?_
    have h₃ : 3 ≤ b^1 := by rw [pow_one];exact (show 3 ≤ 4 by decide).trans hu
    exact (Nat.mul_le_mul (Nat.mul_le_mul hq (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h₃ hU) hq) (lossBound h))) hU).trans_eq
      (by simp only [pow_add,b,mul_assoc])

end SixVertexEH.Records
end
end

-- Source PentEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Records
open Rows TwoRows
variable {I V : Type} {G : SimpleGraph V} {R P X Y K : Finset V} {e r p : V}
  {S A : Finset I} {a b c : I → V} {η : ℝ} {m k : ℕ}
variable {T U : Finset (Entry G)} {f g l : Entry G} {u v w : Fin 5}

def price (t : ℕ) := Fintype.card Pairs + budget t (Fintype.card Pairs)

theorem block (h : TraceSetting G pentagonLeaf R P e r) (hw : Works C η)
    {t : ℕ} (hq : q G R η ≤ base G R P^t)
    (hx : X ⊆ R) (hi : Set.InjOn (fun x => trace G x P) (X:Set V))
    (he : ∀ x ∈ X, ∀ y ∈ X, (trace G x P).card = (trace G y P).card) :
    X.card ≤ base G R P ^ ((price t+1)+(1+t)) := by
  obtain ⟨T,ht,hc⟩ := pack hw hx hi
  let b := base G R P
  have hp : P.card+1 ≤ b := by unfold b base;omega
  have hh : 2 ≤ b := by unfold b base;omega
  have hT : T.card ≤ b^price t := by
    unfold price
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (small h).2.1 _))
    apply pinClasses h hx hi he ht
    intro U _ hu
    have ht' := iterate h hw hq hu Finset.univ (by simp)
    rwa [Finset.card_univ] at ht'
  have hh' := bump hh hT
  rw [pow_add,pow_add _ 1 t,pow_one]
  refine hc.trans (le_trans ?_ (Nat.mul_le_mul hh' (Nat.mul_le_mul hp hq)))
  rw [Nat.succ_mul T.card]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left (q G R η) (Nat.succ_pos P.card)) _

theorem tracesBound : ∃ z : ℝ, TraceCondition pentagonLeaf z := by
  obtain ⟨η,hw⟩ := pentagon_eh
  obtain ⟨t,ht⟩ := exists_nat_gt (1/η)
  refine ⟨↑(1+((price t+1)+(1+t))),Rows.ofBound (Nat.le_add_right ..) ?_⟩
  intro n G R P e r h X hx _ hi
  have hh : (1:ℝ) ≤ homOn G R := by exact_mod_cast h.rows
  have he := Real.rpow_le_rpow_of_exponent_le hh ht.le
  rw [Real.rpow_natCast] at he
  have hq : q G R η ≤ base G R P ^ t := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_left (small h).2.2 _)
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow]
    exact (Nat.floor_le (by positivity)).trans he
  have hp : P.card+1 ≤ base G R P := by unfold base;omega
  rw [pow_add,pow_one]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  apply bySize X G (Finset.Subset.refl P)
  intro A ha hA
  exact block h hw hq (ha.trans hx) (fun _ hu _ hv => hi (ha hu) (ha hv)) hA

end SixVertexEH.Records
namespace SixVertexEH
/-- Theorem 7.1. The pentagon with a leaf. -/
theorem thm_7_1 : EH pentagonLeaf := by
  apply Rows.applyLeaf 5 0 1 _ _ (by decide) Records.tracesBound
    Select.pentagonLeafIndex_eh Select.pentagonLeaf_mix <;> unfold pentagonLeaf <;> decide +kernel

end SixVertexEH
end
end

-- Source NetStart.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

/-- The rule for two rows and oppositely distinguishing pins. -/
theorem opposite (h : TraceSetting G net R P e r) (ha : a ∈ R) (hb : b ∈ R)
    (hx : x ∈ P) (hy : y ∈ P) (hxa : G.Adj x a) (hxb : ¬ G.Adj x b)
    (hya : ¬ G.Adj y a) (hyb : G.Adj y b) (hxy : G.Adj x y) : G.Adj a b := by
  by_contra hn
  obtain ⟨_,_,_,_,_,her,he,hu,hr,hr'⟩ := h.marker
  exact h.free (Copy.toNet hxy (he _ hx).symm hxa hxb (fun h => hr' _ hx h.symm)
    (he _ hy).symm hya hyb (fun h => hr' _ hy h.symm) (hu _ ha) (hu _ hb) her hn
    (fun h => hr _ ha h.symm) (fun h => hr _ hb h.symm))

def NoMiddle (G : SimpleGraph V) (R P : Finset V) :=
  ∀ p ∈ P, ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
    ¬ G.Adj p a → G.Adj p b → G.Adj p c → ¬ G.Adj p d →
    G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d → False

theorem middle (h : TraceSetting G net R P e r) : NoMiddle G R P := by
  intro p hp a ha b hb c hc d hd hpa hpb hpc hpd hab hbc hcd hac had hbd
  obtain ⟨_,_,_,_,_,_,he,hn,_⟩ := h.marker
  exact h.free (Copy.toNet hpb hpc (he _ hp).symm hpa hpd hbc
    (fun h => hn _ hb h.symm) hab.symm hbd (fun h => hn _ hc h.symm)
    (fun h => hac h.symm) hcd (hn _ ha) (hn _ hd) had)

/-- Keep row edges and complement every pair with an endpoint outside R.
This turns a middle test into the endpoint test used for prime selection. -/
def turn (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj a b := (a ∈ R ∧ b ∈ R ∧ G.Adj a b) ∨ ((a ∉ R ∨ b ∉ R) ∧ a ≠ b ∧ ¬ G.Adj a b)
  symm := ⟨by
    intro a b h
    rcases h with ⟨ha,hb,he⟩|⟨hn,hne,h⟩
    · exact .inl ⟨hb,ha,he.symm⟩
    exact .inr ⟨hn.symm,hne.symm,fun he => h he.symm⟩⟩
  loopless := ⟨by intro a h;rcases h with h|h;exact h.2.2.ne rfl;exact h.2.1 rfl⟩

theorem same (G : SimpleGraph V) (ha : a ∈ R) (hb : b ∈ R) :
    (turn G R).Adj a b ↔ G.Adj a b := by simp [turn,ha,hb]

theorem switched (h : TraceSetting G net R P e r) (hp : p ∈ P) (ha : a ∈ R) :
    (turn G R).Adj p a ↔ ¬ G.Adj p a := by
  have hn : p ∉ R := fun hh => Finset.disjoint_left.mp h.marker.1 hh hp
  have he : p ≠ a := fun hh => hn (hh.symm ▸ ha)
  simp [turn,hn,he]

theorem turned (h : TraceSetting G net R P e r) : Split.NoEnds (turn G R) R P := by
  intro p hp a ha b hb c hc d hd h₁ h₂ h₃ h₄ hab hbc hcd hac had hbd
  exact middle h _ hp _ ha _ hb _ hc _ hd
    ((switched h hp ha).mp h₁) (not_not.mp (mt (switched h hp hb).mpr h₂))
    (not_not.mp (mt (switched h hp hc).mpr h₃)) ((switched h hp hd).mp h₄)
    ((same G ha hb).mp hab) ((same G hb hc).mp hbc) ((same G hc hd).mp hcd)
    (mt (same G ha hc).mpr hac) (mt (same G ha hd).mpr had) (mt (same G hb hd).mpr hbd)

theorem prime (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hi : Set.InjOn (fun v => trace G v Y) (X:Set V)) (hc : X.Nonempty) :
    ∃ A ⊆ X, X.card ≤ A.card * primeLoss G R P ∧ PrimeOn G A := by
  have he : subgraphOn (turn G R) R = subgraphOn G R := by
    ext a b;exact same G a.property b.property
  have hh : homOn (turn G R) R = homOn G R := by unfold homOn;rw [he]
  have ht : Set.InjOn (fun v => trace (turn G R) v P) (X:Set V) := by
    intro a ha b hb h'
    apply hi ha hb
    ext x
    by_cases hxy : x ∈ Y
    · rw [traceMember G hxy,traceMember G hxy]
      have h₁ := agree (hy hxy) (G:=turn G R) (a:=a) (b:=b) h'
      rwa [switched h (hy hxy) (hx ha),switched h (hy hxy) (hx hb),not_iff_not] at h₁
    simp [trace,hxy]
  obtain ⟨A,ha,hA,hp⟩ := Split.select (turned h) h.pins (by rw [hh];exact h.rows) hx
    (Finset.card_pos.mpr hc) ht
  unfold primeLoss at hA
  rw [hh] at hA
  refine ⟨A,ha,hA,?_⟩
  intro M hm hn
  apply hp _ _ hn
  refine GrowPrime.module_iff.mpr ⟨hm.1,?_⟩
  intro v hv hv' a ha' b hb'
  rw [same G (hx (ha hv)) (hx (ha (hm.1 ha'))),same G (hx (ha hv)) (hx (ha (hm.1 hb')))]
  exact (GrowPrime.module_iff.mp hm).2 v hv hv' a ha' b hb'

end SixVertexEH.Net
end
end

-- Source NetMatch.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def Matching (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, G.Adj a x → G.Adj b y →
    ¬ G.Adj a y → ¬ G.Adj b x → (G.Adj a b ↔ G.Adj x y)

theorem petalCard [Fintype I] {f : I → Finset V} (h : Petals f Y) : Fintype.card I ≤ Y.card := by
  obtain ⟨_,E,_,he,hp⟩ := h
  choose g hg using fun i => (he i).2.1
  let u (i) : Y := ⟨g i,(he i).1 (hg i)⟩
  have hu : Function.Injective u := by
    intro i j he
    have h' : g i = g j := congrArg Subtype.val he
    by_contra hn
    exact Finset.disjoint_left.mp (hp hn) (hg i) (h'.symm ▸ hg j)
  simpa using Fintype.card_le_of_injective u hu

theorem fromPairs [Fintype I] {Q : SimpleGraph I} {f : I → Finset V}
    (hq : PrimeOn Q Finset.univ) (hn : 4 ≤ Fintype.card I)
    (hs : ∀ i, f i ⊆ Y) (he : Pairwise (fun i j => ¬ f i ⊆ f j))
    (h : ∀ x ∈ Y, ∀ y ∈ Y, ∀ i j, Flower.Diff f i x y → Flower.Diff f j y x →
      (Q.Adj i j ↔ G.Adj x y)) :
    Petals f Y ∨ Petals (fun i => Y \ f i) Y := by
  refine lem_7_3 Q Y f ⟨hq,hn,hs,he,?_⟩
  intro x hx y hy
  have hv {i x y} (hi : i ∈ supportOf f x \ supportOf f y) :
      Flower.Diff f i x y := by simpa [supportOf,Flower.Diff] using hi
  by_cases hp : G.Adj x y
  · exact .inl (fun _ hi _ hj => (h x hx y hy _ _ (hv hi) (hv hj)).mpr hp)
  exact .inr (fun _ hi _ hj => mt (h x hx y hy _ _ (hv hi) (hv hj)).mp hp)

theorem petalBound (h : Matching G X Y) (hp : PrimeOn G A) (ha : A ⊆ X)
    (hi : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ trace G a Y ⊆ trace G b Y) :
    A.card ≤ max 3 Y.card := by
  by_cases hn : 4 ≤ A.card
  swap
  · exact le_max_of_le_left (by omega)
  let f (i : A) := trace G i.val Y
  let Q := G.comap (fun i : A => i.val)
  have he : Finset.univ.image (fun i : A => i.val) = A := by ext;simp
  have hq : PrimeOn Q Finset.univ :=
    (GrowPrime.primeIndices _ Subtype.val_injective).mp (by rw [he];exact hp)
  have sub (i) : f i ⊆ Y := Count.traceSub ..
  have sep : Pairwise (fun i j => ¬ f i ⊆ f j) := fun i j hn =>
    hi _ i.property _ j.property (fun h => hn (Subtype.ext h))
  have hn' : 4 ≤ Fintype.card A := by simpa using hn
  have H : Petals f Y ∨ Petals (fun i => Y \ f i) Y := by
    apply fromPairs (G:=G) hq hn' sub sep
    intro x hx y hy i j hi hj
    simp only [Flower.Diff,f,trace,Finset.mem_filter,hx,hy,true_and] at hi hj
    exact h _ (ha i.property) _ (ha j.property) _ hx _ hy hi.1 hj.1 hi.2 hj.2
  apply le_max_of_le_right
  rw [← Fintype.card_coe]
  exact H.elim petalCard petalCard

def boundK (G : SimpleGraph V) (R P : Finset V) :=
  (P.card+1)*primeLoss G R P*max 3 P.card

def boundL (G : SimpleGraph V) (R P : Finset V) := (P.card+1)*homOn G R

theorem matchBound (h : TraceSetting G net R P e r) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hm : Matching G X Y) : (traces G X Y).card ≤ boundK G R P := by
  obtain ⟨W,hw,he,hi⟩ := LocalTest.representatives G X Y
  rw [← he,boundK,mul_assoc]
  apply bySize W G hy
  intro B hb hB
  rcases B.eq_empty_or_nonempty with hb'|hb'
  · simp [hb']
  obtain ⟨A,ha,hc,hp⟩ := prime h ((hb.trans hw).trans hx) hy
    (fun _ hu _ hv => hi (hb hu) (hb hv)) hb'
  have hs := ha.trans hb
  have hd : A.card ≤ max 3 Y.card := by
    apply petalBound hm hp (hs.trans hw)
    intro a ha' b hb' hn hsub
    exact hn (hi (hs ha') (hs hb') (Finset.eq_of_subset_of_card_le hsub
      (hB _ (ha ha') _ (ha hb')).ge))
  rw [mul_comm] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (hd.trans (max_le_max_left _ (Finset.card_le_card hy))))

end SixVertexEH.Net
namespace SixVertexEH
variable {V : Type}
/-- Lemma 11.2. A two-by-two matching forces the internal bits to agree.
The constant K uses the ambient numbers of pins and homogeneous rows. -/
theorem lem_11_2 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (e r : V) (X Y : Finset V)
    (hyp : TraceSetting G net R P e r ∧
      X ⊆ R ∧
      Y ⊆ P ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, G.Adj a x → G.Adj b y →
      ¬ G.Adj a y → ¬ G.Adj b x → (G.Adj a b ↔ G.Adj x y))) :
    (traces G X Y).card ≤ (P.card + 1) * primeLoss G R P * max 3 P.card := by
  exact Net.matchBound hyp.1 hyp.2.1 hyp.2.2.1 hyp.2.2.2

end SixVertexEH
end
end

-- Source Fibers.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

/-- Charge each element to one available label and bound the fibers. -/
theorem charge {J : Type} (S : Finset I) (B : Finset J) (r : J → I → Prop)
    (h : ∀ x ∈ S, ∃ j ∈ B, r j x)
    (hp : ∀ j ∈ B, ∀ T ⊆ S, (∀ x ∈ T, r j x) → T.card ≤ k) : S.card ≤ B.card*k := by
  let D (j) := S.filter (r j)
  have hs : S ⊆ B.biUnion D := by
    intro x hx
    obtain ⟨j,hj,he⟩ := h _ hx
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  exact Records.cover hs (fun j hj => hp _ hj _ (Finset.filter_subset ..)
    (fun _ hx => (Finset.mem_filter.mp hx).2))

theorem keys {J K : Type} {S : Finset I} {A : Finset J} {B : Finset K}
    (r : J → K → I → Prop) (h : ∀ x ∈ S, ∃ j ∈ A, ∃ k ∈ B, r j k x)
    (hp : ∀ j ∈ A, ∀ k ∈ B, ∀ T ⊆ S, (∀ x ∈ T, r j k x) → T.card ≤ n) :
    S.card ≤ A.card*B.card*n := by
  rw [← Finset.card_product]
  apply charge S (A ×ˢ B) (fun jk => r jk.1 jk.2)
  · intro x hx
    obtain ⟨j,hj,k,hk,hh⟩ := h _ hx
    exact ⟨(j,k),Finset.mem_product.mpr ⟨hj,hk⟩,hh⟩
  rintro ⟨j,k⟩ hjk
  exact hp j (Finset.mem_product.mp hjk).1 k (Finset.mem_product.mp hjk).2

theorem tracesSplit (G : SimpleGraph V) (X Y : Finset V) (f : I → V) (S : Finset I)
    (hf : ∀ i ∈ S, f i ∈ X) (hc : (traces G X Y).card ≤ k)
    (hp : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, ∀ y ∈ Y, G.Adj y (f i) ↔ G.Adj y (f j)) →
      T.card ≤ m) : S.card ≤ k*m := by
  apply classes S (fun i => trace G (f i) Y) (fun i hi => Finset.mem_image_of_mem _ (hf i hi)) hc
  intro T ht he
  exact hp T ht (fun _ hi _ hj _ hy => agree hy (he _ hi _ hj))

theorem traceEq {a b : V} (h : ∀ y ∈ Y, G.Adj y a ↔ G.Adj y b) :
    trace G a Y = trace G b Y := by
  ext p
  by_cases hp : p ∈ Y
  · rw [traceMember G hp,traceMember G hp];exact h p hp
  simp [trace,hp]

theorem mono (G : SimpleGraph V) (hx : X ⊆ A) (hy : Y ⊆ B) :
    (traces G X Y).card ≤ (traces G A B).card := by
  rw [subRow G X hy]
  exact Finset.card_image_le.trans (Finset.card_le_card (Finset.image_mono _ hx))

def Ranks (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ x ∈ Y, G.Adj x a ∧ ¬ G.Adj x b

theorem Ranks.sub (hi : Ranks G X Y) (ha : A ⊆ X) : Ranks G A Y :=
  fun _ hu _ hv => hi _ (ha hu) _ (ha hv)

theorem Ranks.inj (hi : Ranks G X Y) : Set.InjOn (fun a => trace G a Y) (X:Set V) := by
  intro a ha b hb he
  by_contra hn
  obtain ⟨x,hx,ha,hb⟩ := hi _ ha _ hb hn
  exact hb ((agree hx (G:=G) (a:=a) (b:=b) he).mp ha)

theorem byRank (G : SimpleGraph V) (X : Finset V) (hy : Y ⊆ P)
    (h : ∀ A ⊆ X, Ranks G A Y → A.card ≤ m) : (traces G X Y).card ≤ (P.card+1)*m := by
  obtain ⟨T,ht,he,hi⟩ := LocalTest.representatives G X Y
  rw [← he]
  apply bySize T G hy
  intro A ha he
  apply h _ (ha.trans ht)
  intro a h₁ b h₂ hn
  exact equalSize (he _ h₁ _ h₂) (fun hh => hn (hi (ha h₁) (ha h₂) hh))

theorem homogeneous (hx : X ⊆ R) (hy : Y ⊆ P) (bit : Prop)
    (ht : ∀ a ∈ X, ∀ b ∈ X, ∀ i ∈ Y, ∀ j ∈ Y,
      G.Adj i a → ¬ G.Adj i b → ¬ G.Adj j a → G.Adj j b → (G.Adj a b ↔ bit)) :
    (traces G X Y).card ≤ boundL G R P := by
  apply byRank G X hy
  intro T hs hi
  have step (a) (ha : a ∈ T) (b) (hb : b ∈ T) (hn : a ≠ b) : G.Adj a b ↔ bit := by
    obtain ⟨i,hi',hia,hib⟩ := hi _ ha _ hb hn
    obtain ⟨j,hj,hjb,hja⟩ := hi _ hb _ ha hn.symm
    exact ht _ (hs ha) _ (hs hb) _ hi' _ hj hia hib hja hjb
  apply LocalTest.homBound (hs.trans hx)
  by_cases hb : bit
  · exact .inl (fun _ hu _ hv hn => (step _ hu _ hv hn).mpr hb)
  exact .inr (fun _ hu _ hv hn => mt (step _ hu _ hv hn).mp hb)

end SixVertexEH.Net
end
end

-- Source TwinsNet.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def miss (G : SimpleGraph V) (Y : Finset V) (a : V) := Y.filter (fun x => ¬ G.Adj x a)

theorem omitted : x ∈ miss G Y a ↔ x ∈ Y ∧ ¬ G.Adj x a := Finset.mem_filter

def omitRows (G : SimpleGraph V) (X : Finset V) (x : V) := X.filter (fun v => ¬ G.Adj x v)
theorem missRow : a ∈ omitRows G X x ↔ a ∈ X ∧ ¬ G.Adj x a := Finset.mem_filter

structure Twins (G : SimpleGraph V) (R P X Y : Finset V) (s : V) : Prop where
  rows : X ⊆ R
  cols : Y ⊆ P
  full : Full G s X
  noneY : EmptyTo G s Y
  copy : ∀ a ∈ X, ∃ b ∈ R, EmptyTo G b X ∧ G.Adj s b ∧ ∀ y ∈ Y, G.Adj y a ↔ G.Adj y b

namespace Twins
theorem sub (h : Twins G R P X Y s) (ha : A ⊆ X) : Twins G R P A Y s where
  rows := ha.trans h.rows
  cols := h.cols
  full := fun _ hb => h.full _ (ha hb)
  noneY := h.noneY
  copy a hh := by
    obtain ⟨b,hb,hn,he,hp⟩ := h.copy _ (ha hh)
    exact ⟨b,hb,fun _ hv => hn _ (ha hv),he,hp⟩

theorem pins (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ Y) (hy : y ∈ Y)
    (h₁ : G.Adj x a) (h₂ : ¬ G.Adj x b) (h₃ : ¬ G.Adj y a) (h₄ : G.Adj y b) :
    ¬ G.Adj x y := by
  obtain ⟨v,hv,hn,_,he⟩ := l.copy _ hb
  intro had
  exact hn _ ha (opposite h (l.rows ha) hv (l.cols hx) (l.cols hy) h₁
    (mt (he _ hx).mpr h₂) h₃ ((he _ hy).mp h₄) had).symm

theorem nested (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (ha : a ∈ X) (hx : x ∈ Y) (hy : y ∈ Y) (hxy : G.Adj x y)
    (hxa : G.Adj x a) (hya : ¬ G.Adj y a) : omitRows G X x ⊂ omitRows G X y := by
  refine ⟨?_,fun hh => (missRow.mp (hh (missRow.mpr ⟨ha,hya⟩))).2 hxa⟩
  intro b hb
  obtain ⟨hb,hxb⟩ := missRow.mp hb
  exact missRow.mpr ⟨hb,fun hyb => l.pins h ha hb hx hy hxa hxb hya hyb hxy⟩

theorem noEdge (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hx : x ∈ Y) (hy : y ∈ Y)
    (h₁ : G.Adj x a) (h₂ : ¬ G.Adj x b) (h₃ : ¬ G.Adj y a) (h₄ : G.Adj y b)
    (hxc : ¬ G.Adj x c) (hyc : ¬ G.Adj y c) : ¬ G.Adj a b := by
  obtain ⟨v,_,hn,hv,he⟩ := l.copy _ hc
  intro hab
  exact h.free (Copy.toNet (l.full _ ha) (l.full _ hb) hv (l.noneY _ hx) (l.noneY _ hy)
    hab (fun h => hn _ ha h.symm) h₁.symm (fun h => h₃ h.symm)
    (fun h => hn _ hb h.symm) (fun h => h₂ h.symm) h₄.symm
    (fun h => hxc ((he _ hx).mpr h.symm)) (fun h => hyc ((he _ hy).mpr h.symm))
    (l.pins h ha hb hx hy h₁ h₂ h₃ h₄))

theorem projection (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (hc : c ∈ X) : (traces G X (miss G Y c)).card ≤ boundL G R P := by
  apply homogeneous l.rows ((show miss G Y c ⊆ Y from Finset.filter_subset ..).trans l.cols) False
  intro a ha b hb x hx y hy h₁ h₂ h₃ h₄
  exact iff_false_intro (l.noEdge h ha hb hc (omitted.mp hx).1 (omitted.mp hy).1
    h₁ h₂ h₃ h₄ (omitted.mp hx).2 (omitted.mp hy).2)
end Twins
end SixVertexEH.Net
end
end

-- Source OmitComp.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

theorem stable (hp : PrimeOn G X) (hs : A ⊆ X) (hn : ∃ a ∈ X, a ∉ A)
    (he : ∀ a ∈ X, a ∉ A → ∀ b ∈ A, ∀ c ∈ A, G.Adj b c → G.Adj a b → G.Adj a c) :
    G.IsIndepSet A := by
  intro b hb c hc hne had
  let M := A.filter fun u => ∀ a ∈ X, a ∉ A → (G.Adj a b ↔ G.Adj a u)
  have mb : b ∈ M := Finset.mem_filter.mpr ⟨hb,fun _ _ _ => Iff.rfl⟩
  have step (u) (hu : u ∈ A) (v) (hv : v ∈ A) (h : G.Adj u v)
      (a) (ha : a ∈ X) (hn : a ∉ A) : G.Adj a u ↔ G.Adj a v :=
    ⟨he _ ha hn _ hu _ hv h,he _ ha hn _ hv _ hu h.symm⟩
  have mc : c ∈ M := Finset.mem_filter.mpr ⟨hc,step _ hb _ hc had⟩
  have hm : M ⊆ A := Finset.filter_subset ..
  have mod : ModuleOn G X M := by
    refine GrowPrime.module_iff.mpr ⟨hm.trans hs,?_⟩
    intro z hz hz' u hu v hv
    by_cases hza : z ∈ A
    · have hh (t) (ht : t ∈ M) : ¬ G.Adj z t := fun het => hz' (Finset.mem_filter.mpr
        ⟨hza,fun _ ha hn => ((Finset.mem_filter.mp ht).2 _ ha hn).trans
          (step _ (hm ht) _ hza het.symm _ ha hn)⟩)
      exact iff_of_false (hh _ hu) (hh _ hv)
    exact ((Finset.mem_filter.mp hu).2 _ hz hza).symm.trans ((Finset.mem_filter.mp hv).2 _ hz hza)
  obtain ⟨a,ha,ha'⟩ := hn
  exact ha' (hm ((hp M mod (Finset.one_lt_card.mpr ⟨_,mb,_,mc,hne⟩)).ge ha))

def Smaller (G : SimpleGraph V) (X : Finset V) (y x : V) :=
  G.Adj x y ∧ (omitRows G X x).Nonempty ∧ omitRows G X x ⊂ omitRows G X y

theorem Twins.smallest (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (hp : PrimeOn G X) (hr : Ranks G X Y) (hy : y ∈ Y)
    (h₀ : ∃ a ∈ X, G.Adj y a) (hn : ∀ x ∈ Y, ¬ Smaller G X y x) :
    G.IsIndepSet (omitRows G X y) := by
  obtain ⟨u,hu,he⟩ := h₀
  apply stable hp (Finset.filter_subset ..) ⟨u,hu,fun hh => (missRow.mp hh).2 he⟩
  intro a ha ha' b hb v hv hbv hab
  obtain ⟨hb,hyb⟩ := missRow.mp hb
  obtain ⟨hv,hyv⟩ := missRow.mp hv
  have hya : G.Adj y a := by by_contra hh;exact ha' (missRow.mpr ⟨ha,hh⟩)
  obtain ⟨x,hx,hxb,hxv⟩ := hr _ hb _ hv hbv.ne
  have hxa : G.Adj x a := by
    by_contra hn
    exact l.noEdge h ha hb hv hy hx hya hyb hn hxb hyv hxv hab
  have hxy : ¬ G.Adj x y := fun had => hn _ hx
    ⟨had,⟨v,missRow.mpr ⟨hv,hxv⟩⟩,l.nested h hb hx hy had hxb hyb⟩
  obtain ⟨c,_,hc,_,heq⟩ := l.copy _ hb
  by_contra hav
  exact h.free (Copy.toNet hxa hxb ((heq _ hx).mp hxb) hxy hxv hab (fun h => hc _ ha h.symm)
    hya.symm hav (fun h => hc _ hb h.symm) (fun h => hyb h.symm) hbv
    (fun h => hyb ((heq _ hy).mpr h.symm)) (hc _ hv) hyv)

def LowAt (G : SimpleGraph V) (X Y : Finset V) (y a : V) : Prop :=
  ¬ G.Adj y a ∧ (∃ b ∈ X, G.Adj y b) ∧
    ∀ x ∈ Y, ¬ G.Adj x a → (omitRows G X y).card ≤ (omitRows G X x).card

theorem chooseLow (hr : Ranks G X Y) (hn : 4 ≤ X.card) (ha : a ∈ X) :
    ∃ y ∈ Y, LowAt G X Y y a := by
  obtain ⟨b,hb,hba,_⟩ := GrowPrime.other hn a a
  obtain ⟨x,hx,hxb,hxa⟩ := hr _ hb _ ha hba
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image (miss G Y a) (fun t => (omitRows G X t).card)
    ⟨x,omitted.mpr ⟨hx,hxa⟩⟩
  refine ⟨y,(omitted.mp hy).1,(omitted.mp hy).2,?_,
    fun _ ht hh => hm _ (omitted.mpr ⟨ht,hh⟩)⟩
  by_contra! hh
  have he : omitRows G X x ⊂ omitRows G X y :=
    ⟨fun v hv => missRow.mpr ⟨(missRow.mp hv).1,hh _ (missRow.mp hv).1⟩,
      fun he => (missRow.mp (he (missRow.mpr ⟨hb,hh b hb⟩))).2 hxb⟩
  exact (Finset.card_lt_card he).not_ge (hm x (omitted.mpr ⟨hx,hxa⟩))

end SixVertexEH.Net
end
end

-- Source OffPair.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def remote (G : SimpleGraph V) (Y : Finset V) (x y : V) :=
  Y.filter (fun p => ¬ G.Adj x p ∧ ¬ G.Adj y p)

theorem remoteMem : p ∈ remote G Y x y ↔ p ∈ Y ∧ ¬ G.Adj x p ∧ ¬ G.Adj y p :=
  Finset.mem_filter

theorem adjacentTest (h : TraceSetting G net R P e r) (ha : A ⊆ R) (hy : Y ⊆ P)
    (hxy : G.Adj x y) (hx : Full G x A) (hn : EmptyTo G y A)
    (h₀ : EmptyTo G x Y) (h₁ : EmptyTo G y Y) : Matching G A Y := by
  intro a haa b hbb i hi j hj hai hbj haj hbi
  refine ⟨?_,opposite h (ha haa) (ha hbb) (hy hi) (hy hj)
    hai.symm (fun h => hbi h.symm) (fun h => haj h.symm) hbj.symm⟩
  intro hab
  by_contra hij
  exact h.free (Copy.toNet (hx _ haa) (hx _ hbb) hxy (h₀ _ hi) (h₀ _ hj)
    hab (fun h => hn _ haa h.symm) hai haj (fun h => hn _ hbb h.symm) hbi hbj
    (h₁ _ hi) (h₁ _ hj) hij)

theorem minFull (hl : ∀ a ∈ A, LowAt G X Y y a) (hx : x ∈ Y)
    (hs : Smaller G X y x) : Full G x A := by
  intro a ha
  by_contra hn
  exact (Finset.card_lt_card hs.2.2).not_ge ((hl a ha).2.2 x hx hn)

theorem Twins.dist (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (ha : A ⊆ X) (hy : y ∈ Y) (hl : ∀ a ∈ A, LowAt G X Y y a)
    (hx : x ∈ Y) (hs : Smaller G X y x) (hw : c ∈ omitRows G X x)
    (h₁ : a ∈ A) (h₂ : b ∈ A) (hp : p ∈ Y) (hpa : G.Adj p a) (hpb : ¬ G.Adj p b) :
    p ∈ miss G Y c ∨ p ∈ remote G Y x y := by
  have hn : ¬ G.Adj y p := by
    intro he
    have hm := l.nested h (ha h₁) hp hy he.symm hpa (hl _ h₁).1
    exact (Finset.card_lt_card hm).not_ge ((hl _ h₂).2.2 p hp hpb)
  by_cases he : G.Adj x p
  · have hm := l.nested h (ha h₂) hx hp he (minFull hl hx hs _ h₂) hpb
    exact .inl (omitted.mpr ⟨hp,(missRow.mp (hm.1 hw)).2⟩)
  exact .inr (remoteMem.mpr ⟨hp,he,hn⟩)

theorem Twins.lowRows (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (hr : Ranks G X Y) (ha : A ⊆ X) (hy : y ∈ Y) (hl : ∀ a ∈ A, LowAt G X Y y a)
    (hx : x ∈ Y) (hs : Smaller G X y x) : A.card ≤ boundL G R P * boundK G R P := by
  obtain ⟨c,hc⟩ := hs.2.1
  have hy' : remote G Y x y ⊆ P := (Finset.filter_subset _ _).trans l.cols
  have hm := adjacentTest h (ha.trans l.rows) hy' hs.1 (minFull hl hx hs)
    (fun _ hu => (hl _ hu).1) (fun _ hv => (remoteMem.mp hv).2.1) (fun _ hv => (remoteMem.mp hv).2.2)
  apply tracesSplit G X _ id A (fun _ hu => ha hu) (l.projection h (missRow.mp hc).1)
  intro T ht he
  refine le_trans ?_ (matchBound h (ha.trans l.rows) hy' hm)
  have hi : Set.InjOn (fun v => trace G v (remote G Y x y)) (T:Set V) := by
    intro u hu v hv he'
    by_contra hn
    obtain ⟨p,hp,hpu,hpv⟩ := hr _ (ha (ht hu)) _ (ha (ht hv)) hn
    apply hpv
    rcases l.dist h ha hy hl hx hs hc (ht hu) (ht hv) hp hpu hpv with h₁|h₂
    · exact (he _ hu _ hv _ h₁).mp hpu
    exact (agree h₂ (G:=G) (a:=u) (b:=v) he').mp hpu
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_le_card (Finset.image_mono _ ht)

end SixVertexEH.Net
end
end

-- Source AntiCount.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

theorem pinBound (G : SimpleGraph V) (R P : Finset V) : P.card+1 ≤ base G R P := by
  unfold base
  omega

theorem lBound (h : TraceSetting G net R P e r) : boundL G R P ≤ base G R P ^ 2 := by
  rw [sq];exact Nat.mul_le_mul (pinBound ..) (small h).2.2

theorem kBound (h : TraceSetting G net R P e r) : boundK G R P ≤ base G R P ^ 7 := by
  obtain ⟨hu,hp,_⟩ := small h
  exact (Nat.mul_le_mul (Nat.mul_le_mul (pinBound ..) (lossBound h))
    (max_le (by omega : 3 ≤ base G R P) hp)).trans_eq (by ring)

theorem Twins.primeBound (h : TraceSetting G net R P e r) (l : Twins G R P X Y s)
    (hp : PrimeOn G X) (hr : Ranks G X Y) : X.card ≤ base G R P ^ 10 := by
  let b := base G R P
  obtain ⟨hu,hp',hh⟩ := small h
  have hb : 1 ≤ b := (show 1 ≤ 4 by decide).trans hu
  by_cases hn : 4 ≤ X.card
  swap
  · exact (le_trans (by omega : X.card ≤ 4) hu).trans (by
      simpa using Nat.pow_le_pow_right hb (show 1 ≤ 10 by decide))
  have hY : Y.card ≤ b := (Finset.card_le_card l.cols).trans hp'
  suffices h₀ : X.card ≤ Y.card*b^9 from h₀.trans ((Nat.mul_le_mul_right _ hY).trans_eq (by
    change b*b^9 = b^10;ring))
  apply charge X Y (LowAt G X Y) (fun _ ha => chooseLow hr hn ha)
  intro y hy A ha hl
  by_cases hs : ∃ x ∈ Y, Smaller G X y x
  · obtain ⟨x,hx,hs⟩ := hs
    exact (l.lowRows h hr ha hy hl hx hs).trans
      ((Nat.mul_le_mul (lBound h) (kBound h)).trans_eq (by unfold b;ring))
  push Not at hs
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨a,ha'⟩ := he
  have hi := l.smallest h hp hr hy (hl _ ha').2.1 hs
  have hd : A ⊆ omitRows G X y := fun v hv => missRow.mpr ⟨ha hv,(hl _ hv).1⟩
  have hu' := LocalTest.homBound (ha.trans l.rows) (.inr
    (fun _ hv _ hw hn => hi (hd hv) (hd hw) hn))
  exact (hu'.trans hh).trans (by simpa using Nat.pow_le_pow_right hb (show 1 ≤ 9 by decide))

theorem Twins.bound (h : TraceSetting G net R P e r) (l : Twins G R P X Y s) :
    (traces G X Y).card ≤ base G R P ^ 16 := by
  let b := base G R P
  suffices hh : (traces G X Y).card ≤ (P.card+1)*(b^10*b^5) from
    hh.trans ((Nat.mul_le_mul_right _ (pinBound ..)).trans_eq (by unfold b;ring))
  apply byRank G X l.cols
  intro A hs hr
  rcases A.eq_empty_or_nonempty with he|ha
  · simp [he]
  obtain ⟨T,ht,hc,hp⟩ := prime h (hs.trans l.rows) l.cols hr.inj ha
  exact hc.trans (Nat.mul_le_mul ((l.sub (ht.trans hs)).primeBound h hp (hr.sub ht)) (lossBound h))

end SixVertexEH.Net
end
end

-- Source Parity.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

structure Spokes (G : SimpleGraph V) (a b c p q t : V) : Prop where
  pa : G.Adj p a
  pb : ¬ G.Adj p b
  pc : ¬ G.Adj p c
  qa : ¬ G.Adj q a
  qb : G.Adj q b
  qc : ¬ G.Adj q c
  ta : ¬ G.Adj t a
  tb : ¬ G.Adj t b
  tc : G.Adj t c
  pq : ¬ G.Adj p q
  pt : ¬ G.Adj p t
  qt : ¬ G.Adj q t

theorem noTriangle (h : Avoids G net) (l : Spokes G a b c p q t)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  h (Copy.toNet hab hac l.pa.symm (fun h => l.qa h.symm) (fun h => l.ta h.symm)
    hbc (fun h => l.pb h.symm) l.qb.symm (fun h => l.tb h.symm)
    (fun h => l.pc h.symm) (fun h => l.qc h.symm) l.tc.symm l.pq l.pt l.qt)

theorem parity (h : Avoids G net) (l : Spokes G a b c p q t)
    (ha : G.Adj s a) (hb : G.Adj s b) (hc : G.Adj s c)
    (hp : ¬ G.Adj s p) (hq : ¬ G.Adj s q) (ht : ¬ G.Adj s t) :
    ¬ G.Adj a b ↔ (G.Adj a c ↔ G.Adj b c) := by
  constructor
  · intro hn
    constructor
    · intro hac
      by_contra hbc
      exact h (Copy.toNet ha hc hb hp ht hac hn l.pa.symm (fun h => l.ta h.symm)
        (fun h => hbc h.symm) (fun h => l.pc h.symm) l.tc.symm
        (fun h => l.pb h.symm) (fun h => l.tb h.symm) l.pt)
    intro hbc
    by_contra hac
    exact h (Copy.toNet hb hc ha hq ht hbc (fun h => hn h.symm) l.qb.symm
      (fun h => l.tb h.symm) (fun h => hac h.symm) (fun h => l.qc h.symm) l.tc.symm
      (fun h => l.qa h.symm) (fun h => l.ta h.symm) l.qt)
  intro he hab
  by_cases hac : G.Adj a c
  · exact noTriangle h l hab hac (he.mp hac)
  exact h (Copy.toNet ha hb hc hp hq hab hac l.pa.symm (fun h => l.qa h.symm)
    (mt he.mpr hac) (fun h => l.pb h.symm) l.qb.symm
    (fun h => l.pc h.symm) (fun h => l.qc h.symm) l.pq)

structure Pencil (G : SimpleGraph V) (D : Finset V) (s p q t : V) : Prop where
  indep : Anticomplete G D D
  sm : s ∈ D
  pm : p ∈ D
  qm : q ∈ D
  tm : t ∈ D
  sp : s ≠ p
  sq : s ≠ q
  st : s ≠ t
  pq : p ≠ q
  pt : p ≠ t
  qt : q ≠ t

def UnitRow (G : SimpleGraph V) (R D : Finset V) (s p a : V) :=
  a ∈ R ∧ G.Adj s a ∧ G.Adj p a ∧ ∀ x ∈ D, x ≠ s → x ≠ p → ¬ G.Adj x a

theorem unitRow (hf : FreePins G R Y D F) (hs : s ∈ D) (hp : p ∈ D) {f : Finset V} (ht : f ∈ F) :
    ∃ a, UnitRow G R D s p a ∧ trace G a Y = f := by
  obtain ⟨a,ha,he,hd⟩ := hf f ht {s,p} (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hp))
  have h (x) (hx : x ∈ D) : G.Adj x a ↔ x = s ∨ x = p := by
    rw [← traceMember G hx,hd];simp
  exact ⟨a,⟨ha,(h _ hs).mpr (.inl rfl),(h _ hp).mpr (.inr rfl),fun x hx hn hn' =>
    mt (h x hx).mp (not_or.mpr ⟨hn,hn'⟩)⟩,he⟩

theorem Pencil.spokes (l : Pencil G D s p q t)
    (ha : UnitRow G R D s p a) (hb : UnitRow G R D s q b) (hc : UnitRow G R D s t c) :
    Spokes G a b c p q t :=
  ⟨ha.2.2.1,hb.2.2.2 _ l.pm l.sp.symm l.pq,hc.2.2.2 _ l.pm l.sp.symm l.pt,
    ha.2.2.2 _ l.qm l.sq.symm l.pq.symm,hb.2.2.1,hc.2.2.2 _ l.qm l.sq.symm l.qt,
    ha.2.2.2 _ l.tm l.st.symm l.pt.symm,hb.2.2.2 _ l.tm l.st.symm l.qt.symm,hc.2.2.1,
    l.indep _ l.pm _ l.qm,l.indep _ l.pm _ l.tm,l.indep _ l.qm _ l.tm⟩

theorem Pencil.labels (l : Pencil G D s p q t) (h : Avoids G net)
    (ha : UnitRow G R D s p a) (hb : UnitRow G R D s q b) (hc : UnitRow G R D s t c) :
    ¬ G.Adj a b ↔ (G.Adj a c ↔ G.Adj b c) :=
  parity h (l.spokes ha hb hc) ha.2.1 hb.2.1 hc.2.1 (l.indep _ l.sm _ l.pm)
    (l.indep _ l.sm _ l.qm) (l.indep _ l.sm _ l.tm)

end SixVertexEH.Net
end
end

-- Source UnitList.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def Mutual (G : SimpleGraph V) (D Y : Finset V) :=
  CompleteTo G D Y ∨ Anticomplete G D Y

theorem Pencil.listBound (l : Pencil G D s p q t) (h : TraceSetting G net R P e r)
    (hd : D ⊆ P) (hy : Y ⊆ P) (hm : Mutual G D Y)
    (hf : ∀ f ∈ F, ∃ a b, UnitRow G R D s p a ∧ UnitRow G R D s q b ∧
      trace G a Y = f ∧ trace G b Y = f ∧ ¬ G.Adj a b) (hc : UnitRow G R D s t c) :
    F.card ≤ 2 * base G R P ^ 16 := by
  choose a b ha hb he he' hn using fun f : F => hf f.val f.property
  rw [← Fintype.card_coe,← Finset.card_univ]
  apply classes (T:=Finset.univ) _ (fun i => decide (G.Adj (a i) c)) (fun _ _ => Finset.mem_univ _) (by simp)
  intro S _ hs
  have hac (i) (hi : i ∈ S) (j) (hj : j ∈ S) : ¬ G.Adj (a i) (b j) := by
    have ht : G.Adj (a i) c ↔ G.Adj (a j) c := by simpa using hs _ hi _ hj
    exact (l.labels h.free (ha i) (hb j) hc).mpr
      (ht.trans ((l.labels h.free (ha j) (hb j) hc).mp (hn j)))
  have hx : S.image a ⊆ R := by
    intro u hu;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu;exact (ha i).1
  rcases hm with hm|hm
  · have same (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i.val ⊆ j.val := by
      intro x hxm
      have hxa : x ∈ trace G (a i) Y := (he i).symm ▸ hxm
      have hxy := Count.traceSub G _ _ hxa
      rw [← he' j,traceMember G hxy]
      by_contra hxb
      exact hac _ hi _ hj (opposite h (ha i).1 (hb j).1 (hy hxy) (hd l.qm)
        ((traceMember G hxy _).mp hxa) hxb ((ha i).2.2.2 _ l.qm l.sq.symm l.pq.symm)
        (hb j).2.2.1 (hm _ l.qm _ hxy).symm)
    have h₁ : S.card ≤ 1 := Finset.card_le_one.mpr fun _ hi _ hj =>
      Subtype.ext (Finset.Subset.antisymm (same _ hi _ hj) (same _ hj _ hi))
    exact h₁.trans (one_le_pow₀ (by unfold base;omega))
  have hl : Twins G R P (S.image a) Y s := by
    refine ⟨hx,hy,?_,hm _ l.sm,?_⟩
    · intro u hu;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu;exact (ha i).2.1
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨b i,(hb i).1,?_,(hb i).2.1,fun _ hy =>
      agree hy ((he i).trans (he' i).symm)⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact fun h => hac _ hj _ hi h.symm
  refine le_trans ?_ (hl.bound h)
  rw [← Finset.card_image_of_injective _ (Subtype.val_injective (p:=fun x => x ∈ F))]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨a i,Finset.mem_image_of_mem _ hi,he i⟩

end SixVertexEH.Net
end
end

-- Source IndFree.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def missingEdge (G : SimpleGraph V) (R D Y : Finset V) (s p q : V) (f : Finset V) :=
  ∃ a b, UnitRow G R D s p a ∧ UnitRow G R D s q b ∧ trace G a Y = f ∧ trace G b Y = f ∧ ¬ G.Adj a b

theorem Pencil.swap (l : Pencil G D s p q t) : Pencil G D s p t q :=
  ⟨l.indep,l.sm,l.pm,l.tm,l.qm,l.sp,l.st,l.sq,l.pt,l.pq,l.qt.symm⟩

theorem Pencil.rotate (l : Pencil G D s p q t) : Pencil G D s q t p :=
  ⟨l.indep,l.sm,l.qm,l.tm,l.pm,l.sq,l.st,l.sp,l.qt,l.pq.symm,l.pt.symm⟩

theorem independent (h : TraceSetting G net R P e r) (hd : D ⊆ P) (hy : Y ⊆ P)
    (l : Pencil G D s p q t) (hm : Mutual G D Y) (hf : FreePins G R Y D F) :
    F.card ≤ base G R P ^ 18 := by
  let L (p q : V) := F.filter (missingEdge G R D Y s p q)
  rcases F.eq_empty_or_nonempty with he|h₀
  · simp [he]
  obtain ⟨f₀,hf₀⟩ := h₀
  have bound (i j k) (l : Pencil G D s i j k) : (L i j).card ≤ 2 * base G R P^16 := by
    obtain ⟨c,hc,_⟩ := unitRow hf l.sm l.tm hf₀
    exact l.listBound h hd hy hm (fun _ hu => (Finset.mem_filter.mp hu).2) hc
  have hs : F ⊆ L p q ∪ (L p t ∪ L q t) := by
    intro f hF
    obtain ⟨a,ha,h₁⟩ := unitRow hf l.sm l.pm hF
    obtain ⟨b,hb,h₂⟩ := unitRow hf l.sm l.qm hF
    obtain ⟨c,hc,h₃⟩ := unitRow hf l.sm l.tm hF
    by_cases hab : G.Adj a b
    swap
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hF,a,b,ha,hb,h₁,h₂,hab⟩)
    apply Finset.mem_union_right
    by_cases hac : G.Adj a c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hF,b,c,hb,hc,h₂,h₃,noTriangle h.free (l.spokes ha hb hc) hab hac⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hF,a,c,ha,hc,h₁,h₃,hac⟩)
  have hh := (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (bound _ _ _ l) ((Finset.card_union_le ..).trans
      (Nat.add_le_add (bound _ _ _ l.swap) (bound _ _ _ l.rotate)))))
  refine hh.trans ?_
  have h₄ : 6 ≤ (base G R P)^2 :=
    (by decide : 6 ≤ 4^2).trans (Nat.pow_le_pow_left (small h).1 2)
  calc
    _ = 6*base G R P^16 := by ring
    _ ≤ (base G R P)^2 * base G R P^16 := Nat.mul_le_mul_right _ h₄
    _ = _ := by ring

end SixVertexEH.Net
end
end

-- Source Triangle.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Net
open Rows
variable {I V : Type} {G : SimpleGraph V} {R P X Y Z D A B : Finset V} {F : Finset (Finset V)}
  {e r a b c d p q x y z s t : V} {m k n : ℕ}

def NoThree (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ p ∈ Y, ∀ q ∈ Y, ∀ t ∈ Y, ¬ Spokes G a b c p q t

theorem NoThree.sub (h : NoThree G X Y) (ha : A ⊆ X) (hb : B ⊆ Y) : NoThree G A B :=
  fun _ hu _ hv _ hw _ hi _ hj _ hk => h _ (ha hu) _ (ha hv) _ (ha hw) _ (hb hi) _ (hb hj) _ (hb hk)

def Mates (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ p ∈ Y, ∀ q ∈ Y,
    G.Adj p a → ¬ G.Adj p b → ¬ G.Adj q a → G.Adj q b → G.Adj p q

theorem Mates.small (hm : Mates G X Y) (h : TraceSetting G net R P e r)
    (hx : X ⊆ R) (hy : Y ⊆ P) : (traces G X Y).card ≤ boundL G R P := by
  apply homogeneous hx hy True
  intro a ha b hb i hi j hj h₁ h₂ h₃ h₄
  exact iff_true_intro (opposite h (hx ha) (hx hb) (hy hi) (hy hj) h₁ h₂ h₃ h₄
    (hm _ ha _ hb _ hi _ hj h₁ h₂ h₃ h₄))

/-- Each column in Z is missed by a, while t sees a and misses all the
rows in B. The excluded triple forces opposite columns of Z to be adjacent. -/
theorem NoThree.fromOne (h : NoThree G X Y) (ha : a ∈ X) (hb : B ⊆ X)
    (ht : t ∈ Y) (ht' : G.Adj t a) (hnt : EmptyTo G t B)
    (hz : Z ⊆ Y) (hz' : EmptyTo G t Z) (hm : ∀ x ∈ Z, ¬ G.Adj x a) : Mates G B Z := by
  intro b hb' c hc' p hp q hq hpb hpc hqb hqc
  by_contra hpq
  exact h _ (hb hb') _ (hb hc') _ ha _ (hz hp) _ (hz hq) _ ht
    ⟨hpb,hpc,hm _ hp,hqb,hqc,hm _ hq,hnt _ hb',hnt _ hc',ht',hpq,
      fun h => hz' _ hp h.symm,fun h => hz' _ hq h.symm⟩

def sectionRows (G : SimpleGraph V) (R Y D : Finset V) (F : Finset (Finset V)) (p : V) :=
  (FreePins.slice G R D {p}).filter fun a => trace G a Y ∈ F

theorem sectionSub : sectionRows G R Y D F p ⊆ R :=
  fun _ ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1

theorem sectionBit (ha : a ∈ sectionRows G R Y D F p) (hx : x ∈ D) :
    G.Adj x a ↔ x = p := by
  rw [FreePins.sliceBit (Finset.mem_filter.mp ha).1 hx,Finset.mem_singleton]

theorem allRows (h : FreePins G R Y D F) (hp : p ∈ D) :
    F ⊆ traces G (sectionRows G R Y D F p) Y := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (h.slices (Finset.singleton_subset_iff.mpr hp) hf)
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hf⟩)

theorem crossEdge (h : TraceSetting G net R P e r) (hd : D ⊆ P)
    (hp : p ∈ D) (hq : q ∈ D) (hpq : G.Adj p q)
    (ha : a ∈ sectionRows G R Y D F p) (hb : b ∈ sectionRows G R Y D F q) : G.Adj a b :=
  opposite h (sectionSub ha) (sectionSub hb) (hd hp) (hd hq)
    ((sectionBit ha hp).mpr rfl) (mt (sectionBit hb hp).mp hpq.ne)
    (mt (sectionBit ha hq).mp hpq.ne.symm) ((sectionBit hb hq).mpr rfl) hpq

theorem triple (h : TraceSetting G net R P e r) (hd : D ⊆ P)
    (hp : p ∈ D) (hq : q ∈ D) (ht : t ∈ D)
    (hpq : G.Adj p q) (hpt : G.Adj p t) (hqt : G.Adj q t) (hf : FreePins G R Y D F) :
    NoThree G (sectionRows G R Y D F p) Y := by
  intro a ha b hb c hc i hi j hj k hk hs
  obtain ⟨b',hb',he⟩ := Finset.mem_image.mp (allRows hf hq (Finset.mem_filter.mp hb).2)
  obtain ⟨c',hc',he'⟩ := Finset.mem_image.mp (allRows hf ht (Finset.mem_filter.mp hc).2)
  apply noTriangle h.free (a:=a) (b:=b') (c:=c') (p:=i) (q:=j) (t:=k) _
    (crossEdge h hd hp hq hpq ha hb') (crossEdge h hd hp ht hpt ha hc')
    (crossEdge h hd hq ht hqt hb' hc')
  exact ⟨hs.pa,mt (agree hi he).mp hs.pb,mt (agree hi he').mp hs.pc,
    hs.qa,(agree hj he).mpr hs.qb,mt (agree hj he').mp hs.qc,hs.ta,mt (agree hk he).mp hs.tb,
    (agree hk he').mpr hs.tc,hs.pq,hs.pt,hs.qt⟩

end SixVertexEH.Net
end
end
