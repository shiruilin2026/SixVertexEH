import Proof05

-- Source Copies.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Copy
variable {V : Type} {G : SimpleGraph V} {a b c d e f : V}

theorem toGraphE 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : ¬ G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (graphE ↪g G) := by
  unfold graphE
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_false haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_true hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toBird 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : ¬ G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (bird ↪g G) := by
  unfold bird
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_false haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_true hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_true hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toSixPath 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : ¬ G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : G.Adj e f) :
    Nonempty (sixPath ↪g G) := by
  unfold sixPath
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_false haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_true hef (by decide)

theorem toSquareLeaves 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : G.Adj a d)
    (hae : G.Adj a e)
    (haf : ¬ G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : ¬ G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (squareLeaves ↪g G) := by
  unfold squareLeaves
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_true had (by decide)
  · exact iff_of_true hae (by decide)
  · exact iff_of_false haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_true hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_false hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toPentagonLeaf 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : G.Adj a e)
    (haf : G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (pentagonLeaf ↪g G) := by
  unfold pentagonLeaf
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_true hae (by decide)
  · exact iff_of_true haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toHouseLeaf 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : G.Adj a e)
    (haf : G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (houseLeaf ↪g G) := by
  unfold houseLeaf
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_true hae (by decide)
  · exact iff_of_true haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_true hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toGraphF 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : G.Adj d e)
    (hdf : G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (graphF ↪g G) := by
  unfold graphF
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_false had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_true haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_true hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_true hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toNet 
    (hab : G.Adj a b)
    (hac : G.Adj a c)
    (had : G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : ¬ G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : ¬ G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : G.Adj c f)
    (hde : ¬ G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : ¬ G.Adj e f) :
    Nonempty (net ↪g G) := by
  unfold net
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_true hac (by decide)
  · exact iff_of_true had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_false haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_true hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_false hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_true hcf (by decide)
  · exact iff_of_false hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_false hef (by decide)

theorem toDomino 
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (had : G.Adj a d)
    (hae : ¬ G.Adj a e)
    (haf : G.Adj a f)
    (hbc : G.Adj b c)
    (hbd : ¬ G.Adj b d)
    (hbe : ¬ G.Adj b e)
    (hbf : ¬ G.Adj b f)
    (hcd : G.Adj c d)
    (hce : ¬ G.Adj c e)
    (hcf : ¬ G.Adj c f)
    (hde : G.Adj d e)
    (hdf : ¬ G.Adj d f)
    (hef : G.Adj e f) :
    Nonempty (domino ↪g G) := by
  unfold domino
  apply sixRows (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
  · decide +kernel
  · exact iff_of_true hab (by decide)
  · exact iff_of_false hac (by decide)
  · exact iff_of_true had (by decide)
  · exact iff_of_false hae (by decide)
  · exact iff_of_true haf (by decide)
  · exact iff_of_true hbc (by decide)
  · exact iff_of_false hbd (by decide)
  · exact iff_of_false hbe (by decide)
  · exact iff_of_false hbf (by decide)
  · exact iff_of_true hcd (by decide)
  · exact iff_of_false hce (by decide)
  · exact iff_of_false hcf (by decide)
  · exact iff_of_true hde (by decide)
  · exact iff_of_false hdf (by decide)
  · exact iff_of_true hef (by decide)

end SixVertexEH.Copy
end
end

-- Source TraceTools.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}
/-- Standing hypotheses of the trace problems in Sections 6–8 and 11. -/
structure TraceSetting (G : SimpleGraph V) (H : SimpleGraph U)
    (R P : Finset V) (e r : V) : Prop where
  free : Avoids G H
  marker : Marker G R P e r
  pins : 1 ≤ P.card
  rows : 1 ≤ homOn G R

/-- The size loss B in Section 7, also used as Bₕ in Section 11. -/
def primeLoss (G : SimpleGraph V) (R P : Finset V) : ℕ :=
  (4 * homOn G R + 2) * P.card * homOn G R ^ 2


namespace Rows
variable {G : SimpleGraph V} {H : SimpleGraph U} {F : SimpleGraph W}
  {R P X : Finset V} {e r u v : V}

theorem homMono (G : SimpleGraph V) (hs : X ⊆ R) : homOn G X ≤ homOn G R := by
  let i : subgraphOn G X ↪g subgraphOn G R :=
    ⟨⟨fun v => ⟨v.val,hs v.property⟩,fun a b he => Subtype.ext
      (congrArg (fun v : R => v.val) he)⟩,by intro a b;rfl⟩
  exact Reduction.homNum_le_embedding i

theorem polyBound {t : ℕ} (h : Reduction.Poly F t) (hs : X ⊆ R)
    (hn : ∀ f : F ↪g G, (∀ i, f i ∈ X) → False) : X.card ≤ homOn G R ^ t := by
  let i : subgraphOn G X ↪g G := ⟨⟨Subtype.val,Subtype.val_injective⟩,by intro a b;rfl⟩
  have hf : Avoids (subgraphOn G X) F := fun ⟨f⟩ => hn (i.comp f) (fun u => (f u).property)
  have hX := h (subgraphOn G X) hf
  rw [Fintype.card_coe] at hX
  exact hX.trans (Nat.pow_le_pow_left (homMono G hs) t)

theorem homPos (G : SimpleGraph V) (hx : R.Nonempty) : 1 ≤ homOn G R := by
  have : Nonempty R := hx.to_subtype
  exact le_max_of_le_right (Nat.pos_of_ne_zero (subgraphOn G R).cliqueNum_ne_zero_of_finite)

theorem distinguish (h : trace G u P ≠ trace G v P) :
    ∃ p ∈ P, (G.Adj p u ∧ ¬ G.Adj p v) ∨ (G.Adj p v ∧ ¬ G.Adj p u) := by
  by_contra! hn
  apply h
  ext p
  simp only [trace,Finset.mem_filter]
  refine and_congr_right (fun hp => ?_)
  obtain ⟨ha,hb⟩ := hn p hp
  exact ⟨fun h => (ha h.symm).symm,fun h => (hb h.symm).symm⟩

theorem pure (hF : EH F) (a b : W) (hab : a ≠ b)
    (h : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), Avoids G H →
      ∀ R P e r, Marker G R P e r → ∀ f : F ↪g G, (∀ i, f i ∈ R) →
        trace G (f a) P = trace G (f b) P) :
    ∃ D : ℝ, TraceCondition H D := by
  obtain ⟨t,ht,hp⟩ := Reduction.polyOfEH hF
  refine ⟨t,by exact_mod_cast (show 1 ≤ t from ht),?_⟩
  intro n G hf R P e r hm
  obtain ⟨X,hX,he,hi⟩ := LocalTest.representatives G R P
  have hc := polyBound hp (G:=G) hX (fun f hu =>
    hab (f.injective (hi (hu a) (hu b) (h _ G hf R P e r hm f (fun i => hX (hu i))))))
  rw [he] at hc
  rw [Real.rpow_natCast]
  have h₁ : sz (traces G R P) ≤ (homOn G R:ℝ)^t := by unfold sz;exact_mod_cast hc
  exact h₁.trans (pow_le_pow_left₀ (by positivity) (by linarith [Count.nn P]) _)

theorem deletion {H : SimpleGraph (Fin 6)} (a p q : Fin 6)
    (hl : ∀ u, H.Adj a u ↔ u = p) (hq : H.Adj p q) (hqa : q ≠ a) :
    ∃ (F : SimpleGraph {u : Fin 6 // u ≠ a}) (v : {u : Fin 6 // u ≠ a}),
      EH F ∧ (∃ w, F.Adj v w) ∧ AddsLeaf F H v := by
  let T := {u : Fin 6 // u ≠ a}
  let F : SimpleGraph T := H.induce {u | u ≠ a}
  let v : T := ⟨p,((hl p).mpr rfl).ne.symm⟩
  have : Nonempty T := ⟨v⟩
  have hc : Fintype.card T ≤ 5 := by
    unfold T
    rw [Fintype.card_subtype_compl (fun u => u = a),Fintype.card_subtype_eq,Fintype.card_fin]
  let i : F ↪g H := ⟨⟨Subtype.val,Subtype.val_injective⟩,by intro x y;rfl⟩
  refine ⟨F,v,thm_2_3 F hc,⟨⟨q,hqa⟩,hq⟩,i,a,?_,?_,?_⟩
  · rintro ⟨x,hx⟩;exact x.property hx
  · intro x
    by_cases h : x = a
    · exact .inl h
    · exact .inr ⟨⟨x,h⟩,rfl⟩
  · intro u
    exact (hl u.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem applyLeaf {H : SimpleGraph (Fin 6)} [Fintype W] [Nonempty W] {c : ℝ} (a p q : Fin 6)
    (hl : ∀ u, H.Adj a u ↔ u = p) (hq : H.Adj p q) (hqa : q ≠ a)
    (ht : ∃ D : ℝ, TraceCondition H D) (hF : EH F) (hm : MixingCondition H F c) : EH H := by
  obtain ⟨D,hD⟩ := ht
  obtain ⟨K,v,hk,hv,ha⟩ := deletion a p q hl hq hqa
  exact thm_4_1 K H v D c F ⟨hk,hv,ha,hF,hD,hm⟩

end Rows
end SixVertexEH
end
end

-- Source PairTests.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type} {G : SimpleGraph V} {R P : Finset V} {p e r a b c x y : V}

namespace Tree

def test := edgeGraph 5 [(0,1),(0,3),(0,4),(1,2)]

theorem clash (hm : Marker G R P e r) (hp : p ∈ P)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (hpx : G.Adj p x) (hpy : ¬ G.Adj p y)
    (hab : G.Adj a b)
    (hac : ¬ G.Adj a c)
    (hax : G.Adj a x)
    (hay : G.Adj a y)
    (hbc : G.Adj b c)
    (hbx : ¬ G.Adj b x)
    (hby : ¬ G.Adj b y)
    (hcx : ¬ G.Adj c x)
    (hcy : ¬ G.Adj c y)
    (hxy : ¬ G.Adj x y) :
    Nonempty (graphE ↪g G) := by
  obtain ⟨_,_,_,_,_,her,he,he',hr,hr'⟩ := hm
  have hep := he p hp
  have hrp := hr' p hp
  have hea := he' a ha
  have hra := hr a ha
  have heb := he' b hb
  have hrb := hr b hb
  have hec := he' c hc
  have hrc := hr c hc
  have hex := he' x hx
  have hrx := hr x hx
  have hey := he' y hy
  have hry := hr y hy
  by_cases hpa : G.Adj p a <;> by_cases hpb : G.Adj p b <;> by_cases hpc : G.Adj p c
  · exact Copy.toGraphE (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hcy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hac
      (hep).symm (fun h => hrp h.symm) hpc her hec hrc
  · exact Copy.toGraphE (hbc).symm (fun h => hpc h.symm) (fun h => hec h.symm) (fun h => hrc h.symm)
      hcx (hpb).symm (fun h => heb h.symm) (fun h => hrb h.symm) hbx (hep).symm (fun h => hrp h.symm)
      hpx her hex hrx
  · exact Copy.toGraphE (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hcy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hac
      (hep).symm (fun h => hrp h.symm) hpc her hec hrc
  · exact Copy.toGraphE (hbc).symm (fun h => hac h.symm) (fun h => hpc h.symm) (fun h => hec h.symm)
      hcy (hab).symm (fun h => hpb h.symm) (fun h => heb h.symm) hby (hpa).symm (fun h => hea h.symm)
      hay (hep).symm hpy hey
  · exact Copy.toGraphE hax (fun h => hpa h.symm) (fun h => hea h.symm) (fun h => hra h.symm)
      hac (hpx).symm (fun h => hex h.symm) (fun h => hrx h.symm) (fun h => hcx h.symm)
      (hep).symm (fun h => hrp h.symm) hpc her hec hrc
  · exact Copy.toGraphE (hbc).symm (fun h => hpc h.symm) (fun h => hec h.symm) (fun h => hrc h.symm)
      hcx (hpb).symm (fun h => heb h.symm) (fun h => hrb h.symm) hbx (hep).symm (fun h => hrp h.symm)
      hpx her hex hrx
  · exact Copy.toGraphE hax (fun h => hpa h.symm) (fun h => hea h.symm) (fun h => hra h.symm)
      hac (hpx).symm (fun h => hex h.symm) (fun h => hrx h.symm) (fun h => hcx h.symm)
      (hep).symm (fun h => hrp h.symm) hpc her hec hrc
  · exact Copy.toGraphE (hbc).symm (fun h => hac h.symm) hcx (fun h => hpc h.symm) hcy
      (hab).symm hbx (fun h => hpb h.symm) hby hax (fun h => hpa h.symm) hay (hpx).symm hxy hpy

theorem tracesBound : ∃ D : ℝ, TraceCondition graphE D := by
  apply Rows.pure (thm_2_3 test (by simp)) 3 4 (by decide)
  intro n G hf R P e r hm f hr
  by_contra hn
  obtain ⟨p,hp,⟨hu,hv⟩|⟨hu,hv⟩⟩ := Rows.distinguish hn
  · exact hf (clash hm hp (hr 0) (hr 1) (hr 2) (hr 3) (hr 4) hu hv
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 1))
      (fun h => (by unfold test;decide : ¬ test.Adj 0 2) (f.map_adj_iff.mp h))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 3))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 4))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 1 2))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 3) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 4) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 3) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 4) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 3 4) (f.map_adj_iff.mp h)))
  · exact hf (clash hm hp (hr 0) (hr 1) (hr 2) (hr 4) (hr 3) hu hv
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 1))
      (fun h => (by unfold test;decide : ¬ test.Adj 0 2) (f.map_adj_iff.mp h))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 4))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 3))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 1 2))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 4) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 3) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 4) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 3) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 4 3) (f.map_adj_iff.mp h)))

end Tree

namespace Bird

def test := edgeGraph 5 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3)]

theorem clash (hm : Marker G R P e r) (hp : p ∈ P)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (hpx : G.Adj p x) (hpy : ¬ G.Adj p y)
    (_hab : G.Adj a b)
    (hac : G.Adj a c)
    (hax : G.Adj a x)
    (hay : G.Adj a y)
    (hbc : G.Adj b c)
    (hbx : ¬ G.Adj b x)
    (hby : G.Adj b y)
    (hcx : G.Adj c x)
    (hcy : ¬ G.Adj c y)
    (hxy : ¬ G.Adj x y) :
    Nonempty (bird ↪g G) := by
  obtain ⟨_,_,_,_,_,her,he,he',hr,hr'⟩ := hm
  have hep := he p hp
  have hrp := hr' p hp
  have hea := he' a ha
  have hra := hr a ha
  have heb := he' b hb
  have hrb := hr b hb
  have hec := he' c hc
  have hrc := hr c hc
  have hex := he' x hx
  have hrx := hr x hx
  have hey := he' y hy
  have hry := hr y hy
  by_cases hpa : G.Adj p a <;> by_cases hpb : G.Adj p b <;> by_cases hpc : G.Adj p c
  · exact Copy.toBird (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hxy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hax
      (hep).symm (fun h => hrp h.symm) hpx her hex hrx
  · exact Copy.toBird (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hxy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hax
      (hep).symm (fun h => hrp h.symm) hpx her hex hrx
  · exact Copy.toBird (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hxy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hax
      (hep).symm (fun h => hrp h.symm) hpx her hex hrx
  · exact Copy.toBird (hay).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hxy h.symm) (hpa).symm (fun h => hea h.symm) (fun h => hra h.symm) hax
      (hep).symm (fun h => hrp h.symm) hpx her hex hrx
  · exact Copy.toBird (hby).symm (fun h => hpy h.symm) (fun h => hey h.symm) (fun h => hry h.symm)
      (fun h => hcy h.symm) (hpb).symm (fun h => heb h.symm) (fun h => hrb h.symm) hbc
      (hep).symm (fun h => hrp h.symm) hpc her hec hrc
  · exact Copy.toBird (hay).symm (fun h => hxy h.symm) (fun h => hpy h.symm) (fun h => hey h.symm)
      (fun h => hcy h.symm) hax (fun h => hpa h.symm) (fun h => hea h.symm) hac (hpx).symm
      (fun h => hex h.symm) (hcx).symm (hep).symm hpc hec
  · exact Copy.toBird hep hec heb hey hex hpc hpb hpy hpx (hbc).symm hcy hcx hby hbx (fun h => hxy h.symm)
  · exact Copy.toBird (hay).symm (fun h => hxy h.symm) (fun h => hpy h.symm) (fun h => hey h.symm)
      (fun h => hcy h.symm) hax (fun h => hpa h.symm) (fun h => hea h.symm) hac (hpx).symm
      (fun h => hex h.symm) (hcx).symm (hep).symm hpc hec

theorem tracesBound : ∃ D : ℝ, TraceCondition bird D := by
  apply Rows.pure (thm_2_3 test (by simp)) 3 4 (by decide)
  intro n G hf R P e r hm f hr
  by_contra hn
  obtain ⟨p,hp,⟨hu,hv⟩|⟨hu,hv⟩⟩ := Rows.distinguish hn
  · exact hf (clash hm hp (hr 0) (hr 1) (hr 2) (hr 3) (hr 4) hu hv
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 1))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 2))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 3))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 4))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 1 2))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 3) (f.map_adj_iff.mp h))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 1 4))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 2 3))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 4) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 3 4) (f.map_adj_iff.mp h)))
  · exact hf (clash hm hp (hr 0) (hr 2) (hr 1) (hr 4) (hr 3) hu hv
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 2))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 1))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 4))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 0 3))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 2 1))
      (fun h => (by unfold test;decide : ¬ test.Adj 2 4) (f.map_adj_iff.mp h))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 2 3))
      (f.map_adj_iff.mpr (by unfold test;decide : test.Adj 1 4))
      (fun h => (by unfold test;decide : ¬ test.Adj 1 3) (f.map_adj_iff.mp h))
      (fun h => (by unfold test;decide : ¬ test.Adj 4 3) (f.map_adj_iff.mp h)))

end Bird

end SixVertexEH
end
end

-- Source Select.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Select
variable {V I : Type} [Fintype I] {G : SimpleGraph V} {K : SimpleGraph I} {B : I → Finset V}
  {s : ℕ} {x : ℝ} {z : V}

theorem next (hB : Transfer.Family G K B s x) (hx : 0 < x) (hk : Fintype.card I*x < 1/2)
    (f : I → V) (hf : ∀ i, f i ∈ B i) (i : I) (hz : s < 2*degIn G z (B i)) :
    ∃ u ∈ B i, G.Adj z u ∧ ∀ j, i ≠ j → (G.Adj u (f j) ↔ K.Adj i j) := by
  let X := trace G z (B i)
  let P (j : I) (v : V) := i ≠ j → (G.Adj v (f j) ↔ K.Adj i j)
  have step (j) : ∃ Y ⊆ X, sz X - x*s ≤ sz Y ∧ ∀ v ∈ Y, P j v := by
    by_cases he : K.Adj i j
    · let W := trace Gᶜ (f j) X
      have hs : W ⊆ X := Count.traceSub .. 
      have hd : sz W ≤ x*s := (Count.degMono Gᶜ (f j) (Count.traceSub G z (B i))).trans
        (hB.edge _ _ he.symm _ (hf j))
      refine ⟨X \ W,Finset.sdiff_subset,by rw [Count.sub hs];linarith,?_⟩
      intro v hv hij
      refine iff_of_true ?_ he
      obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
      by_contra h
      have hne : f j ≠ v := fun e => Finset.disjoint_left.mp (hB.sep hij)
        (Count.traceSub _ _ _ hv) (e ▸ hf j)
      have had : Gᶜ.Adj (f j) v := (G.compl_adj _ _).mpr ⟨hne,fun e => h e.symm⟩
      exact hn (by simp only [W,trace,Finset.mem_filter];exact ⟨hv,had⟩)
    · refine ⟨X,by rfl,sub_le_self _ (by positivity),?_⟩
      intro v hv hij
      exact iff_of_false (hB.miss _ _ hij he _ (Count.traceSub G z _ hv) _ (hf j)) he
  obtain ⟨Y,hy,hY,hp⟩ := Count.meetAll P step
  have hz' : (s:ℝ) < 2*sz X := by change (s:ℝ) < 2*(degIn G z (B i):ℝ);exact_mod_cast hz
  obtain ⟨u,hu⟩ := Count.nonempty (show 0 < sz Y by
    linarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) s)])
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hy hu)
  exact ⟨u,hi,he,fun j => hp j u hu⟩

/-- Choose a representative from each block. Every pair touching a marked
index has the prescribed bit. Unmarked indices need only miss z. -/
theorem pick (hB : Transfer.Family G K B s x) (hx : 0 < x) (hk : Fintype.card I*x < 1/2)
    (hz : ∀ i, s < 2*degIn G z (B i) ∧ degIn G z (B i) < s) (S : Finset I) :
    ∃ f : I → V, (∀ i, f i ∈ B i) ∧ (∀ i, G.Adj z (f i) ↔ i ∈ S) ∧
      ∀ i ∈ S, ∀ j, i ≠ j → (G.Adj (f i) (f j) ↔ K.Adj i j) := by
  induction S using Finset.induction_on with
  | empty =>
    have h (i) : ∃ u ∈ B i, ¬ G.Adj z u := by
      have h := (LocalTest.isMixed (hB.conn i).1 (hz i)).1
      unfold Full at h
      push Not at h
      exact h
    choose f hf hh using h
    exact ⟨f,hf,fun i => iff_of_false (hh i) (by simp),by simp⟩
  | @insert i S hi ih =>
    obtain ⟨f,hf,he,hg⟩ := ih
    obtain ⟨u,hu,hu',hp⟩ := next hB hx hk f hf i (hz i).1
    let g := Function.update f i u
    have gu : g i = u := Function.update_self ..
    have gf (j) (hj : j ≠ i) : g j = f j := Function.update_of_ne hj ..
    refine ⟨g,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j;rw [gu];exact hu
      · rw [gf j h];exact hf j
    · intro j
      by_cases h : j = i
      · subst j;rw [gu];exact iff_of_true hu' (Finset.mem_insert_self _ _)
      · rw [gf j h,he];simp [h]
    · intro j hj k hjk
      by_cases h : j = i
      · subst j;rw [gu,gf k hjk.symm];exact hp k hjk
      rw [gf j h]
      by_cases h' : k = i
      · subst k;rw [gu,G.adj_comm,K.adj_comm];exact hp j hjk.symm
      rw [gf k h']
      exact hg j ((Finset.mem_insert.mp hj).resolve_left h) k hjk

end SixVertexEH.Select
end
end

-- Source Isolate.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Select
variable {V I W : Type} {G : SimpleGraph V} {K : SimpleGraph I}
  {B : Option I → Finset V} {s : ℕ} {x : ℝ} {z : V}

/-- Add one isolated index. -/
def isolate (K : SimpleGraph I) : SimpleGraph (Option I) where
  Adj i j := match i,j with
    | some a, some b => K.Adj a b
    | _, _ => False
  symm := ⟨by rintro (_|i) (_|j) h <;> first | exact False.elim h | exact h.symm⟩
  loopless := ⟨by rintro (_|i) h;exact h;exact h.ne rfl⟩

theorem isolatedEH [Fintype I] (h : EH K) : EH (isolate K) := by
  let A : SimpleGraph (Fin 2) := ⊥
  let i : A.induce {v | v ≠ 0} ↪g isolate K :=
    ⟨⟨fun _ => none,by
      intro x y _
      exact Subtype.ext (show x.val = y.val by
        have hx : x.val ≠ 0 := x.property
        have hy : y.val ≠ 0 := y.property
        omega)⟩,by intro a b;rfl⟩
  let j : K ↪g isolate K := ⟨⟨some,Option.some_injective _⟩,by intro a b;rfl⟩
  refine thm_2_1 A K 0 _ ⟨Reduction.twoVertices _,h,i,j,?_,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,h⟩
    have hh : some v = none := h
    cases hh
  · rintro (_|v)
    · exact .inl ⟨⟨1,by decide⟩,rfl⟩
    · exact .inr ⟨v,rfl⟩
  · intro x y; rfl

theorem noPrime (K : SimpleGraph (Fin 6)) (a b : Fin 6) (hab : a ≠ b)
    (h : ∀ c, c ≠ a → c ≠ b → (K.Adj c a ↔ K.Adj c b)) : EH K := by
  apply Reduction.nonprime K
  · intro hp
    have hm : ModuleOn K Finset.univ {a,b} := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro v _ hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      by_cases ha : K.Adj v a
      · left;intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact ha
        · exact (h v hv.1 hv.2).mp ha
      · right;intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact ha
        · exact mt (h v hv.1 hv.2).mpr ha
    have he := congrArg Finset.card (hp _ hm (by simp [hab]))
    simp [hab] at he
  · intro T _ _ ht Q
    rw [Fintype.card_fin] at ht
    exact thm_2_3 Q (by omega)

theorem inside (h : Transfer.Family G (isolate K) B s x) :
    Transfer.Family G K (B ∘ some) s x :=
  ⟨fun _ _ hij => h.sep (fun e => hij (Option.some.inj e)),fun i => h.conn (some i),
    fun i j hij hn => h.miss (some i) (some j) (fun e => hij (Option.some.inj e)) hn,
    fun i j he => h.edge (some i) (some j) he⟩

theorem cornerOutside (h : Transfer.Family G (isolate K) B s x)
    (hz : ∀ i, s < 2*degIn G z (B i) ∧ degIn G z (B i) < s) :
    ∃ u v, G.Adj z u ∧ ¬ G.Adj z v ∧ G.Adj u v ∧
      ∀ i, ∀ a ∈ B (some i), ¬ G.Adj u a ∧ ¬ G.Adj v a := by
  obtain ⟨u,hu,v,hv,he,hn,ha⟩ := LocalTest.corner (h.conn none).2
    (LocalTest.isMixed (h.conn none).1 (hz none))
  refine ⟨u,v,he,hn,ha,?_⟩
  intro i a h'
  have h₁ := h.miss none (some i) (by simp) (fun h => h)
  exact ⟨h₁ _ hu _ h',h₁ _ hv _ h'⟩

end SixVertexEH.Select
end
end

-- Source Pattern.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Select
variable {U : Type} {H : SimpleGraph U} {k : ℕ}

theorem test (K : SimpleGraph (Fin k)) (p q : Fin k) (hk : k ≤ 6)
    (h : ∀ {V : Type} (G : SimpleGraph V) (f : Fin k → V) (z u v : V),
      G.Adj z u → ¬ G.Adj z v → G.Adj u v →
      (∀ i, ¬ G.Adj u (f i) ∧ ¬ G.Adj v (f i)) →
      (∀ i, G.Adj z (f i) ↔ i ≠ p ∧ i ≠ q) →
      (∀ i j, i ≠ j → ((i ≠ p ∧ i ≠ q) ∨ (j ≠ p ∧ j ≠ q) ∨ ¬ K.Adj i j) →
        (G.Adj (f i) (f j) ↔ K.Adj i j)) →
      Nonempty (H ↪g G)) : MixingCondition H (isolate K) (1/12) := by
  refine ⟨by norm_num,?_⟩
  rintro n G hf x hx hu s hs B hd hc hn he ⟨z,_,hz⟩
  have hB : Transfer.Family G (isolate K) B s x := ⟨hd,hc,hn,he⟩
  let S := Finset.univ.filter (fun i => i ≠ p ∧ i ≠ q)
  have hS (i) : i ∈ S ↔ i ≠ p ∧ i ≠ q := by simp [S]
  have h₁ : (Fintype.card (Fin k):ℝ)*x < 1/2 := by
    rw [Fintype.card_fin]
    nlinarith [show (k:ℝ) ≤ 6 by exact_mod_cast hk]
  obtain ⟨f,hf',hz',hf''⟩ := pick (inside hB) hx h₁ (fun i => hz (some i)) S
  obtain ⟨u,v,hzu,hzv,huv,hu'⟩ := cornerOutside hB hz
  apply hf
  refine h G f z u v hzu hzv huv (fun i => hu' _ _ (hf' i))
    (fun i => (hz' i).trans (hS i)) ?_
  rintro i j hij (hi|hj|ha)
  · exact hf'' i ((hS _).mpr hi) j hij
  · rw [G.adj_comm,K.adj_comm];exact hf'' j ((hS _).mpr hj) i hij.symm
  · exact iff_of_false ((inside hB).miss i j hij ha _ (hf' i) _ (hf' j)) ha

end SixVertexEH.Select
end
end

-- Source Blocks.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Select

def squareLeavesIndex : SimpleGraph (Fin 4) :=
  edgeGraph 4 [(0,1),(1,2),(2,3)]

theorem squareLeavesIndex_eh : EH (isolate squareLeavesIndex) := by
  apply isolatedEH
  exact thm_2_3 _ (by simp)

theorem squareLeaves_mix : MixingCondition squareLeaves (isolate squareLeavesIndex) (1/12) := by
  apply test _ 1 3 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz2 : G.Adj z (f 2) :=
    (hz 2).mpr (by decide)
  have hz1 : ¬ G.Adj z (f 1) :=
    mt (hz 1).mp (by decide)
  have hz0 : G.Adj z (f 0) :=
    (hz 0).mpr (by decide)
  have hz3 : ¬ G.Adj z (f 3) :=
    mt (hz 3).mp (by decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold squareLeavesIndex;decide)).mpr (by unfold squareLeavesIndex;decide)
  have h02 : ¬ G.Adj (f 0) (f 2) :=
    mt (hf 0 2 (by decide) (by unfold squareLeavesIndex;decide)).mp (by unfold squareLeavesIndex;decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold squareLeavesIndex;decide)).mpr (by unfold squareLeavesIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold squareLeavesIndex;decide)).mpr (by unfold squareLeavesIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold squareLeavesIndex;decide)).mp (by unfold squareLeavesIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold squareLeavesIndex;decide)).mp (by unfold squareLeavesIndex;decide)
  exact Copy.toSquareLeaves hz2 hz1 hz0 hzu hz3 (h12).symm (fun h => h02 h.symm)
      (fun h => (huv' 2).1 h.symm) h23 (h01).symm (fun h => (huv' 1).1 h.symm)
      h13 (fun h => (huv' 0).1 h.symm) h03 (huv' 3).1

def netIndex : SimpleGraph (Fin 4) :=
  edgeGraph 4 [(0,1),(1,2),(2,3)]

theorem netIndex_eh : EH (isolate netIndex) := by
  apply isolatedEH
  exact thm_2_3 _ (by simp)

theorem net_mix : MixingCondition net (isolate netIndex) (1/12) := by
  apply test _ 0 3 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz1 : G.Adj z (f 1) :=
    (hz 1).mpr (by decide)
  have hz2 : G.Adj z (f 2) :=
    (hz 2).mpr (by decide)
  have hz0 : ¬ G.Adj z (f 0) :=
    mt (hz 0).mp (by decide)
  have hz3 : ¬ G.Adj z (f 3) :=
    mt (hz 3).mp (by decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold netIndex;decide)).mpr (by unfold netIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold netIndex;decide)).mpr (by unfold netIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold netIndex;decide)).mp (by unfold netIndex;decide)
  have h02 : ¬ G.Adj (f 0) (f 2) :=
    mt (hf 0 2 (by decide) (by unfold netIndex;decide)).mp (by unfold netIndex;decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold netIndex;decide)).mpr (by unfold netIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold netIndex;decide)).mp (by unfold netIndex;decide)
  exact Copy.toNet hz1 hz2 hzu hz0 hz3 h12 (fun h => (huv' 1).1 h.symm) (h01).symm
      h13 (fun h => (huv' 2).1 h.symm) (fun h => h02 h.symm) h23 (huv' 0).1 (huv' 3).1 h03

def pentagonLeafIndex : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(2,5)]

theorem pentagonLeafIndex_eh : EH (isolate pentagonLeafIndex) := by
  apply isolatedEH
  apply noPrime _ 1 5 (by decide)
  unfold pentagonLeafIndex;decide +kernel

theorem pentagonLeaf_mix : MixingCondition pentagonLeaf (isolate pentagonLeafIndex) (1/12) := by
  apply test _ 2 5 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz0 : G.Adj z (f 0) :=
    (hz 0).mpr (by decide)
  have hz5 : ¬ G.Adj z (f 5) :=
    mt (hz 5).mp (by decide)
  have hz2 : ¬ G.Adj z (f 2) :=
    mt (hz 2).mp (by decide)
  have hz3 : G.Adj z (f 3) :=
    (hz 3).mpr (by decide)
  have h05 : G.Adj (f 0) (f 5) :=
    (hf 0 5 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h02 : ¬ G.Adj (f 0) (f 2) :=
    mt (hf 0 2 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h35 : ¬ G.Adj (f 3) (f 5) :=
    mt (hf 3 5 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h04 : G.Adj (f 0) (f 4) :=
    (hf 0 4 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h14 : ¬ G.Adj (f 1) (f 4) :=
    mt (hf 1 4 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h15 : ¬ G.Adj (f 1) (f 5) :=
    mt (hf 1 5 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h24 : ¬ G.Adj (f 2) (f 4) :=
    mt (hf 2 4 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  have h34 : G.Adj (f 3) (f 4) :=
    (hf 3 4 (by decide) (by unfold pentagonLeafIndex;decide)).mpr (by unfold pentagonLeafIndex;decide)
  have h45 : ¬ G.Adj (f 4) (f 5) :=
    mt (hf 4 5 (by decide) (by unfold pentagonLeafIndex;decide)).mp (by unfold pentagonLeafIndex;decide)
  by_cases h25 : G.Adj (f 2) (f 5)
  · exact Copy.toPentagonLeaf hz0 hz5 hz2 hz3 hzu h05 h02 h03 (fun h => (huv' 0).1 h.symm)
      (h25).symm (fun h => h35 h.symm) (fun h => (huv' 5).1 h.symm) h23 (fun h => (huv' 2).1 h.symm)
      (fun h => (huv' 3).1 h.symm)
  · exact Copy.toPentagonLeaf h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

def houseLeafIndex : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0,1),(1,2),(2,3),(3,4),(4,0),(1,4),(0,5),(0,2)]

theorem houseLeafIndex_eh : EH (isolate houseLeafIndex) := by
  apply isolatedEH
  apply noPrime _ 2 4 (by decide)
  unfold houseLeafIndex;decide +kernel

theorem houseLeaf_mix : MixingCondition houseLeaf (isolate houseLeafIndex) (1/12) := by
  apply test _ 0 2 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz4 : G.Adj z (f 4) :=
    (hz 4).mpr (by decide)
  have hz0 : ¬ G.Adj z (f 0) :=
    mt (hz 0).mp (by decide)
  have hz2 : ¬ G.Adj z (f 2) :=
    mt (hz 2).mp (by decide)
  have hz3 : G.Adj z (f 3) :=
    (hz 3).mpr (by decide)
  have h04 : G.Adj (f 0) (f 4) :=
    (hf 0 4 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h24 : ¬ G.Adj (f 2) (f 4) :=
    mt (hf 2 4 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h34 : G.Adj (f 3) (f 4) :=
    (hf 3 4 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h05 : G.Adj (f 0) (f 5) :=
    (hf 0 5 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h14 : G.Adj (f 1) (f 4) :=
    (hf 1 4 (by decide) (by unfold houseLeafIndex;decide)).mpr (by unfold houseLeafIndex;decide)
  have h15 : ¬ G.Adj (f 1) (f 5) :=
    mt (hf 1 5 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h25 : ¬ G.Adj (f 2) (f 5) :=
    mt (hf 2 5 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h35 : ¬ G.Adj (f 3) (f 5) :=
    mt (hf 3 5 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  have h45 : ¬ G.Adj (f 4) (f 5) :=
    mt (hf 4 5 (by decide) (by unfold houseLeafIndex;decide)).mp (by unfold houseLeafIndex;decide)
  by_cases h02 : G.Adj (f 0) (f 2)
  · exact Copy.toHouseLeaf hz4 hz0 hz2 hz3 hzu (h04).symm (fun h => h24 h.symm)
      (h34).symm (fun h => (huv' 4).1 h.symm) h02 h03 (fun h => (huv' 0).1 h.symm)
      h23 (fun h => (huv' 2).1 h.symm) (fun h => (huv' 3).1 h.symm)
  · exact Copy.toHouseLeaf h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

def birdIndex : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0,1),(1,2),(2,3),(3,4),(1,5),(2,5),(0,2)]

theorem birdIndex_eh : EH (isolate birdIndex) := by
  apply isolatedEH
  apply noPrime _ 0 5 (by decide)
  unfold birdIndex;decide +kernel

theorem bird_mix : MixingCondition bird (isolate birdIndex) (1/12) := by
  apply test _ 0 2 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz3 : G.Adj z (f 3) :=
    (hz 3).mpr (by decide)
  have hz2 : ¬ G.Adj z (f 2) :=
    mt (hz 2).mp (by decide)
  have hz0 : ¬ G.Adj z (f 0) :=
    mt (hz 0).mp (by decide)
  have hz4 : G.Adj z (f 4) :=
    (hz 4).mpr (by decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h34 : G.Adj (f 3) (f 4) :=
    (hf 3 4 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h24 : ¬ G.Adj (f 2) (f 4) :=
    mt (hf 2 4 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h04 : ¬ G.Adj (f 0) (f 4) :=
    mt (hf 0 4 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h05 : ¬ G.Adj (f 0) (f 5) :=
    mt (hf 0 5 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h14 : ¬ G.Adj (f 1) (f 4) :=
    mt (hf 1 4 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h15 : G.Adj (f 1) (f 5) :=
    (hf 1 5 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h25 : G.Adj (f 2) (f 5) :=
    (hf 2 5 (by decide) (by unfold birdIndex;decide)).mpr (by unfold birdIndex;decide)
  have h35 : ¬ G.Adj (f 3) (f 5) :=
    mt (hf 3 5 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  have h45 : ¬ G.Adj (f 4) (f 5) :=
    mt (hf 4 5 (by decide) (by unfold birdIndex;decide)).mp (by unfold birdIndex;decide)
  by_cases h02 : G.Adj (f 0) (f 2)
  · exact Copy.toBird (hzu).symm (huv' 3).1 (huv' 2).1 (huv' 0).1 (huv' 4).1
      hz3 hz2 hz0 hz4 (h23).symm (fun h => h03 h.symm) h34 (h02).symm h24 h04
  · exact Copy.toBird h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

def sixPathIndex : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0,1),(1,2),(2,3),(3,4),(4,5),(0,2)]

theorem sixPathIndex_eh : EH (isolate sixPathIndex) := by
  apply isolatedEH
  apply noPrime _ 0 1 (by decide)
  unfold sixPathIndex;decide +kernel

theorem sixPath_mix : MixingCondition sixPath (isolate sixPathIndex) (1/12) := by
  apply test _ 0 2 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz3 : G.Adj z (f 3) :=
    (hz 3).mpr (by decide)
  have hz2 : ¬ G.Adj z (f 2) :=
    mt (hz 2).mp (by decide)
  have hz0 : ¬ G.Adj z (f 0) :=
    mt (hz 0).mp (by decide)
  have h23 : G.Adj (f 2) (f 3) :=
    (hf 2 3 (by decide) (by unfold sixPathIndex;decide)).mpr (by unfold sixPathIndex;decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold sixPathIndex;decide)).mpr (by unfold sixPathIndex;decide)
  have h04 : ¬ G.Adj (f 0) (f 4) :=
    mt (hf 0 4 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h05 : ¬ G.Adj (f 0) (f 5) :=
    mt (hf 0 5 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h12 : G.Adj (f 1) (f 2) :=
    (hf 1 2 (by decide) (by unfold sixPathIndex;decide)).mpr (by unfold sixPathIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h14 : ¬ G.Adj (f 1) (f 4) :=
    mt (hf 1 4 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h15 : ¬ G.Adj (f 1) (f 5) :=
    mt (hf 1 5 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h24 : ¬ G.Adj (f 2) (f 4) :=
    mt (hf 2 4 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h25 : ¬ G.Adj (f 2) (f 5) :=
    mt (hf 2 5 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h34 : G.Adj (f 3) (f 4) :=
    (hf 3 4 (by decide) (by unfold sixPathIndex;decide)).mpr (by unfold sixPathIndex;decide)
  have h35 : ¬ G.Adj (f 3) (f 5) :=
    mt (hf 3 5 (by decide) (by unfold sixPathIndex;decide)).mp (by unfold sixPathIndex;decide)
  have h45 : G.Adj (f 4) (f 5) :=
    (hf 4 5 (by decide) (by unfold sixPathIndex;decide)).mpr (by unfold sixPathIndex;decide)
  by_cases h02 : G.Adj (f 0) (f 2)
  · exact Copy.toSixPath (huv).symm (fun h => hzv h.symm) (huv' 3).2 (huv' 2).2
      (huv' 0).2 (hzu).symm (huv' 3).1 (huv' 2).1 (huv' 0).1 hz3 hz2 hz0 (h23).symm
      (fun h => h03 h.symm) (h02).symm
  · exact Copy.toSixPath h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

def graphFIndex : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(1,5),(2,4),(2,5),(3,4),(3,5),(4,5),(0,1)]

theorem graphFIndex_eh : EH (isolate graphFIndex) := by
  apply isolatedEH
  apply noPrime _ 2 3 (by decide)
  unfold graphFIndex;decide +kernel

theorem graphF_mix : MixingCondition graphF (isolate graphFIndex) (1/12) := by
  apply test _ 2 5 (by decide)
  intro V G f z u v hzu hzv huv huv' hz hf
  have hz0 : G.Adj z (f 0) :=
    (hz 0).mpr (by decide)
  have h03 : ¬ G.Adj (f 0) (f 3) :=
    mt (hf 0 3 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h05 : ¬ G.Adj (f 0) (f 5) :=
    mt (hf 0 5 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h02 : ¬ G.Adj (f 0) (f 2) :=
    mt (hf 0 2 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h01 : G.Adj (f 0) (f 1) :=
    (hf 0 1 (by decide) (by unfold graphFIndex;decide)).mpr (by unfold graphFIndex;decide)
  have hz3 : G.Adj z (f 3) :=
    (hz 3).mpr (by decide)
  have hz5 : ¬ G.Adj z (f 5) :=
    mt (hz 5).mp (by decide)
  have hz2 : ¬ G.Adj z (f 2) :=
    mt (hz 2).mp (by decide)
  have hz1 : G.Adj z (f 1) :=
    (hz 1).mpr (by decide)
  have h35 : G.Adj (f 3) (f 5) :=
    (hf 3 5 (by decide) (by unfold graphFIndex;decide)).mpr (by unfold graphFIndex;decide)
  have h23 : ¬ G.Adj (f 2) (f 3) :=
    mt (hf 2 3 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h13 : ¬ G.Adj (f 1) (f 3) :=
    mt (hf 1 3 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h15 : G.Adj (f 1) (f 5) :=
    (hf 1 5 (by decide) (by unfold graphFIndex;decide)).mpr (by unfold graphFIndex;decide)
  have h12 : ¬ G.Adj (f 1) (f 2) :=
    mt (hf 1 2 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h04 : ¬ G.Adj (f 0) (f 4) :=
    mt (hf 0 4 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h14 : ¬ G.Adj (f 1) (f 4) :=
    mt (hf 1 4 (by decide) (by unfold graphFIndex;decide)).mp (by unfold graphFIndex;decide)
  have h45 : G.Adj (f 4) (f 5) :=
    (hf 4 5 (by decide) (by unfold graphFIndex;decide)).mpr (by unfold graphFIndex;decide)
  have h24 : G.Adj (f 2) (f 4) :=
    (hf 2 4 (by decide) (by unfold graphFIndex;decide)).mpr (by unfold graphFIndex;decide)
  have hz4 : G.Adj z (f 4) :=
    (hz 4).mpr (by decide)
  by_cases h25 : G.Adj (f 2) (f 5)
  · exact Copy.toGraphF (hz0).symm h03 h05 h02 h01 hz3 hz5 hz2 hz1 h35 (fun h => h23 h.symm)
      (fun h => h13 h.symm) (h25).symm (h15).symm (fun h => h12 h.symm)
  · exact Copy.toGraphF h01 h05 h04 h02 (hz0).symm h15 h14 h12 (hz1).symm (h45).symm
      (fun h => h25 h.symm) (fun h => hz5 h.symm) (h24).symm (hz4).symm (fun h => hz2 h.symm)

end SixVertexEH.Select
end
end

-- Source Two.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Select

theorem Tree.mixing : MixingCondition graphE (⊥ : SimpleGraph (Fin 3)) 1 := by
  refine ⟨zero_lt_one,?_⟩
  rintro n G h x hx hx' s hs B hdis hB ha _ ⟨z,hz,hm⟩
  have hc (i) := LocalTest.corner (hB i).2 (LocalTest.isMixed (hB i).1 (hm i))
  obtain ⟨a,ha₁,b,hb₁,hza,hzb,hab⟩ := hc 0
  obtain ⟨c,hc₁,d,hd₁,hzc,hzd,hcd⟩ := hc 1
  obtain ⟨e,he₁,_,_,hze,_⟩ := hc 2
  have h₁ := ha 0 1 (by decide) (by simp)
  have h₂ := ha 0 2 (by decide) (by simp)
  have h₃ := ha 1 2 (by decide) (by simp)
  exact h (Copy.toGraphE hab.symm (fun h => hzb h.symm)
    (h₁ b hb₁ c hc₁) (h₁ b hb₁ d hd₁) (h₂ b hb₁ e he₁)
    hza.symm (h₁ a ha₁ c hc₁) (h₁ a ha₁ d hd₁) (h₂ a ha₁ e he₁)
    hzc hzd hze hcd (h₃ c hc₁ e he₁) (h₃ d hd₁ e he₁))

theorem graphE_eh : EH graphE := by
  apply Rows.applyLeaf 5 2 1 _ _ (by decide) Tree.tracesBound
    (thm_2_3 _ (by simp)) Tree.mixing <;> unfold graphE <;> decide +kernel

theorem bird_eh : EH bird := by
  apply Rows.applyLeaf 4 3 2 _ _ (by decide) Bird.tracesBound birdIndex_eh bird_mix <;>
    unfold bird <;> decide +kernel

end SixVertexEH
end
end

-- Source Quotient.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Split
variable {V : Type} {G : SimpleGraph V} {X Y M : Finset V} {r : V → V}

/-- A retraction onto a set of representatives, homogeneous between its fibers. -/
structure QuotientOn (G : SimpleGraph V) (X Y : Finset V) (r : V → V) : Prop where
  sub : Y ⊆ X
  into : ∀ u ∈ X, r u ∈ Y
  fixed : ∀ u ∈ Y, r u = u
  pair : ∀ u ∈ X, ∀ v ∈ X, r u ≠ r v → (G.Adj u v ↔ G.Adj (r u) (r v))

theorem compress (h : QuotientOn G X Y r) (hm : ModuleOn G Y M)
    (hc : 2 ≤ M.card) (hn : M ≠ Y) :
    ∃ Z ⊂ Y, 2 ≤ Z.card ∧ ∃ f, QuotientOn G X Z f := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
  obtain ⟨c,hc',hcm⟩ := Finset.not_subset.mp (show ¬ Y ⊆ M from fun hs =>
    hn (Finset.Subset.antisymm hm.1 hs))
  let Z := insert a (Y \ M)
  let t (u) := if u ∈ M then a else u
  have hZ : Z ⊆ Y := Finset.insert_subset (hm.1 ha) Finset.sdiff_subset
  have ht (u) (hu : u ∈ Y) : t u ∈ Z := by
    by_cases h : u ∈ M
    · simp [t,Z,h]
    · simp [t,Z,h,hu]
  have hf (u) (hu : u ∈ Z) : t u = u := by
    rcases Finset.mem_insert.mp hu with rfl|h
    · simp [t]
    · simp [t,(Finset.mem_sdiff.mp h).2]
  have hw (u) (hu : u ∈ Y) (hun : u ∉ M) (v) (hv : v ∈ M) :
      G.Adj u v ↔ G.Adj u a := by
    rcases hm.2 u hu hun with h|h
    · exact iff_of_true (h _ hv) (h _ ha)
    · exact iff_of_false (h _ hv) (h _ ha)
  refine ⟨Z,⟨hZ,fun hs => ?_⟩,Finset.one_lt_card.mpr
    ⟨a,Finset.mem_insert_self _ _,c,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hc',hcm⟩),
      fun e => hcm (e ▸ ha)⟩,t ∘ r,hZ.trans h.sub,
    fun u hu => ht _ (h.into _ hu),fun u hu => ?_,?_⟩
  · have h' := hs (hm.1 hb)
    simp [Z,hb,hab.symm] at h'
  · rw [Function.comp_apply,h.fixed _ (hZ hu),hf u hu]
  · intro u hu v hv hne
    change t (r u) ≠ t (r v) at hne
    rw [h.pair u hu v hv (fun e => hne (congrArg t e))]
    simp only [Function.comp_apply]
    by_cases hi : r u ∈ M <;> by_cases hj : r v ∈ M
    · exact (hne (by simp [t,hi,hj])).elim
    · simp only [t,hi,hj,ite_true,ite_false]
      rw [G.adj_comm,G.adj_comm a]
      exact hw _ (h.into v hv) hj _ hi
    · simp only [t,hi,hj,ite_true,ite_false]
      exact hw _ (h.into u hu) hi _ hj
    · simp [t,hi,hj]

theorem quotient (G : SimpleGraph V) (X : Finset V) (hx : 2 ≤ X.card) :
    ∃ Y : Finset V, 2 ≤ Y.card ∧ PrimeOn G Y ∧ ∃ r, QuotientOn G X Y r := by
  let T := X.powerset.filter (fun Y => 2 ≤ Y.card ∧ ∃ r, QuotientOn G X Y r)
  have ht : X ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hx,
    id,by rfl,fun _ hu => hu,fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨Y,hy,hmin⟩ := Finset.exists_min_image T Finset.card ⟨_,ht⟩
  obtain ⟨_,hY,r,hr⟩ := Finset.mem_filter.mp hy
  refine ⟨Y,hY,?_,r,hr⟩
  intro M hm hc
  by_contra hn
  obtain ⟨Z,hz,hZ,f,hf⟩ := compress hr hm hc hn
  exact (Finset.card_lt_card hz).not_ge
    (hmin Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hf.sub,hZ,f,hf⟩))

end SixVertexEH.Split
end
end
