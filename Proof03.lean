import Proof02
import Mathlib.Algebra.Order.BigOperators.Expect

-- Source PathFive.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace PathFive
variable {V : Type} {G : SimpleGraph V} {a b c d e : V}

theorem path (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hce : ¬ G.Adj c e) :
    Nonempty (pathGraph 5 ↪g G) := by
  refine inducedOfRows ?_ ![a,b,c,d,e] ?_
  · simp only [pathGraph_adj]; decide +kernel
  · intro i j
    have hca : ¬ G.Adj c a := fun h => hac h.symm
    have hda : ¬ G.Adj d a := fun h => had h.symm
    have hea : ¬ G.Adj e a := fun h => hae h.symm
    have hdb : ¬ G.Adj d b := fun h => hbd h.symm
    have heb : ¬ G.Adj e b := fun h => hbe h.symm
    have hec : ¬ G.Adj e c := fun h => hce h.symm
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj,hab,hbc,hcd,hde,hab.symm,hbc.symm,hcd.symm,hde.symm,hac,had,
        hae,hbd,hbe,hce,hca,hda,hea,hdb,heb,hec]

theorem sameTrace {R P : Finset V} {e r : V} (h : Avoids G (pathGraph 5))
    (hm : Marker G R P e r) (ha : a ∈ R) (hb : b ∈ R) (he : G.Adj a b) :
    trace G a P = trace G b P := by
  obtain ⟨_,_,_,_,_,her,hep,her',hrr,hrp⟩ := hm
  have hs (u v : V) (hu : u ∈ R) (hv : v ∈ R) (huv : G.Adj u v) :
      trace G u P ⊆ trace G v P := by
    intro p hp
    obtain ⟨hp,hup⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    by_contra hna
    exact h (path her.symm (hep p hp) hup.symm huv (hrp p hp) (hrr u hu) (hrr v hv)
      (her' u hu) (her' v hv) (fun h => hna h.symm))
  exact Finset.Subset.antisymm (hs _ _ ha hb he) (hs _ _ hb ha he.symm)

theorem tracesBound : TraceCondition (pathGraph 5) 1 := by
  refine ⟨le_rfl,?_⟩
  intro n G h R P e r hm
  obtain ⟨X,hX,he,hi⟩ := LocalTest.representatives G R P
  have hs : G.IsIndepSet X := fun _ ha _ hb hn hab =>
    hn (hi ha hb (sameTrace h hm (hX ha) (hX hb) hab))
  have hc := LocalTest.homBound hX (.inr hs)
  rw [he] at hc
  have h' : ((traces G R P).card:ℝ) ≤ homOn G R := Nat.cast_le.mpr hc
  rw [Real.rpow_one,sz]
  linarith [Count.nn P]

theorem mixing : MixingCondition (pathGraph 5) (⊥ : SimpleGraph (Fin 2)) 1 := by
  refine ⟨zero_lt_one,?_⟩
  rintro n G h x hx hx' s hs B hdis hB ha _ ⟨z,hz,hm⟩
  have hc (i) := LocalTest.corner (hB i).2 (LocalTest.isMixed (hB i).1 (hm i))
  obtain ⟨a,ha₁,b,hb₁,hza,hzb,hab⟩ := hc 0
  obtain ⟨c,hc₁,d,hd₁,hzc,hzd,hcd⟩ := hc 1
  have hp := ha 0 1 (by decide) (by simp)
  exact h (path hab.symm hza.symm hzc hcd (fun h => hzb h.symm)
    (hp b hb₁ c hc₁) (hp b hb₁ d hd₁) (hp a ha₁ c hc₁) (hp a ha₁ d hd₁) hzd)

theorem deletion : AddsLeaf (pathGraph 4) (pathGraph 5) 3 := by
  let i : pathGraph 4 ↪g pathGraph 5 :=
    ⟨⟨Fin.castSucc,Fin.castSucc_injective _⟩,by intro u v; simp [pathGraph_adj]⟩
  refine ⟨i,4,?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    change x.castSucc = 4 at hx
    exact (show ∀ x : Fin 4, x.castSucc ≠ 4 by decide) x hx
  · intro v
    change v = 4 ∨ ∃ x : Fin 4, x.castSucc = v
    fin_cases v <;> decide
  · intro u
    change (pathGraph 5).Adj 4 u.castSucc ↔ u = 3
    simp only [pathGraph_adj]
    fin_cases u <;> decide

end PathFive

/-- The two tests required to derive the last five-vertex case by Theorem 4.1. -/
theorem PathFive.ofTransfer
    (h : ∀ (F : SimpleGraph (Fin 4)) (H : SimpleGraph (Fin 5)) (p : Fin 4) (D x₀ : ℝ)
       (K : SimpleGraph (Fin 2)), EH F ∧ (∃ q, F.Adj p q) ∧ AddsLeaf F H p ∧
         EH K ∧ TraceCondition H D ∧ MixingCondition H K x₀ → EH H) :
    EH (pathGraph 5) :=
  h _ _ _ _ _ _ ⟨Reduction.pathFour,⟨2,by simp [pathGraph_adj]⟩,PathFive.deletion,
    Reduction.twoVertices _,PathFive.tracesBound,PathFive.mixing⟩

end SixVertexEH
end
end

-- Source Overlap.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Peel
variable {V : Type} {G : SimpleGraph V} {X Y S : Finset V} {x : V}
  {z d m n : ℝ} {j : ℕ}

/-- Fraction of the first row's neighbors in Y also covered by a second row. -/
def loss (G : SimpleGraph V) (Y : Finset V) (v u : V) : ℝ :=
  if u = v then 0 else degIn G u (trace G v Y) / (degIn G v Y:ℝ)

theorem lossNN (G : SimpleGraph V) (Y : Finset V) (v u : V) :
    0 ≤ loss G Y v u := by
  unfold loss
  split <;> positivity

theorem allLoss (hcol : ∀ y ∈ Y, (degIn G y X:ℝ) ≤ d)
    (hp : ∀ v ∈ X, 0 < (degIn G v Y:ℝ)) :
    Average.total (loss G Y) X ≤ sz X*d := by
  have hs (v : V) (hv : v ∈ X) : ∑ u ∈ X, loss G Y v u ≤ d := by
    calc
      _ ≤ ∑ u ∈ X, (degIn G u (trace G v Y):ℝ) / (degIn G v Y:ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        unfold loss
        split
        · positivity
        · exact le_rfl
      _ = (cross G X (trace G v Y):ℝ) / (degIn G v Y:ℝ) := by
        simp only [Count.sumDegree,div_eq_mul_inv,Finset.sum_mul]
      _ ≤ _ := by
        rw [div_le_iff₀ (hp v hv),Count.swap,mul_comm d]
        exact Count.upperSubset (Count.traceSub ..) hcol
  exact (Finset.sum_le_sum hs).trans_eq (by simp [sz])

theorem privateSize (hp : 0 < (degIn G x Y:ℝ))
    (h : ∑ u ∈ S, loss G Y x u ≤ 1/2) :
    (degIn G x Y:ℝ)/2 ≤ sz (Cover.priv G Y S x) := by
  let A := fun u => if u = x then ∅ else trace G u (trace G x Y)
  have hs : trace G x Y ⊆ Cover.priv G Y S x ∪ S.biUnion A := by
    intro y hy
    by_cases hh : ∀ u ∈ S, u ≠ x → ¬ G.Adj u y
    · obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,he,hh⟩)
    push Not at hh
    obtain ⟨u,hu,hne,he⟩ := hh
    apply Finset.mem_union_right _
    refine Finset.mem_biUnion.mpr ⟨u,hu,?_⟩
    rw [show A u = trace G u (trace G x Y) by simp [A,hne]]
    exact Finset.mem_filter.mpr ⟨hy,he⟩
  have hc : sz (S.biUnion A) ≤ 1/2 * (degIn G x Y:ℝ) := by
    refine (Count.biBound ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hp.le))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    by_cases he : u = x
    · simp [A,loss,he,sz]
    · simp only [A,loss,ite_eq_right he,div_mul_cancel₀ _ hp.ne']
      exact le_rfl
  have ht := (Count.mono hs).trans (Count.unionBound ..)
  change (degIn G x Y:ℝ) ≤ _ at ht
  linarith

/-- Keep j rows with small relative overlap, by first trimming the quadratic
cost to 2j rows and then dropping rows with loss greater than one half. -/
theorem retain (hz : 0 < z) (hz' : z ≤ 1/32)
    (hj : 1 ≤ j) (hjz : (j:ℝ)*z^2 ≤ 1) (hjX : 2*j ≤ X.card)
    (hcol : ∀ y ∈ Y, (degIn G y X:ℝ) ≤ z^3*sz X)
    (hrow : ∀ x ∈ X, 0 < (degIn G x Y:ℝ)) :
    ∃ S ⊆ X, S.card = j ∧ ∀ v ∈ S, (degIn G v Y:ℝ)/2 ≤ sz (Cover.priv G Y S v) := by
  let w := loss G Y
  have he : ∀ x, w x x = 0 := by simp [w,loss]
  have ht : Average.total w X ≤ z^3 * sz X^2 := (allLoss hcol hrow).trans_eq (by ring)
  obtain ⟨T,hT,hc,hb⟩ := Average.trimPairs he (by positivity) ht (by omega) hjX
  have hT' : sz T = 2*(j:ℝ) := by simp [sz,hc]
  have h' : Average.total w T ≤ j/2 := by
    rw [hT'] at hb
    have h := mul_le_mul_of_nonneg_right hjz (show 0 ≤ 4*z*(j:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α := ℝ) j)]
  let L := T.filter (fun v => 1/2 < ∑ u ∈ T, w v u)
  have hs : L ⊆ T := Finset.filter_subset _ _
  have hl : L.card ≤ j := by
    have h : sz L*(1/2) ≤ Average.total w T := by
      calc
        _ = ∑ _v ∈ L, (1/2:ℝ) := by simp [sz]
        _ ≤ ∑ v ∈ L, ∑ u ∈ T, w v u :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.le)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
          Finset.sum_nonneg fun u _ => lossNN ..)
    have hle : sz L ≤ j := by linarith
    unfold sz at hle
    exact_mod_cast hle
  obtain ⟨S,hS,hcS⟩ := Finset.exists_subset_card_eq
    (show j ≤ (T \ L).card by rw [Finset.card_sdiff_of_subset hs,hc];omega)
  have hst : S ⊆ T := hS.trans Finset.sdiff_subset
  refine ⟨S,hst.trans hT,hcS,?_⟩
  intro v hv
  obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp (hS hv)
  have ht : ∑ u ∈ T, loss G Y v u ≤ 1/2 :=
    le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩)
  exact (privateSize (hrow _ (hT hv)) ht).trans (Count.mono (Cover.privMono hst v))

end SixVertexEH.Peel
end
end

-- Source Peel.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Peel
variable {V : Type} {G : SimpleGraph V} {R P X Y S : Finset V}
  {z ξ m n : ℝ} {j : ℕ}

/-- The two outcomes keep their original normalizations even in the recursion. -/
def Rich (G : SimpleGraph V) (R P : Finset V) (z ξ : ℝ) : Prop :=
  ∃ S ⊆ R, 1/(2*z^2) ≤ sz S ∧ sz S ≤ (4/ξ)^((1:ℝ)/4) ∧
    ∀ v ∈ S, sz P / sz S^13 ≤ sz (Cover.priv G P S v)

theorem window (hz : 0 < z) (hz' : z ≤ 1/32) (hξ : 0 < ξ) (h : ξ/4 < z^8) :
    ∃ j : ℕ, 4 ≤ j ∧ 1/(2*z^2) ≤ (j:ℝ) ∧
      (j:ℝ) ≤ (4/ξ)^((1:ℝ)/4) ∧ (j:ℝ)*z^2 ≤ 1 ∧
      ∀ n : ℝ, 0 ≤ n → n / (j:ℝ)^13 ≤ z^16*n/2 := by
  let j := ⌊1/z^2⌋₊
  have hu : (j:ℝ) ≤ 1/z^2 := Nat.floor_le (by positivity)
  have hl : 1/z^2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 1024 ≤ 1/z^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hj : 4 ≤ (j:ℝ) := by linarith
  have hj' : 1/(2*z^2) ≤ (j:ℝ) := by
    rw [show 1/(2*z^2) = (1/z^2)/2 by ring]
    linarith
  refine ⟨j,by exact_mod_cast hj,hj',hu.trans ?_,(le_div_iff₀ (by positivity)).mp hu,?_⟩
  · have hh : (1/z^2)^4 ≤ 4/ξ := by
      rw [div_pow,one_pow,← pow_mul,show 2 * 4 = (8:ℕ) from rfl]
      rw [div_le_div_iff₀ (by positivity) hξ]
      linarith
    have hh' := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ ((4:ℕ):ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at hh'
    simpa [one_div] using hh'
  · intro n hn
    have h₁ : 1/2 ≤ (j:ℝ)*z^2 := by
      rw [div_le_iff₀ (by positivity)] at hj'
      linarith
    have h₂ : (1/2:ℝ)^8 ≤ (j:ℝ)^8*z^16 := by
      simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (by norm_num) h₁ 8
    have h₃ := pow_le_pow_left₀ (by norm_num) hj 5
    have h₄ : 2 ≤ (j:ℝ)^13*z^16 := by
      have h₅ := mul_le_mul h₃ h₂ (by norm_num) (by positivity)
      linarith
    have : 0 < (j:ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₄ hn]

theorem findRich (hz : 0 < z) (hz' : z ≤ 1/32) (hξ : 0 < ξ) (h : ξ/4 < z^8)
    (hr : 0 < sz R) (hp : 0 < sz P)
    (hx : X ⊆ R) (hy : Y ⊆ P) (hX : z*sz R ≤ sz X)
    (hrow : ∀ v ∈ X, z^16 * sz P ≤ (degIn G v Y:ℝ))
    (hcol : ∀ y ∈ Y, (degIn G y X:ℝ) ≤ z^4 * sz R) :
    Rich G R P z ξ := by
  have hpos (v) (hv : v ∈ X) : 0 < (degIn G v Y:ℝ) :=
    (by positivity : 0 < z^16*sz P).trans_le (hrow v hv)
  obtain ⟨v,hv⟩ := Count.nonempty ((mul_pos hz hr).trans_le hX)
  obtain ⟨y,hy'⟩ := Count.nonempty (X := trace G v Y) (hpos v hv)
  obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy'
  have hY : 1 ≤ z^4 * sz R := by
    have hne : (trace G y X).Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,he.symm⟩⟩
    have hb : 1 ≤ degIn G y X := Finset.card_pos.mpr hne
    exact le_trans (by exact_mod_cast hb : (1:ℝ) ≤ degIn G y X) (hcol y hy')
  obtain ⟨j,hj,hl,hu,hjz,hj'⟩ := window hz hz' hξ h
  have h₂ : 2*j ≤ X.card := by
    have ht : (2:ℝ)*j ≤ sz X := by
      apply le_of_mul_le_mul_left _ (show 0 < z^3 by positivity)
      have hb : z^3*(2*j) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hjz hz.le]
      exact hb.trans (hY.trans (by linarith [mul_le_mul_of_nonneg_left hX (pow_nonneg hz.le 3)]))
    unfold sz at ht
    exact_mod_cast ht
  have h₃ (u) (hu : u ∈ Y) : (degIn G u X:ℝ) ≤ z^3 * sz X :=
    (hcol _ hu).trans (by linarith [mul_le_mul_of_nonneg_left hX (pow_nonneg hz.le 3)])
  obtain ⟨S,hs,hc,hpriv⟩ := retain hz hz' (by omega : 1 ≤ j) hjz h₂ h₃ hpos
  have he : sz S = j := by rw [sz,hc]
  refine ⟨S,hs.trans hx,by rwa [he],by rwa [he],?_⟩
  intro u hu
  rw [he]
  exact (hj' _ hp.le).trans ((div_le_div_of_nonneg_right (hrow _ (hs hu)) (by norm_num)).trans
    ((hpriv _ hu).trans (Count.mono (Finset.filter_subset_filter _ hy))))

/-- A finite budget of squaring steps suffices, since z ≤ 1/2.
All sizes and edge counts are compared to the initial rectangle. -/
theorem iterate (hr : 0 < sz R) (hp : 0 < sz P) (hξ : 0 < ξ)
    (k : ℕ) (hk : z*(1/2)^k ≤ ξ/4)
    (hz : 0 < z) (hz' : z ≤ 1/32) (hx : X ⊆ R) (hy : Y ⊆ P)
    (hm : (cross G X Y:ℝ) ≤ z^8 * sz R * sz P) :
    (∃ A B : Finset V, A ⊆ X ∧ B ⊆ Y ∧
      sz X - sz A ≤ 2*z*sz R ∧ sz Y - sz B ≤ 2*z*sz P ∧
      (cross G A B:ℝ) ≤ ξ*sz R*sz P/4) ∨ Rich G R P z ξ := by
  induction k generalizing X Y z with
  | zero =>
    have h : z^8 ≤ z := pow_le_of_le_one hz.le (by linarith) (by decide)
    rw [pow_zero,mul_one] at hk
    refine .inl ⟨X,Y,Finset.Subset.refl _,Finset.Subset.refl _,by nlinarith,by nlinarith,?_⟩
    linarith [mul_le_mul_of_nonneg_right (h.trans hk) (mul_pos hr hp).le]
  | succ k ih =>
    by_cases h : z^8 ≤ ξ/4
    · refine .inl ⟨X,Y,Finset.Subset.refl _,Finset.Subset.refl _,by nlinarith,by nlinarith,?_⟩
      linarith [mul_le_mul_of_nonneg_right h (mul_pos hr hp).le]
    have h₁ : (cross G Y X:ℝ) ≤ (z^4*sz P)*(z^4*sz R) := by
      rw [Count.swap]
      exact hm.trans_eq (by ring)
    obtain ⟨B,hB,hb,hcol⟩ := Count.truncate (by positivity) h₁
    let S := X.filter (fun v => z^16*sz P ≤ (degIn G v B:ℝ))
    have hS : S ⊆ X := Finset.filter_subset _ _
    by_cases hs : z*sz R ≤ sz S
    · exact .inr (findRich hz hz' hξ (lt_of_not_ge h) hr hp (hS.trans hx) (hB.trans hy)
        hs (fun _ hv => (Finset.mem_filter.mp hv).2)
        (fun y hy => (Count.degMono G y hS).trans (hcol y hy)))
    let A := X \ S
    have hA : A ⊆ X := Finset.sdiff_subset
    have hdeg (v) (hv : v ∈ A) : (degIn G v B:ℝ) ≤ z^16*sz P := by
      obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
      exact le_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩))
    have hm' : (cross G A B:ℝ) ≤ (z^2)^8 * sz R * sz P := by
      refine (Count.upper hdeg).trans ?_
      exact (mul_le_mul_of_nonneg_right (Count.mono (hA.trans hx)) (by positivity :
        0 ≤ z^16*sz P)).trans_eq (by ring)
    have hk' : z^2 * (1/2)^k ≤ ξ/4 := by
      rw [pow_succ] at hk
      linarith [mul_le_mul_of_nonneg_right (by nlinarith : z^2 ≤ z/2)
        (by positivity : (0:ℝ) ≤ (1/2)^k)]
    rcases ih hk' (by positivity) (by nlinarith) (hA.trans hx) (hB.trans hy) hm' with
      ⟨C,D,hc,hd,hc',hd',hlim⟩|⟨T,ht,hlo,h₁,h₂⟩
    · refine .inl ⟨C,D,hc.trans hA,hd.trans hB,?_,?_,hlim⟩
      · have he : sz A = sz X - sz S := Count.sub hS
        linarith [mul_le_mul_of_nonneg_right (by nlinarith : 2*z^2 ≤ z) hr.le]
      · have he : z^4 ≤ z := pow_le_of_le_one hz.le (by linarith) (by decide)
        linarith [mul_le_mul_of_nonneg_right he hp.le,
          mul_le_mul_of_nonneg_right (by nlinarith : 2*z^2 ≤ z) hp.le]
    · refine .inr ⟨T,ht,le_trans ?_ hlo,h₁,h₂⟩
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) (by norm_num))

end Peel
variable {V : Type}

/-- Lemma 4.3. Only cross edges of the bipartite graph are inspected.
The first bound uses the original sizes, before the deletions. -/
theorem lem_4_3 [Fintype V] (G : SimpleGraph V) (R P : Finset V) (q ξ : ℝ)
    (hyp : Disjoint R P ∧
      R.Nonempty ∧
      P.Nonempty ∧
      0 < q ∧
      q ≤ 1 / 2 ^ 40 ∧
      density G R P ≤ q ∧
      0 < ξ ∧
      ξ ≤ 1 / 4) :
    (∃ X Y : Finset V, X ⊆ R ∧ Y ⊆ P ∧
      sz (R \ X) ≤ 2 * q ^ ((1 : ℝ) / 8) * sz R ∧
      sz (P \ Y) ≤ 2 * q ^ ((1 : ℝ) / 8) * sz P ∧
      (cross G X Y : ℝ) ≤ ξ * sz R * sz P / 4 ∧ density G X Y ≤ ξ) ∨
    ∃ S ⊆ R, (1/2 : ℝ) * q ^ (-(1:ℝ) / 4) ≤ sz S ∧
      sz S ≤ (4 / ξ) ^ ((1:ℝ) / 4) ∧
      ∀ v ∈ S, sz P / sz S ^ 13 ≤
        sz (P.filter (fun p => G.Adj v p ∧ ∀ u ∈ S, u ≠ v → ¬ G.Adj u p)) := by
  obtain ⟨_,hR,hP,hq,hq',hd,hξ,_⟩ := hyp
  let z := q^((1:ℝ)/8)
  have hz : 0 < z := by unfold z; positivity
  have he : z^8 = q := by
    unfold z
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  have hz' : z ≤ 1/32 := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by norm_num) (by decide : (8:ℕ) ≠ 0)
    rw [he] at ht
    norm_num at ht hq'
    linarith
  have hr := Count.pos hR
  have hp := Count.pos hP
  have hm : (cross G R P:ℝ) ≤ z^8 * sz R * sz P := by
    unfold density at hd
    rw [he,mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp hd
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (ξ/4)/z)
    (by norm_num : (1:ℝ)/2 < 1)
  have h₁ : z*(1/2)^k ≤ ξ/4 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hz).mp hk).le
  rcases Peel.iterate hr hp hξ k h₁ hz hz' (Finset.Subset.refl _) (Finset.Subset.refl _) hm with
    ⟨A,B,ha,hb,hA,hB,hlim⟩|⟨S,hs,hlo,hhi,hpriv⟩
  · refine .inl ⟨A,B,ha,hb,by rwa [Count.sub ha],by rwa [Count.sub hb],hlim,?_⟩
    have h₁ : sz R/2 ≤ sz A := by nlinarith
    have h₂ : sz P/2 ≤ sz B := by nlinarith
    have ha' : 0 < sz A := by linarith
    have hb' : 0 < sz B := by linarith
    rw [density,div_le_iff₀ (by positivity)]
    exact hlim.trans (by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) ha'.le) hξ.le])
  · refine .inr ⟨S,hs,le_trans ?_ hlo,hhi,?_⟩
    · have hpow : z^2 = q^((1:ℝ)/4) := by
        unfold z
        rw [← Real.rpow_mul_natCast hq.le]
        norm_num
      rw [neg_div,Real.rpow_neg hq.le,← hpow]
      exact le_of_eq (by ring)
    · intro v hv
      exact (hpriv v hv).trans_eq (congrArg sz (Finset.filter_congr_decidable ..))

end SixVertexEH
end
end

-- Source Uniform.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Uniform
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

/-- Swapping a fresh value with a coordinate is an involution. -/
theorem resample (i : ι) (g : (∀ j, A j) → ℝ) :
    (𝔼 f, g f) = 𝔼 f, 𝔼 x : A i, g (Function.update f i x) := by
  let e := fun p : (∀ j, A j) × A i => (Function.update p.1 i p.2,p.1 i)
  have he : Function.Involutive e := by
    rintro ⟨f,x⟩
    simp [e,Function.update_idem]
  have h := Fintype.expect_bijective e he.bijective
    (fun p => g (Function.update p.1 i p.2)) (fun p => g p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

theorem single (i : ι) (g : A i → ℝ) :
    (𝔼 f : ∀ j, A j, g (f i)) = 𝔼 x, g x := by
  simpa only [Function.update_self,Fintype.expect_const] using resample (A := A) i (fun f => g (f i))

theorem pair {i j : ι} (hne : i ≠ j) (g : A i → A j → ℝ) :
    (𝔼 f : ∀ k, A k, g (f i) (f j)) = 𝔼 x, 𝔼 y, g x y := by
  rw [resample i]
  simp only [Function.update_self,Function.update_of_ne hne.symm]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun x _ => single j (g x))

theorem onSet {V : Type} (X : Finset V) (g : V → ℝ) :
    (𝔼 x : X, g x.val) = 𝔼 x ∈ X, g x := by
  rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,Fintype.card_coe]
  rw [← Finset.sum_attach X g]
  rfl

theorem mass {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (𝔼 x, if p x then (1:ℝ) else 0) = sz (Finset.univ.filter p) / Fintype.card V := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [sz]

theorem fraction {V : Type} (X : Finset V) (p : V → Prop) [DecidablePred p] :
    (𝔼 x : X, if p x.val then (1:ℝ) else 0) = sz (X.filter p) / sz X := by
  rw [onSet X (fun x => if p x then (1:ℝ) else 0),Finset.expect_eq_sum_div_card]
  simp [sz]

end SixVertexEH.Uniform
end
end

-- Source Separate.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cells
variable {U V : Type} {G : SimpleGraph V} {R Z P : Finset V} {m r : ℕ} {θ : ℝ}

/-- Columns on which the two rows differ. -/
def diff (G : SimpleGraph V) (P : Finset V) (x y : V) : Finset V :=
  P.filter fun v => ¬ (G.Adj x v ↔ G.Adj y v)

def near (G : SimpleGraph V) (P : Finset V) (θ : ℝ) (x y : V) : Prop :=
  sz (diff G P x y) ≤ θ*sz P

def ball (G : SimpleGraph V) (P : Finset V) (θ : ℝ) (Z : Finset V) (x : V) : Finset V :=
  Z.filter (near G P θ x)

theorem homWitness [Fintype V] (K : SimpleGraph V) (r : ℕ) (h : r ≤ homNum K) :
    ∃ I : Finset V, I.card = r ∧ (K.IsClique I ∨ K.IsIndepSet I) := by
  have step (H : SimpleGraph V) (hr : r ≤ H.cliqueNum) :
      ∃ I : Finset V, I.card = r ∧ H.IsClique I := by
    obtain ⟨C,hC⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨I,hI,hc⟩ := Finset.exists_subset_card_eq (hr.trans_eq hC.card_eq.symm)
    exact ⟨I,hc,fun _ ha _ hb => hC.isClique (hI ha) (hI hb)⟩
  rcases le_max_iff.mp h with h|h
  · obtain ⟨I,hi,hI⟩ := step Kᶜ (by rwa [cliqueNum_compl])
    exact ⟨I,hi,.inr (by simpa using hI)⟩
  · obtain ⟨I,hi,hI⟩ := step K h
    exact ⟨I,hi,.inl hI⟩


theorem hitRange (f : Fin m → Z) (hR : ∀ y ∈ R, ∃ i, (f i).val = y)
    (h : r ≤ homOn G R) : DrawHit G Z m r f := by
  obtain ⟨I,hI,hc⟩ := homWitness (subgraphOn G R) r h
  let i : R ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨I.map i,by rwa [Finset.card_map],?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact hR _ v.property
  · rcases hc with hc|hc
    · left
      intro x hx y hy hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
      exact hc hv hw (fun h => hn (congrArg _ h))
    · right
      intro x hx y hy hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
      exact hc hv hw (fun h => hn (congrArg _ h))

/-- Contribution of a pair of draw positions, ignoring the diagonal. -/
def penalty (G : SimpleGraph V) (P : Finset V) (θ : ℝ) (Z : Finset V) (m : ℕ)
    (f : Fin m → Z) (i j : Fin m) : ℝ :=
  if i = j then 0 else if near G P θ (f i).val (f j).val then 1 else 0

theorem pairMean (hz : Z.Nonempty) (hm : 0 < m)
    (hsmall : ∀ x ∈ Z, sz (ball G P θ Z x) < sz Z / (4*(m:ℝ)^2))
    (i j : Fin m) :
    (𝔼 f, penalty G P θ Z m f i j) ≤ 1/(4*(m:ℝ)^2) := by
  have : Nonempty Z := hz.to_subtype
  by_cases hij : i = j
  · simp only [penalty,ite_eq_left hij,Fintype.expect_const];positivity
  let g (x y : Z) : ℝ := if near G P θ x.val y.val then 1 else 0
  simp only [penalty,ite_eq_right hij]
  rw [Uniform.pair (A := fun _ : Fin m => Z) hij g]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  have h := hsmall _ x.property
  have hp := Count.pos hz
  rw [show (𝔼 y, g x y) = sz (ball G P θ Z x.val)/sz Z from Uniform.fraction _ (near G P θ x.val)]
  rw [div_le_iff₀ hp]
  exact h.le.trans_eq (by ring)

theorem separated (hz : Z.Nonempty) (hm : 0 < m) (hθ : 0 ≤ θ)
    (hsmall : ∀ x ∈ Z, sz (ball G P θ Z x) < sz Z / (4*(m:ℝ)^2))
    (hh : 2*hitCount G Z m r < Z.card^m) :
    ∃ R ⊆ Z, R.card = m ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ near G P θ x y) ∧
      homOn G R < r := by
  have : Nonempty Z := hz.to_subtype
  let good (f : Fin m → Z) : ℝ := if DrawHit G Z m r f then 1 else 0
  let cost (f : Fin m → Z) := ∑ i, ∑ j, penalty G P θ Z m f i j
  have h₁ : (𝔼 f, good f) < 1/2 := by
    unfold good
    rw [Uniform.mass,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    change (hitCount G Z m r:ℝ) / (↑(Z.card^m):ℝ) < 1/2
    have hZ := Finset.card_pos.mpr hz
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [one_mul,mul_comm]
    exact_mod_cast hh
  have h₂ : (𝔼 f, cost f) ≤ 1/4 := by
    unfold cost
    simp only [Finset.expect_sum_comm]
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => pairMean hz hm hsmall i j))) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  have h₃ : (𝔼 f, (good f + cost f)) < 1 := by
    rw [Finset.expect_add_distrib]
    linarith
  obtain ⟨f,_,hf⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₃
  have hnn (i j) : 0 ≤ penalty G P θ Z m f i j := by
    unfold penalty
    split
    · exact le_rfl
    split <;> norm_num
  have hcost : 0 ≤ cost f := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
  have hn : ¬ DrawHit G Z m r f := by
    intro h
    have he : good f = 1 := by simp [good,h]
    linarith
  have he : good f = 0 := by simp [good,hn]
  have hs (i j) (hij : i ≠ j) : ¬ near G P θ (f i).val (f j).val := by
    intro hc
    have ht : penalty G P θ Z m f i j ≤ cost f :=
      (Finset.single_le_sum (f := penalty G P θ Z m f i) (fun k _ => hnn i k)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, penalty G P θ Z m f k l)
          (fun k _ => Finset.sum_nonneg fun l _ => hnn k l) (Finset.mem_univ i))
    simp [penalty,hij,hc] at ht
    linarith
  let g (i) := (f i).val
  have hi : Function.Injective g := by
    intro i j h
    by_contra hij
    apply hs i j hij
    change near G P θ (g i) (g j)
    rw [h]
    simpa [near,diff,sz] using mul_nonneg hθ (Count.nn P)
  let R := Finset.univ.image g
  have hR (x) (hx : x ∈ R) : ∃ i, (f i).val = x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,rfl⟩
  refine ⟨R,?_,by simp [R,Finset.card_image_of_injective _ hi],?_,
    lt_of_not_ge (fun h => hn (hitRange f hR h))⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := hR x hx
    exact (f i).property
  · intro x hx y hy hne
    obtain ⟨i,rfl⟩ := hR x hx
    obtain ⟨j,rfl⟩ := hR y hy
    exact hs i j (fun h => hne (congrArg g h))

end SixVertexEH.Cells
end
end

-- Source Pins.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Cells
variable {U V W : Type} {G : SimpleGraph V} {R Z P : Finset V}
  {m k : ℕ} {D u θ : ℝ}

/-- Reduce the number of unseparated pairs by selecting the best new column. -/
theorem reduce (hp : P.Nonempty) (I : Finset W) (A : W → Finset V)
    (ha : ∀ i ∈ I, A i ⊆ P ∧ θ*sz P ≤ sz (A i)) :
    ∃ p ∈ P, sz (I.filter fun i => p ∉ A i) ≤ (1-θ)*sz I := by
  let f (p) (i) : ℝ := if p ∉ A i then 1 else 0
  have hi (i) (hi : i ∈ I) : ∑ p ∈ P, f p i ≤ sz P - θ*sz P := by
    have he : P.filter (fun p => p ∉ A i) = P \ A i := by ext; simp
    have hh : ∑ p ∈ P, f p i = sz (P \ A i) := by
      rw [← he]
      simp only [f,Finset.sum_boole,sz]
    rw [hh,Count.sub (ha i hi).1]
    exact sub_le_sub_left (ha i hi).2 _
  obtain ⟨p,hp',h⟩ := Average.atMost (fun p => ∑ i ∈ I, f p i) hp
  have hh : sz (I.filter (fun i => p ∉ A i)) = ∑ i ∈ I, f p i := by
    simp only [f,Finset.sum_boole,sz]
  refine ⟨p,hp',?_⟩
  rw [hh]
  apply le_of_mul_le_mul_left _ (Count.pos hp)
  rw [Finset.sum_comm] at h
  exact h.trans ((Finset.sum_le_sum hi).trans_eq (by simp [sz]; ring))

theorem pins (hp : P.Nonempty) (ht : θ ≤ 1) (I : Finset W) (A : W → Finset V)
    (ha : ∀ i ∈ I, A i ⊆ P ∧ θ*sz P ≤ sz (A i))
    (k : ℕ) (h : (1-θ)^k * sz I < 1) :
    ∃ Q ⊆ P, Q.card ≤ k ∧ ∀ i ∈ I, ∃ p ∈ Q, p ∈ A i := by
  induction k generalizing I with
  | zero =>
    rw [pow_zero,one_mul] at h
    have hs : I.card < 1 := by unfold sz at h;exact_mod_cast h
    have he := Finset.card_eq_zero.mp (show I.card = 0 by omega)
    exact ⟨∅,Finset.empty_subset _,by simp,by simp [he]⟩
  | succ k ih =>
    obtain ⟨p,hp',h₁⟩ := reduce hp I A ha
    let J := I.filter fun i => p ∉ A i
    have hj : (1-θ)^k * sz J < 1 := by
      refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (sub_nonneg.mpr ht) k)).trans_lt ?_
      rwa [← mul_assoc,← pow_succ]
    obtain ⟨Q,hq,hc,hQ⟩ := ih J (fun i hi => ha i (Finset.mem_filter.mp hi).1) hj
    refine ⟨insert p Q,Finset.insert_subset hp' hq,
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ hc),?_⟩
    intro i hi
    by_cases h : p ∈ A i
    · exact ⟨p,Finset.mem_insert_self ..,h⟩
    obtain ⟨q,hq,hq'⟩ := hQ i (Finset.mem_filter.mpr ⟨hi,h⟩)
    exact ⟨q,Finset.mem_insert_of_mem hq,hq'⟩

theorem shrinkMarker {R' P' : Finset V} {e r : V} (hm : Marker G R P e r) (hr : R' ⊆ R)
    (hp : P' ⊆ P) : Marker G R' P' e r := by
  obtain ⟨hd,he,he',hv,hv',ha,hb,hc,hh,hh'⟩ := hm
  exact ⟨Disjoint.mono hr hp hd,fun h => he (hr h),fun h => he' (hp h),fun h => hv (hr h),
    fun h => hv' (hp h),ha,fun _ hy => hb _ (hp hy),fun _ hy => hc _ (hr hy),
    fun _ hy => hh _ (hr hy),fun _ hy => hh' _ (hp hy)⟩

theorem encode (hp : P.Nonempty) (ht : θ ≤ 1) (hc : R.card = m)
    (hs : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ near G P θ x y)
    (h : (1-θ)^k * (m:ℝ)^2 < 1) :
    ∃ Q ⊆ P, Q.card ≤ k ∧ (traces G R Q).card = m := by
  let I := (R ×ˢ R).filter (fun p => p.1 ≠ p.2)
  let A := fun p : V × V => diff G P p.1 p.2
  have ha : ∀ i ∈ I, A i ⊆ P ∧ θ*sz P ≤ sz (A i) := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hi
    exact ⟨Finset.filter_subset _ _,le_of_not_ge (hs _ hx _ hy hn)⟩
  have hI : sz I ≤ (m:ℝ)^2 := by
    exact (Count.mono (Finset.filter_subset ..)).trans_eq (by simp [sz,hc,sq])
  obtain ⟨Q,hq,hc',hQ⟩ := pins hp ht I A ha k
    ((mul_le_mul_of_nonneg_left hI (pow_nonneg (sub_nonneg.mpr ht) _)).trans_lt h)
  refine ⟨Q,hq,hc',?_⟩
  have hin : Set.InjOn (fun x => trace G x Q) (R : Set V) := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨p,hp,hp'⟩ := hQ (x,y)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hn⟩)
    change trace G x Q = trace G y Q at he
    have h₁ : p ∈ trace G x Q ↔ p ∈ trace G y Q := by rw [he]
    simp [trace,hp] at h₁
    exact (Finset.mem_filter.mp hp').2 h₁
  exact (Finset.card_image_of_injOn hin).trans hc

/-- A uniform threshold for logarithmic separation, obtained from the same
decay estimate as the sampling lemma at twice its exponent. -/
theorem scales (hd : 1 ≤ D) (hu : u = 1/(8*D)) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ (m:ℝ)^(-u) ≤ 1 ∧
      ∃ k : ℕ, (1-(m:ℝ)^(-u))^k*(m:ℝ)^2 < 1 ∧
        (2+(k:ℝ)+(m:ℝ)^u)^D < (m:ℝ) := by
  have hd' : 0 < D := by linarith
  have hu' : 0 < u := by rw [hu];positivity
  have hle : 2*u ≤ 1 := by rw [hu];field_simp;linarith
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Draws.scale (by positivity : 0 < 2*u) hle,
    ht.eventually_gt_atTop ((4:ℝ)^D)] with m h hm
  change (4:ℝ)^D < (m:ℝ)^((3:ℝ)/4) at hm
  obtain ⟨hp,_,ht,hk,_⟩ := h
  rw [show -(2*u)/2 = -u by ring] at ht hk
  refine ⟨hp,ht,_,hk,?_⟩
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hp
  have hm₀ : 0 < (m:ℝ) := by positivity
  have h₁ := Real.one_le_rpow hm₁ (by positivity : 0 ≤ 2*u)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hm₁ (show u ≤ 2*u by linarith)
  have h₃ : ((⌊(m:ℝ)^(2*u)⌋₊/4:ℕ):ℝ) ≤ (m:ℝ)^(2*u) :=
    (Nat.cast_le.mpr (Nat.div_le_self ..)).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ (4*(m:ℝ)^(2*u))^D := Real.rpow_le_rpow (by positivity) (by linarith) hd'.le
    _ = (4:ℝ)^D * (m:ℝ)^((1:ℝ)/4) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hm₀.le,
        show 2*u*D = 1/4 by rw [hu];field_simp;ring]
    _ < (m:ℝ)^((3:ℝ)/4) * (m:ℝ)^((1:ℝ)/4) := mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by rw [← Real.rpow_add hm₀];norm_num

/-- Every sufficiently large residual in the marked set contains a large ball
provided the sampling alternative fails. -/
theorem cluster {H : SimpleGraph U} (htrace : TraceCondition H D) (hu : u = 1/(8*D)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Avoids G H → ∀ (R P : Finset (Fin n)) e r, Marker G R P e r → P.Nonempty →
      ∀ Z ⊆ R, Z.Nonempty →
        ¬ RestrictionIn G Z ((m:ℝ)^(-u/2)) (sz Z / (m:ℝ)^2) →
        ∃ x ∈ Z, sz Z / (4*(m:ℝ)^2) ≤ sz (ball G P ((m:ℝ)^(-u)) Z x) := by
  have hd := htrace.1
  have hd' : 0 < D := by linarith
  have hu' : 0 < u := by rw [hu];positivity
  have hu₁ : u ≤ 1 := by rw [hu];field_simp;linarith
  obtain ⟨m₁,h₁⟩ := eventually_atTop.1 (scales hd hu)
  obtain ⟨m₂,h₂⟩ := lem_3_4 u ⟨hu',hu₁⟩
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨hp,ht,k,hk,hk'⟩ := h₁ m ((le_max_left ..).trans hm)
  refine ⟨hp,?_⟩
  intro n G hf R P e r hmark hP Z hz hz' hno
  by_contra! h
  obtain ⟨X,hX,hc,hs,hhom⟩ :=
    separated hz' hp (by positivity) h (h₂ m ((le_max_right ..).trans hm) n G Z hz' hno)
  obtain ⟨Q,hq,hQ,hc'⟩ := encode hP ht hc hs hk
  have hlim := htrace.2 n G hf X Q e r (shrinkMarker hmark (hX.trans hz) hq)
  have h₁ : (homOn G X:ℝ) ≤ (m:ℝ)^u :=
    (Nat.cast_le.mpr hhom.le).trans (Nat.floor_le (by positivity))
  have h₂ : sz Q ≤ (k:ℝ) := Nat.cast_le.mpr hQ
  rw [show sz (traces G X Q) = m by rw [sz,hc']] at hlim
  apply hk'.not_ge
  exact hlim.trans (Real.rpow_le_rpow (by have := Count.nn Q; positivity)
    (by linarith) hd'.le)

end SixVertexEH.Cells
end
end

-- Source Pack.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Cells
variable {V : Type} {G : SimpleGraph V} {R P Z : Finset V}
  {m s w T : ℕ} {θ : ℝ}

def Tight (G : SimpleGraph V) (P : Finset V) (θ : ℝ) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, sz (diff G P a b) ≤ 2*θ*sz P

theorem diameter {C : Finset V} {x : V} (h : C ⊆ ball G P θ Z x) : Tight G P θ C := by
  intro a ha b hb
  have h₁ : near G P θ x a := (Finset.mem_filter.mp (h ha)).2
  have h₂ : near G P θ x b := (Finset.mem_filter.mp (h hb)).2
  have hs : diff G P a b ⊆ diff G P x a ∪ diff G P x b := by
    intro y hy
    simp only [diff,Finset.mem_filter,Finset.mem_union] at hy ⊢
    tauto
  unfold near at h₁ h₂
  linarith [(Count.mono hs).trans (Count.unionBound ..)]

/-- Group the rows into disjoint equal-sized cells until at least half the
original set is covered. -/
theorem pack (R : Finset V) (s : ℕ) (hs : 0 < s) (b : ℝ)
    (h : ∀ Z ⊆ R, b < sz Z → ∃ C ⊆ Z, C.card = s ∧ Tight G P θ C) :
    ∃ F : Finset (Finset V), sz R - b ≤ sz F * s ∧
      (∀ C ∈ F, C ⊆ R ∧ C.card = s ∧ Tight G P θ C) ∧
      (F : Set (Finset V)).PairwiseDisjoint id := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hh : b < sz R
    swap
    · exact ⟨∅,by simpa [sz] using sub_nonpos.mpr (not_lt.mp hh),by simp,by simp⟩
    obtain ⟨C,hc,hc',ht⟩ := h R (Finset.Subset.refl _) hh
    have hne := Finset.card_pos.mp (show 0 < C.card by omega)
    have hx : R \ C ⊂ R := by
      apply Finset.sdiff_subset.ssubset_of_ne
      obtain ⟨x,hx⟩ := hne
      intro e
      exact (Finset.mem_sdiff.mp ((show R ⊆ R \ C from e.ge) (hc hx))).2 hx
    obtain ⟨F,hF,hcF,hd⟩ := ih (R \ C) hx (fun Y hY => h Y (hY.trans hx.1))
    have hdis (D) (hD : D ∈ F) : Disjoint C D :=
      Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ((hcF D hD).1 hb)).2 ha
    have hnot : C ∉ F := by
      obtain ⟨x,hx⟩ := hne
      exact fun h => Finset.disjoint_left.mp (hdis _ h) hx hx
    refine ⟨insert C F,?_,?_,?_⟩
    · have he : sz (insert C F) = sz F + 1 := by simp [sz,hnot]
      rw [Count.sub hc,show sz C = s by rw [sz,hc']] at hF
      rw [he]
      linarith
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl|hD
      · exact ⟨hc,hc',ht⟩
      · exact ⟨(hcF _ hD).1.trans hx.1,(hcF _ hD).2⟩
    · rw [Finset.coe_insert]
      exact hd.insert (fun D hD _ => hdis D hD)

/-- Pins for one tooth are all vertices in the other teeth. -/
def other (B : Fin T → Finset V) (i : Fin T) : Finset V :=
  (Finset.univ.erase i).biUnion B

theorem memOther {B : Fin T → Finset V} {i j : Fin T} {x : V} (h : i ≠ j) (hx : x ∈ B j) :
    x ∈ other B i :=
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩,hx⟩

theorem otherSize {B : Fin T → Finset V} (hB : ∀ i, (B i).card = w) (i : Fin T) :
    sz (other B i) ≤ (T:ℝ)*w := by
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, sz (B j) := Count.biBound ..
    _ ≤ ∑ j, sz (B j) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset ..) (fun _ _ _ => Count.nn _)
    _ = _ := by simp [sz,hB]

theorem marker [Fintype V] {B : Fin T → Finset V} {e : Fin T → V} {r : V}
    (ht : 2 ≤ T) (hc : RootedComb Gᶜ Finset.univ B e r w) (i : Fin T) :
    (other B i).Nonempty ∧ Marker G (B i) (other B i) (e i) r := by
  obtain ⟨⟨hB,hd⟩,⟨_,he⟩,_,hr⟩ := hc
  have hh (x : V) (hx : x ∈ other B i) : ∃ j, i ≠ j ∧ x ∈ B j := by
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j,(Finset.mem_erase.mp hj).1.symm,hx⟩
  have hne : (other B i).Nonempty := by
    have hi : Nontrivial (Fin T) := Fin.nontrivial_iff_two_le.mpr ht
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨x,hx⟩ := (hB j).2.1
    exact ⟨x,memOther hj.symm hx⟩
  have hs (j) : EmptyTo G r (B j) := fun x hx => ((G.compl_adj ..).mp ((hr j).2.2.2.2 x hx)).2
  refine ⟨hne,Finset.disjoint_left.mpr ?_,(he i i).1,?_,(hr i).2.2.2.1,?_,?_,?_,?_,hs i,?_⟩
  · intro x ha hb
    obtain ⟨j,hj,hx⟩ := hh x hb
    exact Finset.disjoint_left.mp (hd hj) ha hx
  · intro h
    obtain ⟨j,_,hx⟩ := hh _ h
    exact (he i j).1 hx
  · intro h
    obtain ⟨j,_,hx⟩ := hh _ h
    exact (hr j).2.2.2.1 hx
  · by_contra h
    exact (hr i).2.2.1 ((G.compl_adj ..).mpr ⟨(hr i).2.1,fun h' => h h'.symm⟩)
  · intro x hx
    obtain ⟨j,hj,hx⟩ := hh x hx
    by_contra h
    exact hj (((he i j).2 x hx).mp ((G.compl_adj ..).mpr
      ⟨fun h' => (he i j).1 (h'.symm ▸ hx),h⟩))
  · intro x hx
    exact ((G.compl_adj ..).mp (((he i i).2 x hx).mpr rfl)).2
  · intro x hx
    obtain ⟨j,_,hx⟩ := hh x hx
    exact hs j x hx

end SixVertexEH.Cells
end
end

-- Source Spread.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cells
variable {V I : Type} {G : SimpleGraph V} {C E P : Finset V} {s : ℕ}

def flip (p q : Prop) : ℝ := if (p ↔ q) then 0 else 1

theorem tri (p q r : Prop) : flip p r ≤ flip p q + flip q r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> norm_num [flip,hp,hq,hr]

theorem diffSum (G : SimpleGraph V) (E : Finset V) (x y : V) :
    sz (diff G E x y) = ∑ z ∈ E, flip (G.Adj x z) (G.Adj y z) := by
  unfold diff sz flip
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl (fun i _ => by rw [ite_not])

def spread (G : SimpleGraph V) (C E : Finset V) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C, sz (diff G E x y)

theorem spreadNN (G : SimpleGraph V) (C E : Finset V) :
    0 ≤ spread G C E :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Count.nn _))

theorem spreadBound {θ : ℝ} (ht : Tight G P θ C) :
    spread G C P ≤ sz C^2*(2*θ*sz P) := by
  refine (Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ht x hx y hy))).trans_eq ?_
  simp [sz,sq,mul_assoc]

theorem spreadSum (G : SimpleGraph V) (C : Finset V) (t : Finset I) (A : I → Finset V)
    (hd : (t : Set I).PairwiseDisjoint A) (ha : ∀ i ∈ t, A i ⊆ P) :
    ∑ i ∈ t, spread G C (A i) ≤ spread G C P := by
  unfold spread
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  simp only [diffSum]
  rw [← Finset.sum_biUnion hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    exact ha i hi hz
  · intro z _ _
    unfold flip
    split <;> norm_num

/-- Minority edges of the rectangle relative to one of the two constant colors. -/
def minority (G : SimpleGraph V) (C E : Finset V) : ℝ :=
  min (cross G C E:ℝ) (sz C * sz E - cross G C E)

theorem minorityNN (G : SimpleGraph V) (C E : Finset V) : 0 ≤ minority G C E := by
  refine le_min (by positivity) (sub_nonneg.mpr ?_)
  exact Count.upper (fun _ _ => Count.mono (Count.traceSub ..))

theorem minorityLe (G : SimpleGraph V) (C E : Finset V) (p : Prop) :
    minority G C E ≤ ∑ a ∈ C, ∑ b ∈ E, flip p (G.Adj a b) := by
  have he : (cross G C E:ℝ) = ∑ a ∈ C, ∑ b ∈ E, if G.Adj a b then (1:ℝ) else 0 := by
    simp [Count.sumDegree,Finset.sum_boole,degIn,trace]
  unfold minority
  by_cases h : p
  · refine (min_le_right ..).trans_eq ?_
    have h₁ (a b : V) :
        flip p (G.Adj a b) = 1 - (if G.Adj a b then (1:ℝ) else 0) := by
      by_cases ha : G.Adj a b <;> simp [flip,ha,h]
    simp only [he,h₁,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,sz]
  · refine (min_le_left ..).trans_eq ?_
    have h₁ (a b : V) :
        flip p (G.Adj a b) = if G.Adj a b then 1 else 0 := by
      by_cases ha : G.Adj a b <;> simp [flip,ha,h]
    simp only [he,h₁]

theorem costAt (G : SimpleGraph V) (C E : Finset V) (x y : V) :
    minority G C E ≤ sz E * (∑ a ∈ C, flip (G.Adj x y) (G.Adj a y)) +
      ∑ b ∈ E, sz (diff G C y b) := by
  have h := Finset.sum_le_sum (s := C) (fun a _ =>
    Finset.sum_le_sum (s := E) (fun b _ => tri (G.Adj x y) (G.Adj a y) (G.Adj a b)))
  refine (minorityLe G C E (G.Adj x y)).trans (h.trans_eq ?_)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,diffSum,show sz E = E.card from rfl,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by
    rw [G.adj_comm a y,G.adj_comm a b]))

theorem crossError (G : SimpleGraph V) (hc : sz C = s) (he : sz E = s) (hs : 0 < (s:ℝ)) :
    (s:ℝ)*minority G C E ≤ spread G C E + spread G E C := by
  have h (x : V) :
      sz E * minority G C E ≤ sz E * (∑ a ∈ C, sz (diff G E x a)) + spread G E C := by
    have hh := Finset.sum_le_sum (s := E) (fun y _ => costAt G C E x y)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm] at hh
    simpa only [diffSum,spread,show sz E = E.card from rfl] using hh
  have h' := Finset.sum_le_sum (s := C) (fun x _ => h x)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at h'
  change sz C*(sz E * minority G C E) ≤ sz E * spread G C E + sz C * spread G E C at h'
  rw [hc,he,← mul_add] at h'
  exact le_of_mul_le_mul_left h' hs

end SixVertexEH.Cells
end
end

-- Source Choice.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.Cells
variable {V : Type} {G : SimpleGraph V} {w T s : ℕ} {θ : ℝ}
  {B : Fin T → Finset V} {F : Fin T → Finset (Finset V)}

structure Packing (G : SimpleGraph V) (B : Fin T → Finset V) (F : Fin T → Finset (Finset V))
    (w s : ℕ) (θ : ℝ) : Prop where
  length : 0 < (w:ℝ)
  width : 0 < (s:ℝ)
  nonneg : 0 ≤ θ
  card : ∀ i, (B i).card = w
  dis : Pairwise (fun i j => Disjoint (B i) (B j))
  large : ∀ i, (w:ℝ)/2 ≤ sz (F i)*s
  cells : ∀ i, ∀ C ∈ F i, C ⊆ B i ∧ C.card = s ∧ Tight G (other B i) θ C
  sep : ∀ i, (F i : Set (Finset V)).PairwiseDisjoint id

theorem Packing.nonempty (h : Packing G B F w s θ) (i : Fin T) : Nonempty (F i) := by
  apply Finset.Nonempty.to_subtype
  apply Count.nonempty
  have hp := h.large i
  nlinarith [h.length,h.width]

theorem oneTooth (h : Packing G B F w s θ) (i : Fin T) (C : F i) :
    ∑ j ∈ Finset.univ.erase i, (𝔼 E : F j, spread G C.val E.val) ≤
      4*θ*T*(s:ℝ)^3 := by
  have hw := h.length
  have hs := h.width
  have ht := h.nonneg
  have h₁ (j : Fin T) : (𝔼 E : F j, spread G C.val E.val) ≤
      (2*s/(w:ℝ))*spread G C.val (B j) := by
    rw [Uniform.onSet _ (spread G C.val),Finset.expect_eq_sum_div_card]
    have hne := h.nonempty j
    have hp : 0 < ((F j).card:ℝ) := Count.pos (Finset.nonempty_iff_ne_empty.mpr
      (fun e => by obtain ⟨E,hE⟩ := hne; rw [e] at hE; simp at hE))
    rw [div_le_iff₀ hp]
    have hb := spreadSum G C.val (F j) id (h.sep j) (fun E hE => (h.cells j E hE).1)
    refine hb.trans ?_
    have hl : 1 ≤ 2*s/(w:ℝ)*sz (F j) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hw]
      linarith [h.large j]
    exact (le_mul_of_one_le_left (spreadNN ..) hl).trans_eq (by unfold sz; ring)
  have h₂ : ∑ j ∈ Finset.univ.erase i, spread G C.val (B j) ≤ spread G C.val (other B i) :=
    spreadSum _ _ _ _ (fun _ _ _ _ hij => h.dis hij)
      (fun j hj _ hx => memOther (Finset.mem_erase.mp hj).1.symm hx)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [← Finset.mul_sum]
  have hc := h.cells i C.val C.property
  calc
    _ ≤ 2*s/(w:ℝ) * (sz C.val^2*(2*θ*sz (other B i))) :=
      mul_le_mul_of_nonneg_left (h₂.trans (spreadBound hc.2.2)) (by positivity)
    _ ≤ 2*s/(w:ℝ) * ((s:ℝ)^2*(2*θ*((T:ℝ)*w))) := by
      rw [show sz C.val = s by rw [sz,hc.2.1]]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (otherSize h.card i) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by field_simp;ring

theorem simultaneous (h : Packing G B F w s θ) :
    ∃ C : Fin T → Finset V, (∀ i, C i ⊆ B i ∧ (C i).card = s) ∧
      Pairwise (fun i j => density G (C i) (C j) ≤ 8*(T:ℝ)^2*θ ∨
        1-8*(T:ℝ)^2*θ ≤ density G (C i) (C j)) := by
  let : ∀ i, Nonempty (F i) := h.nonempty
  let cost (f : ∀ i, F i) := ∑ i, ∑ j ∈ Finset.univ.erase i, spread G (f i).val (f j).val
  have ht : (𝔼 f, cost f) ≤ 4*θ*(T:ℝ)^2*(s:ℝ)^3 := by
    simp only [cost,Finset.expect_sum_comm]
    refine le_trans (b := ∑ _i : Fin T, 4*θ*T*(s:ℝ)^3) (Finset.sum_le_sum ?_) ?_
    · intro i _
      have he (j) (hj : j ∈ Finset.univ.erase i) :
          (𝔼 f : ∀ i, F i, spread G (f i).val (f j).val) =
          𝔼 D : F i, 𝔼 E : F j, spread G D.val E.val :=
        Uniform.pair (A := fun i => ↥(F i)) (Finset.mem_erase.mp hj).1.symm
          (fun D E => spread G D.val E.val)
      rw [Finset.sum_congr rfl he,← Finset.expect_sum_comm]
      exact Finset.expect_le Finset.univ_nonempty (fun C _ => oneTooth h i C)
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_of_eq (by ring)
  obtain ⟨f,_,hf⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty ht
  let C := fun i => (f i).val
  have hc (i) := h.cells i _ (f i).property
  have he (i) : sz (C i) = s := by rw [sz,(hc i).2.1]
  have hb (i j) (hij : i ≠ j) : spread G (C i) (C j) ≤ 4*θ*(T:ℝ)^2*(s:ℝ)^3 := by
    refine le_trans ?_ hf
    unfold cost
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ∑ j ∈ Finset.univ.erase i, spread G (C i) (C j))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => spreadNN ..)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => spread G (C i) (C j)) (fun _ _ => spreadNN ..)
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  refine ⟨C,fun i => ⟨(hc i).1,(hc i).2.1⟩,?_⟩
  intro i j hij
  have hs := h.width
  have hmin : minority G (C i) (C j) ≤ 8*(T:ℝ)^2*θ*((s:ℝ)*s) := by
    apply le_of_mul_le_mul_left _ hs
    linarith [crossError G (he i) (he j) hs,hb i j hij,hb j i hij.symm]
  rw [density,he,he]
  rw [minority,he,he] at hmin
  rcases min_le_iff.mp hmin with ha|ha
  · exact .inl ((div_le_iff₀ (by positivity)).mpr ha)
  · exact .inr ((le_div_iff₀ (by positivity)).mpr (by linarith))

end SixVertexEH.Cells

namespace SixVertexEH
variable {V : Type}
/-- Lemma 4.2. Equal-size parts of each tooth are nearly homogeneous pairwise
unless a large restricted set already exists. The threshold for m precedes T and w. -/
theorem lem_4_2 [Fintype V] (H : SimpleGraph V) (D : ℝ) (ha : TraceCondition H D) :
    let u := 1 / (8 * D)
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H →
    ∀ T : ℕ, 2 ≤ T → ∀ (w : ℕ) (B : Fin T → Finset (Fin n)) (e : Fin T → Fin n) (r : Fin n),
    RootedComb Gᶜ Finset.univ B e r w → (∀ i, (B i).card = w) →
    RestrictionIn G Finset.univ ((m : ℝ) ^ (-u / 2)) ((w : ℝ) / (2 * (m : ℝ) ^ 2)) ∨
    ∃ (s : ℕ) (C : Fin T → Finset (Fin n)), (w : ℝ) / (8 * (m : ℝ) ^ 2) ≤ (s : ℝ) ∧
      (∀ i, C i ⊆ B i ∧ (C i).card = s) ∧
      Pairwise (fun i j => density G (C i) (C j) ≤ 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ∨
        1 - 8 * (T : ℝ) ^ 2 * (m : ℝ) ^ (-u) ≤ density G (C i) (C j)) := by
  let u := 1/(8*D)
  obtain ⟨m₀,h⟩ := Cells.cluster ha (show u = _ from rfl)
  refine ⟨m₀,?_⟩
  intro m hm n G hf T hT w B e r hcomb hB
  by_cases hr : RestrictionIn G Finset.univ ((m:ℝ)^(-u/2)) ((w:ℝ)/(2*(m:ℝ)^2))
  · exact .inl hr
  right
  obtain ⟨hm',hh⟩ := h m hm
  have h₀ : 0 < w := by
    let i : Fin T := ⟨0,by omega⟩
    exact (Finset.card_pos.mpr (hcomb.1.1 i).2.1).trans_eq (hB i)
  let θ := (m:ℝ)^(-u)
  let s := ⌈(w:ℝ)/(8*(m:ℝ)^2)⌉₊
  have hs : (w:ℝ)/(8*(m:ℝ)^2) ≤ (s:ℝ) := Nat.le_ceil _
  have hsp : 0 < (s:ℝ) := (by positivity : 0 < (w:ℝ)/(8*(m:ℝ)^2)).trans_le hs
  have hpack (i : Fin T) (Z : Finset (Fin n)) (hz : Z ⊆ B i) (hbig : (w:ℝ)/2 < sz Z) :
      ∃ C ⊆ Z, C.card = s ∧ Cells.Tight G (Cells.other B i) θ C := by
    have hn : ¬ RestrictionIn G Z ((m:ℝ)^(-u/2)) (sz Z / (m:ℝ)^2) := by
      rintro ⟨Y,_,hy,ht⟩
      apply hr
      refine ⟨Y,Finset.subset_univ _,le_trans ?_ hy,ht⟩
      rw [show (w:ℝ)/(2*(m:ℝ)^2) = ((w:ℝ)/2)/(m:ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right hbig.le (sq_nonneg _)
    have hp := Count.nonempty ((by positivity : 0 < (w:ℝ)/2).trans hbig)
    obtain ⟨hP,hm⟩ := Cells.marker hT hcomb i
    obtain ⟨x,_,hx⟩ := hh n G hf (B i) _ _ _ hm hP Z hz hp hn
    have hge : s ≤ (Cells.ball G (Cells.other B i) θ Z x).card := by
      apply Nat.ceil_le.mpr
      refine le_trans ?_ hx
      rw [show (w:ℝ)/(8*(m:ℝ)^2) = ((w:ℝ)/2)/(4*(m:ℝ)^2) by ring]
      exact div_le_div_of_nonneg_right hbig.le (by positivity)
    obtain ⟨C,hc,hc'⟩ := Finset.exists_subset_card_eq hge
    exact ⟨C,hc.trans (Finset.filter_subset _ _),hc',Cells.diameter hc⟩
  choose F hF hcell hdis using fun i =>
    Cells.pack _ s (Nat.cast_pos.mp hsp) ((w:ℝ)/2) (hpack i)
  have hpack' : Cells.Packing G B F w s θ := by
    refine ⟨by positivity,hsp,by unfold θ; positivity,hB,hcomb.1.2,?_,hcell,hdis⟩
    intro i
    have h := hF i
    rw [show sz (B i) = w by rw [sz,hB]] at h
    linarith
  obtain ⟨C,hc,hpair⟩ := Cells.simultaneous hpack'
  exact ⟨s,C,hs,hc,hpair⟩
end SixVertexEH
end
end

-- Source Geometry.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Count
variable {V I : Type} {X Y A B : Finset V} {G : SimpleGraph V} {x y d : ℝ}

/-- Count in either coordinate after restricting the rectangle. -/
theorem shrink (G : SimpleGraph V) (ha : A ⊆ X) (hb : B ⊆ Y) :
    (cross G A B:ℝ) ≤ cross G X Y := by
  refine (crossMono G ha B).trans ?_
  rw [swap G X,swap G X]
  exact crossMono G hb X

theorem crossCompl (G : SimpleGraph V) (h : Disjoint X Y) :
    (cross Gᶜ X Y:ℝ) + cross G X Y = sz X * sz Y := by
  have hh (p : V × V) (hp : p ∈ X ×ˢ Y) : Gᶜ.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2 := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    rw [compl_adj]
    exact and_iff_right (fun e => Finset.disjoint_left.mp h hx (e.symm ▸ hy))
  have he : cross Gᶜ X Y = ((X ×ˢ Y).filter fun p => ¬ G.Adj p.1 p.2).card := by
    unfold cross
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (hh p)
  rw [he,← Nat.cast_add,add_comm]
  unfold cross sz
  rw [Finset.card_filter_add_card_filter_not,Finset.card_product,Nat.cast_mul]

theorem densitySwap (G : SimpleGraph V) (X Y : Finset V) : density G X Y = density G Y X := by
  rw [density,density,swap,mul_comm]

theorem densityIff (hx : 0 < sz X) (hy : 0 < sz Y) :
    density G X Y ≤ d ↔ (cross G X Y:ℝ) ≤ d * sz X * sz Y := by
  rw [density,div_le_iff₀ (by positivity),mul_assoc]

theorem denseCompl (hd : Disjoint X Y) (hx : 0 < sz X) (hy : 0 < sz Y)
    (h : 1-d ≤ density G X Y) : density Gᶜ X Y ≤ d := by
  rw [density,le_div_iff₀ (by positivity)] at h
  rw [densityIff hx hy]
  linarith [crossCompl G hd]

theorem thick (ha : A ⊆ X) (hb : B ⊆ Y)
    (ha' : 0 < sz A) (hb' : 0 < sz B)
    (h : density G X Y ≤ x) (hr : x*sz X*sz Y ≤ y*sz A*sz B) :
    density G A B ≤ y := by
  rw [densityIff ha' hb']
  exact (shrink G ha hb).trans (((densityIff (ha'.trans_le (mono ha))
    (hb'.trans_le (mono hb))).mp h).trans hr)

theorem overlap (ha : A ⊆ X) (hb : B ⊆ X) :
    sz X - sz (A ∩ B) ≤ (sz X - sz A) + (sz X - sz B) := by
  have he : sz (A ∪ B) + sz (A ∩ B) = sz A + sz B := by
    unfold sz
    exact_mod_cast Finset.card_union_add_card_inter A B
  linarith [mono (Finset.union_subset ha hb)]

/-- Satisfy a finite family of constraints by deleting the union of their
exceptional sets. -/
theorem meet [Fintype I] (Y : I → Finset V) (h : ∀ i, Y i ⊆ X ∧ sz X - sz (Y i) ≤ d) :
    ∃ Z ⊆ X, sz X - Fintype.card I * d ≤ sz Z ∧ ∀ i, Z ⊆ Y i := by
  let S := Finset.univ.biUnion (fun i => X \ Y i)
  have hs : S ⊆ X := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_sdiff.mp hi).1
  have he : sz S ≤ Fintype.card I * d := by
    refine (biBound ..).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (sub (h i).1).trans_le (h i).2)).trans_eq (by simp)
  refine ⟨X \ S,Finset.sdiff_subset,by rw [sub hs];linarith,?_⟩
  intro i v hv
  obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
  by_contra h
  exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,h⟩⟩)

theorem meetAll [Fintype I] (P : I → V → Prop)
    (h : ∀ i, ∃ Y ⊆ X, sz X - d ≤ sz Y ∧ ∀ y ∈ Y, P i y) :
    ∃ Z ⊆ X, sz X - Fintype.card I * d ≤ sz Z ∧ ∀ i, ∀ z ∈ Z, P i z := by
  choose Y hy hh hp using h
  obtain ⟨Z,hz,hZ,hsub⟩ := meet Y (X := X) (d := d)
    (fun i => ⟨hy i,by linarith [hh i]⟩)
  exact ⟨Z,hz,hZ,fun i z hb => hp i z (hsub i hb)⟩

end Count

namespace Clean
variable {U V I : Type} {G : SimpleGraph V} {X : Finset V} {B C : I → Finset V}
  {e : I → V} {r : V} {w b : ℝ}

theorem disjoint (hd : Pairwise fun i j => Disjoint (B i) (B j)) (h : ∀ i, C i ⊆ B i) :
    Pairwise fun i j => Disjoint (C i) (C j) :=
  fun i j hij => Disjoint.mono (h i) (h j) (hd hij)

theorem subComb (h : RootedComb G X B e r w)
    (hC : ∀ i, C i ⊆ B i) (hb : 0 < b) (hs : ∀ i, b ≤ sz (C i)) :
    RootedComb G X C e r b := by
  obtain ⟨⟨hB,hd⟩,⟨hi,he⟩,hr,hh⟩ := h
  refine ⟨⟨fun i => ⟨(hC i).trans (hB i).1,Count.nonempty (hb.trans_le (hs i)),hs i⟩,
    disjoint hd hC⟩,⟨hi,?_⟩,hr,?_⟩
  · intro i j
    exact ⟨fun h => (he i j).1 (hC j h),fun v hv => (he i j).2 v (hC j hv)⟩
  · intro i
    obtain ⟨ha,hb,hc,hd,he⟩ := hh i
    exact ⟨ha,hb,hc,fun h => hd (hC i h),fun x hx => he x (hC i hx)⟩

theorem equalize (h : RootedComb G X B e r w) (hw : 0 < w) :
    ∃ C : I → Finset V, RootedComb G X C e r (⌈w⌉₊:ℝ) ∧ ∀ i, (C i).card = ⌈w⌉₊ := by
  have hle (i) : ⌈w⌉₊ ≤ (B i).card := Nat.ceil_le.mpr (h.1.1 i).2.2
  choose C hc hh using fun i => Finset.exists_subset_card_eq (hle i)
  exact ⟨C,subComb h hc (hw.trans_le (Nat.le_ceil _)) (fun i => by rw [sz,hh]),hh⟩

theorem blockLower (h : Blocks X B w) (hle : b ≤ w) : Blocks X B b :=
  ⟨fun i => ⟨(h.1 i).1,(h.1 i).2.1,hle.trans (h.1 i).2.2⟩,h.2⟩

theorem layoutLower {k : ℕ} {x y : ℝ} (h : LayoutIn G X k w x) (hle : b ≤ w) (hx : x ≤ y) :
    LayoutIn G X k b y := by
  obtain ⟨B,hB,hl⟩ := h
  exact ⟨B,blockLower hB hle,fun i j hij => (hl hij).imp_right (fun hh => hh.trans hx)⟩

end Clean
end SixVertexEH
end
end
