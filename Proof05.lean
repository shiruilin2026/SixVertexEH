import Proof04
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Proof03

-- Source Finish.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Layouts
variable {x μ : ℝ} {k L r D n : ℕ} {V : Type} {G : SimpleGraph (Fin n)}

theorem reduceLength (hx : 0 < x) (hk : 4 ≤ (k : ℝ)) (hku : (k:ℝ) ≤ 1/x^2) :
    ∃ l : ℕ, 2 ≤ l ∧ (l:ℝ) ≤ 1/x ∧ l ≤ k ∧ (k:ℝ) ≤ (l:ℝ)^4 := by
  let l := ⌊Real.sqrt k⌋₊
  have h₁ : 2 ≤ l := Nat.le_floor ((Real.le_sqrt (by positivity) (by positivity)).mpr
    (by norm_num;exact_mod_cast hk))
  have h₁' : (2:ℝ) ≤ l := by exact_mod_cast h₁
  have h₂ : (l:ℝ) ≤ Real.sqrt k := Nat.floor_le (by positivity)
  have h₃ : (k:ℝ) < ((l:ℝ)+1)^2 := (Real.sqrt_lt (by positivity)
    (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨l,h₁,h₂.trans ?_,?_,?_⟩
  · rw [Real.sqrt_le_iff,one_div_pow]
    exact ⟨by positivity,hku⟩
  · have hu : (l:ℝ) ≤ (k:ℝ) := h₂.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    exact_mod_cast hu
  · refine h₃.le.trans ?_
    rw [show 4=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2

theorem short (hx : 0 < x) (hμ : (1/2:ℝ)^r ≤ μ) (hD : 4*L+r ≤ D)
    (h : Long G x (μ*n) L) :
    ∃ l : ℕ, 2 ≤ l ∧ (l:ℝ) ≤ 1/x ∧ LayoutIn Gᶜ Finset.univ l ((n:ℝ)/(l:ℝ)^D) x := by
  obtain ⟨k,hk,hku,u⟩ := h
  obtain ⟨l,hl,hlu,hlk,hkl⟩ := reduceLength hx hk hku
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < (l:ℝ) := by linarith
  have hk₀ : 0 < (k:ℝ) := by linarith
  have h₁ : (1/(l:ℝ))^r ≤ μ := (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hl') r).trans hμ
  have h₂ : (1/(l:ℝ))^4 ≤ 1/(k:ℝ) := by
    rw [one_div_pow];exact one_div_le_one_div_of_le hk₀ hkl
  refine ⟨l,hl,hlu,Clean.layoutLower (cut u hlk) ?_ le_rfl⟩
  rw [overPow,overPow (μ*n),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₃ : 1/(l:ℝ) ≤ 1 := by rw [div_le_iff₀ hl₀];linarith
  refine (pow_le_pow_of_le_one (by positivity) h₃ hD).trans ?_
  rw [pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ _) h₁ (by positivity) (by positivity)

theorem powerRoom (hx : 0 < x) (hx' : x ≤ 1) (hxμ : x ≤ μ)
    (hb : L+1 ≤ D) (hn : 1/x^D ≤ (n:ℝ)) :
    1/x^L ≤ μ*n ∧ x^D*n ≤ x^L*(μ*n) := by
  have h₁ := pow_le_pow_of_le_one hx.le hx' hb
  rw [pow_succ] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hxμ (by positivity))
  constructor
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hn
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end Layouts

open Layouts

variable {U V : Type}

theorem Layouts.ofTest [Fintype V] {H : SimpleGraph V} {A : ℕ} {a c : ℝ}
    (hA : 4 ≤ A) (ha' : 4 ≤ a) (hc : 0 < c) (u : Test H A a c) :
    ∃ d x₀ : ℝ, 8 ≤ d ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∀ n : ℕ, x ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      RestrictionIn G Finset.univ x (x ^ d * n) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
        LayoutIn Gᶜ Finset.univ k ((n : ℝ) / (k : ℝ) ^ d) x := by
  obtain ⟨C,d,hC,hd,hd',h⟩ := phase hA ha' hc u
  obtain ⟨μ,hμ,hr⟩ := lem_3_1 H (d^10) (by positivity)
  obtain ⟨r,hr'⟩ := exists_pow_lt_of_lt_one hμ (by norm_num : (1:ℝ)/2 < 1)
  let S := 3*C
  let L := 4*(C+1)*S+C
  let E := max (max 8 (4*L+r)) (max (C+S+1) (10*S+1))
  have he : 8 ≤ E := (le_max_left ..).trans (le_max_left ..)
  refine ⟨E,min μ (d^10),by exact_mod_cast he,by positivity,?_⟩
  intro x hx hx' n hn G hf
  obtain ⟨hxμ,hxd⟩ := le_min_iff.mp hx'
  have hx₁ : x ≤ 1 := hxd.trans (pow_le_one₀ hd.le (by linarith))
  rw [Real.rpow_neg hx.le,Real.rpow_natCast,← one_div] at hn
  have hn₀ := lt_of_lt_of_le (by positivity : 0 < 1/x^E) hn
  have hn₁ := (powerRoom hx hx₁ hxμ (show C+S+1 ≤ E from (le_max_left ..).trans (le_max_right ..)) hn).1
  have hn₂ := (powerRoom hx hx₁ hxμ (show 10*S+1 ≤ E from (le_max_right ..).trans (le_max_right ..)) hn).2
  rcases iteratePhase (S:=S) h hf hx hd' hd (by positivity) hn₁ rfl hxd
    (hr n (by exact_mod_cast hn₀) G hf) with hh|hh
  · rw [Real.rpow_natCast]
    exact .inl (Draws.weaken hh le_rfl hn₂)
  · obtain ⟨k,hk,hu,hb⟩ := short (L:=L) hx hr'.le (show 4*L+r ≤ E from (le_max_right ..).trans (le_max_left ..)) hh
    exact .inr ⟨k,hk,hu,by rw [Real.rpow_natCast];exact hb⟩

/-- Lemma 4.6. One restriction or layout step for an arbitrary H-free host.
The comb from Lemma 4.4 is produced inside the argument. -/
theorem lem_4_6 [Fintype U] [Fintype V] (F : SimpleGraph U) (H : SimpleGraph V) (p : U) (D : ℝ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      TraceCondition H D) :
    ∃ d x₀ : ℝ, 8 ≤ d ∧ 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∀ n : ℕ, x ^ (-d) ≤ (n : ℝ) → ∀ G : SimpleGraph (Fin n), Avoids G H →
      RestrictionIn G Finset.univ x (x ^ d * n) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
        LayoutIn Gᶜ Finset.univ k ((n : ℝ) / (k : ℝ) ^ d) x := by
  obtain ⟨hF,hp,ha,ht⟩ := hyp
  obtain ⟨A,a,c,hA,ha',hc,u⟩ := test hF hp ha ht
  exact Layouts.ofTest hA ha' hc u

end SixVertexEH
end
end

-- Source RefinePairs.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {I V : Type} [Fintype V] {J : SimpleGraph V} {X A B Y : Finset V}
  {w b x y d : ℝ} {k l : ℕ}

omit [Fintype V] in
theorem fullSub (h : CompleteTo J X Y) (ha : A ⊆ X) (hb : B ⊆ Y) : CompleteTo J A B :=
  fun _ hu _ hv => h _ (ha hu) _ (hb hv)

theorem inherited (h : CompleteTo J X Y ∨ density J X Y ≤ x) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (ha' : w ≤ sz A) (hb' : w ≤ sz B)
    (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2) : CompleteTo J A B ∨ density J A B ≤ y := by
  rcases h with h|h
  · exact .inl (fullSub h ha hb)
  refine .inr (Count.thick ha hb (hw.trans_le ha') (hw.trans_le hb') h ?_)
  have hm (X : Finset V) : sz X ≤ Fintype.card V := by
    rw [← Count.univ];exact Count.mono (Finset.subset_univ _)
  rw [mul_assoc,mul_assoc y]
  rw [sq,sq] at hxy
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (hm X) (hm Y) (Count.nn _) (by positivity))
    hx).trans (hxy.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ha' hb' hw.le (Count.nn _)) hy))

theorem flatten {D : Fin k → Finset V} (hB : Blocks X D b) (he : Layout J x D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2)
    (h : ∀ i, LayoutIn J (D i) l w y) : LayoutIn J X (k*l) w y := by
  choose C hc hl using h
  let e := (finProdFinEquiv (m:=k) (n:=l)).symm
  let R (a : Fin k × Fin l) := C a.1 a.2
  have hs (a : Fin k × Fin l) : R a ⊆ D a.1 ∧ (R a).Nonempty ∧ w ≤ sz (R a) :=
    (hc a.1).1 a.2
  have hd : ∀ a b : Fin k × Fin l, a ≠ b → Disjoint (R a) (R b) ∧
      (CompleteTo J (R a) (R b) ∨ density J (R a) (R b) ≤ y) := by
    rintro ⟨i,r⟩ ⟨j,s⟩ hab
    by_cases hij : i = j
    · subst j
      have hrs : r ≠ s := fun h => hab (by rw [h])
      exact ⟨(hc i).2 hrs,hl i hrs⟩
    obtain ⟨hi,_,h₁⟩ := hs (i,r)
    obtain ⟨hj,_,h₂⟩ := hs (j,s)
    exact ⟨Disjoint.mono hi hj (hB.2 hij),inherited (he hij) hi hj hx hy hw h₁ h₂ hxy⟩
  exact ⟨R ∘ e,⟨fun i => ⟨(hs (e i)).1.trans (hB.1 _).1,(hs (e i)).2⟩,
    fun _ _ hij => (hd _ _ (e.injective.ne hij)).1⟩,fun _ _ hij => (hd _ _ (e.injective.ne hij)).2⟩

omit [Fintype V] in
theorem strictBlock {D : Fin k → Finset V} (hB : Blocks X D b) (hk : 2 ≤ k) (i : Fin k) :
    (D i).card < X.card := by
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨v,hv⟩ := (hB.1 j).2.1
  exact Finset.card_lt_card ⟨(hB.1 i).1,fun he =>
    Finset.disjoint_left.mp (hB.2 hj) hv (he ((hB.1 j).1 hv))⟩

end SixVertexEH.Layouts
end
end

-- Source RefineAll.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Layouts
variable {V : Type} [Fintype V] {J : SimpleGraph V} {X : Finset V}
  {w T x y d : ℝ} {k : ℕ}

/-- Recursive refinement. Choose as many descendants in each branch as in
the shortest branch. The power bound survives by inspecting that branch. -/
theorem refineAll (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w)
    (hxy : x*(Fintype.card V:ℝ)^2 ≤ y*w^2)
    (h : ∀ X : Finset V, T ≤ sz X → ∃ k : ℕ, 2 ≤ k ∧ w ≤ sz X/(k:ℝ)^d ∧
        LayoutIn J X k (sz X/(k:ℝ)^d) x)
    (X : Finset V) (hX : w ≤ sz X) :
    ∃ l : ℕ, sz X ≤ (l:ℝ)^d*T ∧ LayoutIn J X l w y := by
  generalize hm : X.card = m
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    rcases lt_or_ge (sz X) T with hsmall|hlarge
    · refine ⟨1,by simpa using hsmall.le,fun _ => X,
        ⟨fun i => ⟨by rfl,Count.nonempty (hw.trans_le hX),hX⟩,
          fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩,
        fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩
    obtain ⟨k,hk,hkw,D,hD,he⟩ := h X hlarge
    have step (i : Fin k) := ih (D i).card (by rw [← hm];exact strictBlock hD hk i)
      (D i) (hkw.trans (hD.1 i).2.2) rfl
    choose l hl hu using step
    have : NeZero k := ⟨by omega⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    refine ⟨k*l i,?_,flatten hD he hx hy hw hxy
      (fun j => cut (hu j) (hi j (Finset.mem_univ _)))⟩
    have hv := (div_le_iff₀ (Real.rpow_pos_of_pos hk' d)).mp ((hD.1 i).2.2.trans (hl i))
    rw [Nat.cast_mul,Real.mul_rpow hk'.le (by positivity),mul_assoc,mul_comm ((k:ℝ)^d)]
    exact hv

end SixVertexEH.Layouts
end
end

-- Source Layouts.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Layouts
variable {ε d a b M N k : ℝ}

theorem smallLength (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < d) (hk : 0 < k)
    (hu : k ≤ 1/ε^a) (hb : a*d+d ≤ b) (hn : 0 ≤ N) (hm : ε^d*N ≤ M) :
    ε^b*N ≤ M/k^d := by
  have hp : 0 < ε^a := by positivity
  have h₁ := Real.rpow_le_rpow hk.le hu hd.le
  rw [Real.div_rpow zero_le_one hp.le,Real.one_rpow,← Real.rpow_mul he.le] at h₁
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge he he' hb) hn).trans ?_
  rw [Real.rpow_add he,mul_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  exact le_trans (le_of_eq (by field_simp)) hm

theorem enough (he : 0 < ε) (hd : 0 < d) (hk : 0 ≤ k) (hn : 0 < N)
    (h : N ≤ k^d*(ε^d*N)) : 1/ε ≤ k := by
  rw [← mul_assoc,← Real.mul_rpow hk he.le] at h
  by_contra! hh
  have hh' := (lt_div_iff₀ he).mp hh
  have hlt := Real.rpow_lt_rpow (mul_nonneg hk he.le) hh' hd
  rw [Real.one_rpow] at hlt
  exact (mul_lt_of_lt_one_left hn hlt).not_ge h

end Layouts
open Layouts

/-- Lemma 4.7. Refine layouts supplied on all sufficiently large induced subgraphs.
The notation (k,w) in the source specifies a lower bound on length. -/
theorem lem_4_7 (d ε : ℝ) (n : ℕ) (J : SimpleGraph (Fin n))
    (hyp : 1 ≤ d ∧
      0 < ε ∧
      ε < 1 / 2 ∧
      ε ^ (-10 * d ^ 2) ≤ (n : ℝ) ∧
      (∀ X : Finset (Fin n), ε ^ d * n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧
        ∃ l : ℕ, k ≤ l ∧ LayoutIn J X l (sz X / (k : ℝ) ^ d) (ε ^ (5 * d)))) :
    ∃ k : ℕ, 1 / ε ≤ (k : ℝ) ∧
      LayoutIn J Finset.univ k (ε ^ (10 * d ^ 2) * n) (ε ^ d) := by
  obtain ⟨hd,he,he',hn,h⟩ := hyp
  have hd₀ : 0 < d := by linarith
  have he₁ : ε ≤ 1 := by linarith
  have hn₀ := lt_of_lt_of_le (by positivity : 0 < ε^(-10*d^2)) hn
  have hw : ε^(10*d^2)*n ≤ ε^(2*d)*n := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge he he₁ (by nlinarith)) hn₀.le
  have hy : ε^(5*d) ≤ ε^d := Real.rpow_le_rpow_of_exponent_ge he he₁ (by linarith)
  by_contra hbad
  have hs : ∀ X : Finset (Fin n), ε^d*n ≤ sz X →
      ∃ k : ℕ, 2 ≤ k ∧ ε^(2*d)*n ≤ sz X/(k:ℝ)^d ∧
        LayoutIn J X k (sz X/(k:ℝ)^d) (ε^(5*d)) := by
    intro X hX
    obtain ⟨k,hk,hu,l,hl,u⟩ := h X hX
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have u' := cut u hl
    rcases le_or_gt (1/ε) (k:ℝ) with hle|hlt
    · have hh := smallLength he he₁ hd₀ hk' hu (show 5*d*d+d ≤ 10*d^2 by nlinarith) hn₀.le hX
      exact (hbad ⟨k,hle,ambient (Clean.layoutLower u' hh hy) (Finset.subset_univ _)⟩).elim
    · rw [← Real.rpow_one ε] at hlt
      exact ⟨k,hk,smallLength he he₁ hd₀ hk' hlt.le (by linarith) hn₀.le hX,u'⟩
  have hxy : ε^(5*d)*(Fintype.card (Fin n):ℝ)^2 ≤ ε^d*(ε^(2*d)*n)^2 := by
    rw [Fintype.card_fin,mul_pow,← Real.rpow_mul_natCast he.le,← mul_assoc,
      ← Real.rpow_add he]
    exact le_of_eq (by push_cast;ring_nf)
  have hX : ε^(2*d)*n ≤ sz (Finset.univ : Finset (Fin n)) := by
    rw [Count.univ,Fintype.card_fin]
    exact mul_le_of_le_one_left hn₀.le (Real.rpow_le_one he.le he₁ (by positivity))
  obtain ⟨k,hk,u⟩ := refineAll (by positivity) (by positivity) (by positivity) hxy hs _ hX
  rw [Count.univ,Fintype.card_fin] at hk
  exact hbad ⟨k,enough he hd₀ (by positivity) hn₀ hk,Clean.layoutLower u hw le_rfl⟩

end SixVertexEH
end
end

-- Source Trim.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V : Type} {J : SimpleGraph V} {z a : ℝ} {l m : ℕ} {X : Finset V}
  {B : Fin l → Finset V}

theorem oneRow (hz : 0 < z) (hl : (l:ℝ)*z^2 ≤ 1/2) (hx : 0 < sz X)
    (hb : ∀ i, 0 < sz (B i)) (p : Fin l → Prop) (w : Fin l → ℝ)
    (hw : ∀ i, 0 < w i)
    (h : ∀ i, p i → density J X (B i) ≤ z^2 * w i) :
    ∃ Y ⊆ X, sz X / 2 ≤ sz Y ∧
      ∀ i, p i → ∀ v ∈ Y, (degIn J v (B i):ℝ) ≤ w i * sz (B i) := by
  let Q (i : Fin l) (v : V) := p i → (degIn J v (B i):ℝ) ≤ w i * sz (B i)
  have step (i : Fin l) : ∃ Y ⊆ X, sz X - z^2*sz X ≤ sz Y ∧ ∀ v ∈ Y, Q i v := by
    by_cases hp : p i
    · have hu := (Count.densityIff hx (hb i)).mp (h i hp)
      have hq : (cross J X (B i):ℝ) ≤ z^2*sz X*(w i*sz (B i)) := by linarith
      obtain ⟨Y,hy,he,hh⟩ := Count.truncate (mul_pos (hw i) (hb i)) hq
      exact ⟨Y,hy,he,fun _ hv _ => hh _ hv⟩
    · exact ⟨X,by rfl,sub_le_self _ (by positivity),fun _ _ h => (hp h).elim⟩
  obtain ⟨Y,hy,he,hh⟩ := Count.meetAll Q step
  rw [Fintype.card_fin] at he
  exact ⟨Y,hy,by linarith [mul_le_mul_of_nonneg_right hl hx.le],fun i hi _ hv => hh i _ hv hi⟩

def weight (z : ℝ) (S : Finset (Fin l)) (i : Fin l) := if i ∈ S then z^3 else z^5

theorem wpos (hz : 0 < z) (S : Finset (Fin l)) (i : Fin l) : 0 < weight z S i := by
  unfold weight;split <;> positivity

theorem halveRows (hz : 0 < z) (hl : (l:ℝ)*z^2 ≤ 1/2) (hm : 0 < m)
    (hb : ∀ i, 2*(m:ℝ) ≤ sz (B i)) (h : Layout J (z^10) B) (S : Finset (Fin l)) :
    ∃ C : Fin l → Finset V, (∀ i, C i ⊆ B i) ∧
      (∀ i ∈ S, (C i).card = m) ∧ (∀ i ∉ S, C i = B i) ∧
      ∀ i j, i ≠ j → ¬ CompleteTo J (B i) (B j) →
        density J (C i) (C j) ≤ weight z S i * weight z S j := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨B,fun _ => by rfl,by simp,fun _ _ => rfl,?_⟩
    intro i j hij hn
    simpa [weight,← pow_add] using (h hij).resolve_left hn
  | @insert i S hi ih =>
    obtain ⟨C,hc,hm',hu,hd⟩ := ih
    have hp (j) : 0 < sz (C j) := by
      by_cases hj : j ∈ S
      · rw [sz,hm' j hj];positivity
      · rw [hu j hj];exact lt_of_lt_of_le (by positivity) (hb j)
    let p (j) := i ≠ j ∧ ¬ CompleteTo J (B i) (B j)
    have hs (j) (hj : p j) : density J (C i) (C j) ≤ z^2*(z^3*weight z S j) := by
      refine (hd i j hj.1 hj.2).trans_eq ?_
      rw [show weight z S i = z^5 by simp [weight,hi]]
      ring
    obtain ⟨Y,hy,hY,hh⟩ := oneRow hz hl (hp i) hp p (fun j => z^3*weight z S j)
      (fun j => mul_pos (by positivity) (wpos hz S j)) hs
    rw [hu i hi] at hY
    have hmY : m ≤ Y.card := Nat.cast_le (α := ℝ) |>.mp (by change (m:ℝ) ≤ sz Y;linarith [hb i])
    obtain ⟨A,ha,hmA⟩ := Finset.exists_subset_card_eq hmY
    have hpA : 0 < sz A := by rw [sz,hmA];positivity
    let D := Function.update C i A
    have he (j) (hj : j ≠ i) : D j = C j := Function.update_of_ne hj .. 
    have he' : D i = A := Function.update_self ..
    have hw (j) (hj : j ≠ i) : weight z (insert i S) j = weight z S j := by
      simp [weight,hj]
    have hi' : weight z (insert i S) i = z^3 := by simp [weight]
    have hnew (j) (hij : i ≠ j) (hn : ¬ CompleteTo J (B i) (B j)) :
        density J (D i) (D j) ≤ weight z (insert i S) i * weight z (insert i S) j := by
      rw [he',he j hij.symm,hi',hw j hij.symm,Count.densityIff hpA (hp j)]
      exact (Count.upper (fun v hv => hh j ⟨hij,hn⟩ v (ha hv)) (X:=A)).trans_eq (by ring)
    refine ⟨D,?_,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j;rw [he'];exact ha.trans (hy.trans (hc i))
      · rw [he j hj];exact hc j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [he'];exact hmA
      · rw [he j (by rintro rfl;contradiction)];exact hm' j hj
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [he j hj.1];exact hu _ hj.2
    · intro j k hjk hn
      by_cases hj : j = i
      · subst j;exact hnew _ hjk hn
      by_cases hk : k = i
      · subst k
        rw [Count.densitySwap,mul_comm]
        exact hnew _ hjk.symm (fun he => hn (fun a ha b hb => (he b hb a ha).symm))
      rw [he j hj,he k hk,hw j hj,hw k hk]
      exact hd _ _ hjk hn

end SixVertexEH.Transfer
end
end

-- Source Regular.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V : Type} {J : SimpleGraph V} {z w : ℝ} {l m : ℕ}
  {B : Fin l → Finset V}

/-- Trim to a common order, then remove high-degree vertices simultaneously. -/
theorem regular (hz : 0 < z) (hl : (l:ℝ)*z^2 ≤ 1/2) (hm : 0 < m)
    (hb : ∀ i, 2*(m:ℝ) ≤ sz (B i)) (h : Layout J (z^10) B) :
    ∃ C : Fin l → Finset V, (∀ i, C i ⊆ B i ∧ (m:ℝ)/2 ≤ sz (C i)) ∧
      ∀ i j, i ≠ j → ¬ CompleteTo J (B i) (B j) →
        ∀ v ∈ C i, (degIn J v (C j):ℝ) ≤ z^4*m := by
  obtain ⟨D,hD,hm',_,hd⟩ := halveRows hz hl hm hb h Finset.univ
  have hmD (i) : sz (D i) = m := by rw [sz,hm' i (Finset.mem_univ _)]
  have hp (i) : 0 < sz (D i) := by rw [hmD];positivity
  let p (i j) := i ≠ j ∧ ¬ CompleteTo J (B i) (B j)
  have hh (i j) (hij : p i j) : density J (D i) (D j) ≤ z^2*z^4 := by
    refine (hd i j hij.1 hij.2).trans_eq ?_
    simp [weight];ring
  have row (i) := oneRow hz hl (hp i) hp (p i) (fun _ => z^4) (by intros; positivity) (hh i)
  choose C hc he hg using row
  refine ⟨C,fun i => ⟨(hc i).trans (hD i),by rw [← hmD i];exact he i⟩,?_⟩
  intro i j hij hn v hv
  refine (Count.degMono J v (hc j)).trans ?_
  rw [← hmD j];exact hg i j ⟨hij,hn⟩ v hv

end SixVertexEH.Transfer
end
end

-- Source Cluster.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V} {s l : ℕ}

def HasChunk (G : SimpleGraph V) (X : Finset V) (s : ℕ) : Prop :=
  ∃ A ⊆ X, A.card = s ∧ (subgraphOn G A).Connected

theorem chunkMono (h : HasChunk G Y s) (hy : Y ⊆ X) : HasChunk G X s := by
  obtain ⟨A,ha,hh⟩ := h
  exact ⟨A,ha.trans hy,hh⟩

theorem singletonConnected (G : SimpleGraph V) (u : V) :
    (G.induce ({u} : Set V)).Connected := by
  have : Nonempty ({u} : Set V) := ⟨⟨u,rfl⟩⟩
  exact Connected.of_subsingleton

theorem addVertex {u v : V} (hc : (subgraphOn G Y).Connected) (hu : u ∈ Y)
    (he : G.Adj u v) : (subgraphOn G (insert v Y)).Connected := by
  have h := connected_induce_union (s:= (Y:Set V)) (t:={v}) hc.preconnected
    (singletonConnected G v).preconnected hu (Set.mem_singleton _) he
  have e : (↑(insert v Y) : Set V) = (Y:Set V) ∪ {v} := by
    rw [Finset.coe_insert,← Set.singleton_union,Set.union_comm]
  exact (congrArg (fun T : Set V => (G.induce T).Connected) e).mpr h

theorem piece (hs : 1 ≤ s) (hx : X.Nonempty) (h : ¬ HasChunk G X s) :
    ∃ A ⊆ X, A.Nonempty ∧ A.card < s ∧ Anticomplete G A (X \ A) := by
  let T := X.powerset.filter (fun A => A.card ≤ s ∧ (subgraphOn G A).Connected)
  obtain ⟨v,hv⟩ := hx
  have ht : {v} ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv),
      by simpa using hs,?_⟩
    exact (congrArg (fun T : Set V => (G.induce T).Connected) (Finset.coe_singleton v)).mpr
      (singletonConnected G v)
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,ht⟩
  obtain ⟨ha,hh,hc⟩ := Finset.mem_filter.mp hA
  have ha' := Finset.mem_powerset.mp ha
  have hl := lt_of_le_of_ne hh (fun he => h ⟨A,ha',he,hc⟩)
  refine ⟨A,ha',Finset.card_pos.mp (by simpa using hm _ ht),hl,?_⟩
  intro u hu w hw he
  obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
  have hcard := Finset.card_insert_of_notMem hn
  have hi : insert w A ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw ha'),by omega,addVertex hc hu he⟩
  have := hm _ hi
  omega

/-- If no piece is large, combine entire pieces until first reaching s. -/
theorem groupPieces (hs : 1 ≤ s) (hx : s ≤ X.card) (h : ¬ HasChunk G X s) :
    ∃ A ⊆ X, s ≤ A.card ∧ A.card < 2*s ∧ Anticomplete G A (X \ A) := by
  let T := X.powerset.filter (fun A => A.card < s ∧ Anticomplete G A (X \ A))
  have ht : ∅ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp;omega,by simp [Anticomplete]⟩
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,ht⟩
  obtain ⟨ha,hsize,hae⟩ := Finset.mem_filter.mp hA
  have ha' := Finset.mem_powerset.mp ha
  have hx' : (X \ A).Nonempty := by
    rw [← Finset.card_pos,Finset.card_sdiff_of_subset ha'];omega
  obtain ⟨B,hb,hb',hbs,hbe⟩ := piece hs hx' (fun hh => h (chunkMono hh Finset.sdiff_subset))
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    (fun _ hu hv => (Finset.mem_sdiff.mp (hb hv)).2 hu)
  have hu := Finset.union_subset ha' (hb.trans Finset.sdiff_subset)
  have he : Anticomplete G (A ∪ B) (X \ (A ∪ B)) := by
    intro x hx y hy
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    have hm := Finset.mem_sdiff.mpr ⟨hy,fun h => hn (Finset.mem_union_left B h)⟩
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hae x hx y hm
    · exact hbe x hx y (Finset.mem_sdiff.mpr ⟨hm,fun h => hn (Finset.mem_union_right A h)⟩)
  have hc := Finset.card_union_of_disjoint hd
  have := Finset.card_pos.mpr hb'
  refine ⟨_,hu,?_,by omega,he⟩
  by_contra! hlt
  have hbig := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hlt,he⟩)
  omega

theorem fromPieces (hs : 1 ≤ s) (h : ¬ HasChunk G X s) (hx : l*(2*s) ≤ X.card) :
    ∃ B : Fin l → Finset V, Blocks X B s ∧ Pairwise (fun i j => Anticomplete G (B i) (B j)) := by
  induction l generalizing X with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ l ih =>
    rw [Nat.succ_mul] at hx
    obtain ⟨A,ha,h₁,h₂,he⟩ := groupPieces hs (by omega : s ≤ X.card) h
    obtain ⟨B,hB,hb⟩ := ih (X := X \ A) (fun hu => h (chunkMono hu Finset.sdiff_subset))
      (by rw [Finset.card_sdiff_of_subset ha];omega)
    exact Bulk.prepend ha Finset.sdiff_subset (Finset.disjoint_left.mpr
      (fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu)) he
      (Finset.card_pos.mp (by omega)) (Nat.cast_le.mpr h₁) hB hb

end SixVertexEH.Transfer
end
end

-- Source IndexSet.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V I : Type} {G J : SimpleGraph V} {z w : ℝ} {l m s : ℕ}
  {B : Fin l → Finset V}

def indexGraph (J : SimpleGraph V) (B : I → Finset V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ¬ CompleteTo J (B i) (B j)
  symm := ⟨fun _ _ hij => ⟨hij.1.symm,fun h => hij.2 (fun u hu v hv => (h v hv u hu).symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A connected set in each block and the index graph of sparse pairs. -/
structure Family (G : SimpleGraph V) (Z : SimpleGraph I) (B : I → Finset V) (s : ℕ) (z : ℝ) : Prop where
  sep : Pairwise (fun i j => Disjoint (B i) (B j))
  conn : ∀ i, (B i).card = s ∧ (subgraphOn G (B i)).Connected
  miss : ∀ i j, i ≠ j → ¬ Z.Adj i j → Anticomplete G (B i) (B j)
  edge : ∀ i j, Z.Adj i j → ∀ v ∈ B i, (degIn Gᶜ v (B j):ℝ) ≤ z*s

theorem chooseFamily [Fintype V] (hz : 0 < z) (hz' : z ≤ 1) (hl : (l:ℝ)*z^2 ≤ 1/2)
    (hm : 0 < m) (hs : 1 ≤ s) (hs' : z^2*m ≤ (s:ℝ))
    (hls : (l:ℝ)*(2*s) ≤ (m:ℝ)/2) (hb : 2*(m:ℝ) ≤ w)
    (h : LayoutIn Gᶜ Finset.univ l w (z^10)) :
    HomogeneousBlockade G Finset.univ l s ∨
    ∃ (Z : SimpleGraph (Fin l)) (A : Fin l → Finset V), Family G Z A s z := by
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨C,hC,hg⟩ := regular hz hl hm (fun i => hb.trans (hD.1 i).2.2) hd
  by_cases h : ∀ i, HasChunk G (C i) s
  · choose A ha he hc using h
    let Z := indexGraph Gᶜ D
    have hsub (i) := (ha i).trans (hC i).1
    refine .inr ⟨Z,A,Clean.disjoint hD.2 hsub,fun i => ⟨he i,hc i⟩,?_,?_⟩
    · intro i j hij hn u hu v hv
      have hh : CompleteTo Gᶜ (D i) (D j) := by
        by_contra h'
        exact hn ⟨hij,h'⟩
      exact ((G.compl_adj _ _).mp (hh _ (hsub i hu) _ (hsub j hv))).2
    · intro i j hij v hv
      refine (Count.degMono Gᶜ v (ha j)).trans ((hg i j hij.1 hij.2 v (ha i hv)).trans ?_)
      calc
        _ ≤ z^3*m := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hz' (by decide)) (by positivity)
        _ = z*(z^2*m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hz.le
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hsize : l*(2*s) ≤ (C i).card := by
      have hh := hls.trans (hC i).2
      unfold sz at hh
      exact_mod_cast hh
    obtain ⟨A,hA,ha⟩ := fromPieces hs hi hsize
    exact .inl ⟨A,⟨fun i => ⟨Finset.subset_univ _,(hA.1 i).2⟩,hA.2⟩,.inr ha⟩

end SixVertexEH.Transfer
end
end

-- Source Mixed.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
  {I : Type} {Z : SimpleGraph I} {R : Finset I} {ρ : ℝ}

/-- Use the EH exponent on an arbitrary nonempty subset realized as a Fin graph. -/
theorem homSubset (hK : Works K ρ) (hr : R.Nonempty)
    (h : ∀ e : K ↪g Z, (∀ u, e u ∈ R) → False) :
    ∃ A ⊆ R, sz R ^ ρ ≤ sz A ∧ (Z.IsClique A ∨ Z.IsIndepSet A) := by
  obtain ⟨Q,e,he⟩ := Bootstrap.realise Z R
  have hu (u) : e u ∈ R := he.le (Finset.mem_map_of_mem _ (Finset.mem_univ u))
  have hf : Avoids Q K := fun ⟨i⟩ => h (e.comp i) (fun _ => hu _)
  have hn := hK.2 _ (Finset.card_pos.mpr hr) Q hf
  obtain ⟨A,ha,hh⟩ := Draws.homWitness Q _ le_rfl
  refine ⟨A.map e.toEmbedding,(Finset.map_subset_map.mpr (Finset.subset_univ _)).trans he.le,?_,?_⟩
  · rw [sz,sz,Finset.card_map,ha];exact hn
  rw [Finset.coe_map]
  rcases hh with hh|hh
  · left
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    exact e.map_adj_iff.mpr (hh ha hb (fun h => hab (congrArg _ h)))
  · right
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab h
    exact hh ha hb (fun h => hab (congrArg _ h)) (e.map_adj_iff.mp h)

namespace Transfer
variable {n l s : ℕ} {G : SimpleGraph (Fin n)} {B : Fin l → Finset (Fin n)}
  {H : SimpleGraph U} {z c : ℝ} {Z : SimpleGraph (Fin l)}

def light (G : SimpleGraph V) (B : Fin l → Finset V) (s : ℕ) (v : V) : Finset (Fin l) :=
  Finset.univ.filter (fun i => s < 2*degIn G v (B i) ∧ degIn G v (B i) < s)

theorem applyMix (hK : Works K ρ) (h : MixingCondition H K c) (hz : 0 < z) (hzc : z < c)
    (hf : Avoids G H) (hs : 1 ≤ s) (hB : Family G Z B s z) (v : Fin n) (ho : ∀ i, v ∉ B i)
    (hn : (light G B s v).Nonempty) :
    ∃ A ⊆ light G B s v, sz (light G B s v)^ρ ≤ sz A ∧ (Z.IsClique A ∨ Z.IsIndepSet A) := by
  apply homSubset hK hn
  intro e he
  refine h.2 n G hf z hz hzc s hs (B ∘ e) (fun _ _ hij => hB.sep (e.injective.ne hij))
    (fun _ => hB.conn _) (fun _ _ hij hna =>
      hB.miss _ _ (e.injective.ne hij) (fun h => hna (e.map_adj_iff.mp h)))
    (fun _ _ hij => hB.edge _ _ (e.map_adj_iff.mpr hij))
    ⟨v,fun _ => ho _,fun i => (Finset.mem_filter.mp (he i)).2⟩

theorem lightOrHalf {V : Type} {G : SimpleGraph V} {B : Fin l → Finset V} {v : V} {i : Fin l}
    (hs : (B i).card = s) (ho : v ∉ B i) (hn : i ∉ light G B s v) :
    EmptyTo Gᶜ v (B i) ∨ (s:ℝ)/2 ≤ degIn Gᶜ v (B i) := by
  have hd : Disjoint {v} (B i) := Finset.disjoint_singleton_left.mpr ho
  have he := Count.crossCompl G hd
  rw [Count.sumDegree,Count.sumDegree,Finset.sum_singleton,Finset.sum_singleton,sz,sz,hs,
    Finset.card_singleton,Nat.cast_one,one_mul] at he
  by_cases h : EmptyTo Gᶜ v (B i)
  · exact .inl h
  right
  unfold EmptyTo at h
  push Not at h
  obtain ⟨u,hu,ha⟩ := h
  have hp : 0 < (degIn Gᶜ v (B i):ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u,by simp only [trace,Finset.mem_filter];exact ⟨hu,ha⟩⟩)
  by_contra! hlt
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by exact_mod_cast (show (s:ℝ) < 2*degIn G v (B i) by linarith),
    by exact_mod_cast (show (degIn G v (B i):ℝ) < s by linarith)⟩)

end Transfer
end SixVertexEH
end
end

-- Source Patches.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
namespace Count
variable {V I : Type} {G : SimpleGraph V} {B : I → Finset V} {A : Finset I}
  {s : ℕ} {x z : ℝ}

theorem degBound (G : SimpleGraph V) (v : V) (X : Finset V) :
    (degIn G v X:ℝ) ≤ sz X := mono (traceSub G v X)

theorem degUnion (G : SimpleGraph V) (v : V) (B : I → Finset V) (A : Finset I) :
    (degIn G v (A.biUnion B):ℝ) ≤ ∑ i ∈ A, (degIn G v (B i):ℝ) := by
  have he : trace G v (A.biUnion B) = A.biUnion (fun i => trace G v (B i)) := by
    ext u
    simp only [trace,Finset.mem_filter,Finset.mem_biUnion]
    aesop
  unfold degIn
  rw [he]
  exact biBound .. 

theorem unionSize (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (he : ∀ i, (B i).card = s) (A : Finset I) : sz (A.biUnion B) = sz A * s := by
  rw [sz,Finset.card_biUnion (fun i _ j _ hij => hd hij)]
  simp [he,sz]

theorem combine (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (he : ∀ i, (B i).card = s) (hz : 0 ≤ z) (hx : 1+z*sz A ≤ x*sz A)
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ v ∈ B i, (degIn G v (B j):ℝ) ≤ z*s) :
    Sparse G x (A.biUnion B) := by
  intro v hv
  obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hv
  refine (degUnion G v B A).trans ?_
  rw [unionSize hd he A]
  have step (j) (hj : j ∈ A) :
      (degIn G v (B j):ℝ) ≤ (if i = j then (s:ℝ) else 0) + z*s := by
    split
    · refine (degBound G v _).trans ?_
      rw [sz,he]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i hn
      rw [zero_add];exact h i hi j hj hn v hu
  refine (Finset.sum_le_sum step).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hi,Finset.sum_const,nsmul_eq_mul]
  unfold sz at hx ⊢
  linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) s)]

end Count

namespace Transfer
variable {V I : Type} {G : SimpleGraph V} {Z : SimpleGraph I} {B : I → Finset V} {A : Finset I}
  {x z : ℝ} {s : ℕ}

theorem largeFamily [Fintype V] (hB : Family G Z B s z) (hz : 0 ≤ z) (ha : 1 ≤ sz A)
    (hx : 1 + z*sz A ≤ x*sz A) (hA : Z.IsClique A ∨ Z.IsIndepSet A) :
    RestrictionIn G Finset.univ x s := by
  have he (i) := (hB.conn i).1
  refine ⟨A.biUnion B,Finset.subset_univ _,?_,?_⟩
  · rw [Count.unionSize hB.sep he]
    exact le_mul_of_one_le_left (by positivity) ha
  rcases hA with hA|hA
  · exact .inr (Count.combine hB.sep he hz hx (fun _ hi _ hj hij => hB.edge _ _ (hA hi hj hij)))
  · refine .inl (Count.combine hB.sep he hz hx ?_)
    intro i hi j hj hij v hv
    have hn := hB.miss i j hij (hA hi hj hij) v hv
    have hv' : trace G v (B j) = ∅ := Finset.filter_eq_empty_iff.mpr hn
    rw [degIn,hv',Finset.card_empty,Nat.cast_zero]
    positivity

end Transfer
end SixVertexEH
end
end

-- Source Outside.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V I : Type} {n l s : ℕ} {x y z : ℝ} {G : SimpleGraph (Fin n)}
  {B : Fin l → Finset (Fin n)} {Z : SimpleGraph (Fin l)}

theorem column [Fintype I] [Nonempty I] (X : Finset V) (P : V → Finset I)
    (hy : 0 ≤ y) (hX : sz X ≤ x) (h : ∀ v ∈ X, sz (P v) ≤ y*Fintype.card I) :
    ∃ i, sz (X.filter (fun v => i ∈ P v)) ≤ y*x := by
  let Y (i) := X.filter (fun v => i ∈ P v)
  have he (i) : sz (Y i) = ∑ v ∈ X, if i ∈ P v then (1:ℝ) else 0 := by
    simp [Y,sz]
  have hf (v) : (∑ i : I, if i ∈ P v then (1:ℝ) else 0) = sz (P v) := by
    simp [sz]
  have ht : ∑ i, sz (Y i) ≤ Fintype.card I * (y*x) := by
    simp_rw [he]
    rw [Finset.sum_comm]
    simp_rw [hf]
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold sz at hX
    linarith [mul_le_mul_of_nonneg_right hX (show 0 ≤ y*Fintype.card I by positivity)]
  obtain ⟨i,_,hi⟩ := Average.atMost (fun i => sz (Y i)) Finset.univ_nonempty
  rw [Count.univ] at hi
  exact ⟨i,le_of_mul_le_mul_left (hi.trans ht) (by positivity : 0 < (Fintype.card I:ℝ))⟩

theorem fewLights [Fintype V] {G : SimpleGraph V} {B : Fin l → Finset V} (hs : 1 ≤ s) (hl : 1 ≤ l) (hy : 0 < y) (hB : Family G Z B s z)
    (hls : (l:ℝ)*s ≤ 4*y*(Fintype.card V)) (hsp : Sparse Gᶜ y Finset.univ)
    (h : ∀ v, (∀ i, v ∉ B i) → sz (light G B s v) ≤ y*l) :
    LargePair Gᶜ Finset.univ s ((1-8*y)*(Fintype.card V)) := by
  let U := Finset.univ.biUnion B
  let X := Finset.univ \ U
  have he (i) := (hB.conn i).1
  have hu : sz U = (l:ℝ)*s := by
    exact (Count.unionSize hB.sep he Finset.univ).trans (by rw [Count.univ,Fintype.card_fin])
  have hout (v) (hv : v ∈ X) (i) : v ∉ B i :=
    fun hi => (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have hx : sz X = ((Fintype.card V):ℝ)-l*s := by
    exact (Count.sub (Finset.subset_univ U)).trans (by rw [Count.univ,hu])
  have hn : sz X ≤ ((Fintype.card V):ℝ) := by rw [hx];exact sub_le_self _ (by positivity)
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i,hi⟩ := column X (light G B s) hy.le hn (fun v hv => by
    rw [Fintype.card_fin];exact h _ (hout v hv))
  let W := X.filter (fun v => i ∈ light G B s v)
  have hW : sz W ≤ y*Fintype.card V := by
    convert hi using 1
    congr 1
    ext v
    simp only [W,Finset.mem_filter]
  let Y := X \ W
  have hy' : sz X - y*(Fintype.card V) ≤ sz Y := by
    exact (sub_le_sub_left hW _).trans_eq (Count.sub (show W ⊆ X from Finset.filter_subset _ _)).symm
  have hc : (cross Gᶜ Y (B i):ℝ) ≤ (3*y*(Fintype.card V))*((s:ℝ)/3) := by
    rw [Count.swap]
    refine (Count.shrink Gᶜ (Finset.Subset.refl (B i)) (Finset.subset_univ Y)).trans ?_
    refine (Count.upper (fun v _ => hsp v (Finset.mem_univ _)) (X := B i)).trans ?_
    rw [Count.univ,sz,he];exact le_of_eq (by ring)
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨T,ht,hT,hd⟩ := Count.truncate (by positivity) hc
  have hto (v) (hv : v ∈ T) : v ∈ X := (Finset.mem_sdiff.mp (ht hv)).1
  refine ⟨B i,T,Finset.subset_univ _,Finset.subset_univ _,
    Finset.disjoint_left.mpr (fun v hu hv => hout v (hto v hv) i hu),
    by rw [sz,he],by linarith,?_⟩
  intro u hu v hv huv
  have hi' : i ∉ light G B s v := fun hi => (Finset.mem_sdiff.mp (ht hv)).2
    (Finset.mem_filter.mpr ⟨hto v hv,hi⟩)
  have hv' := lightOrHalf (he i) (hout _ (hto v hv) i) hi'
  exact (hv'.resolve_right (by linarith [hd v hv])) u hu huv.symm

end SixVertexEH.Transfer
end
end

-- Source MixOut.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {U W : Type} {H : SimpleGraph U} {K : SimpleGraph W} {n l s m : ℕ}
  {x y z ρ c w t : ℝ} {G : SimpleGraph (Fin n)}

def Exit (J : SimpleGraph (Fin n)) (y w : ℝ) : Prop :=
  RestrictionIn J Finset.univ (y^4) w ∨
  (∃ k : ℕ, 1/y ≤ (k:ℝ) ∧ HomogeneousBlockade J Finset.univ k w) ∨
  LargePair J Finset.univ w ((1-8*y)*n)

theorem manyLights {B : Fin l → Finset (Fin n)} {Z : SimpleGraph (Fin l)}
    (hK : Works K ρ) (h : MixingCondition H K c) (hz : 0 < z) (hzc : z < c)
    (hf : Avoids G H) (hs : 1 ≤ s) (hB : Family G Z B s z) (v : Fin n) (ho : ∀ i, v ∉ B i)
    (hl : 1 ≤ l) (hy : 0 < y) (hy' : y ≤ 1/2) (hzy : z ≤ y^5)
    (hp : 1/y^5 ≤ (y*l)^ρ) (hn : y*l < sz (light G B s v)) :
    RestrictionIn G Finset.univ (y^4) s := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨A,_,ha,hh⟩ := applyMix hK h hz hzc hf hs hB v ho
    (Count.nonempty (lt_trans (by positivity) hn))
  have h₁ := hp.trans ((Real.rpow_le_rpow (by positivity) hn.le hK.1.le).trans ha)
  have h₂ : 1 ≤ sz A := le_trans (by rw [le_div_iff₀ (by positivity),one_mul];exact pow_le_one₀ hy.le (by linarith)) h₁
  apply largeFamily hB hz.le h₂ _ hh
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₃ : 2*y^5 ≤ y^4 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hy' (show 0 ≤ y^4 by positivity)]
  linarith [mul_le_mul_of_nonneg_right hzy (Count.nn A),
    mul_le_mul_of_nonneg_right h₃ (Count.nn A)]

theorem familyExit (hK : Works K ρ) (h : MixingCondition H K c) (hz : 0 < z) (hzc : z < c)
    (hf : Avoids G H) (hsp : Sparse Gᶜ y Finset.univ) (hy : 0 < y) (hy' : y ≤ 1/2)
    (hzy : z ≤ y^5) (hl : 1/y ≤ (l:ℝ)) (hp : 1/y^5 ≤ (y*l)^ρ)
    (hlz : (l:ℝ)*z^2 ≤ 1/2) (hm : 0 < m) (hs : 1 ≤ s)
    (hs' : z^2*m ≤ (s:ℝ)) (hw : w ≤ (s:ℝ))
    (hls : (l:ℝ)*(2*s) ≤ (m:ℝ)/2) (hls' : (l:ℝ)*s ≤ 4*y*n) (hb : 2*(m:ℝ) ≤ t)
    (hu : LayoutIn Gᶜ Finset.univ l t (z^10)) : Exit Gᶜ y w := by
  have hl' : 1 ≤ l := by
    have hh : 1 ≤ (l:ℝ) := le_trans (by rw [le_div_iff₀ hy];linarith) hl
    exact_mod_cast hh
  have hz₁ := hzy.trans (pow_le_one₀ hy.le (by linarith))
  rcases chooseFamily hz hz₁ hlz hm hs hs' hls hb hu with ⟨A,hA,hB⟩|⟨Z,B,hB⟩
  · have hv : HomogeneousBlockade G Finset.univ l w := ⟨A,Clean.blockLower hA hw,hB⟩
    exact .inr (.inl ⟨l,hl,by apply LeafStep.homCompl;simpa using hv⟩)
  by_cases hfew : ∀ v, (∀ i, v ∉ B i) → sz (light G B s v) ≤ y*l
  · obtain ⟨A,T,hA,hT,hd,ha,ht,he⟩ := fewLights hs hl' hy hB (by simpa using hls') hsp hfew
    rw [Fintype.card_fin] at ht
    exact .inr (.inr ⟨A,T,hA,hT,hd,hw.trans ha,ht,he⟩)
  · push Not at hfew
    obtain ⟨v,ho,hn⟩ := hfew
    have hv := manyLights hK h hz hzc hf hs hB v ho hl' hy hy' hzy hp hn
    exact .inl (Draws.weaken (LeafStep.restrCompl (G:=Gᶜ) (by simpa using hv)) le_rfl hw)

end SixVertexEH.Transfer
end
end

-- Source Scales.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {T n y z a d ρ : ℝ} {l : ℕ}

theorem roundUp (h : 1 ≤ T) : T ≤ (⌈T⌉₊:ℝ) ∧ (⌈T⌉₊:ℝ) ≤ 2*T :=
  ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T)]⟩

theorem sizes (hz : 0 < z) (hz' : z ≤ 1/16) (hzy : z ≤ y)
    (ht : 1 ≤ z^5*T) (htn : T ≤ n) :
    ∃ l m s : ℕ, 1/z ≤ (l:ℝ) ∧ (l:ℝ)*z^2 ≤ 1/2 ∧ 0 < m ∧ 1 ≤ s ∧
      z^2*m ≤ (s:ℝ) ∧ z^5*T ≤ (s:ℝ) ∧
      (l:ℝ)*(2*s) ≤ (m:ℝ)/2 ∧ (l:ℝ)*s ≤ 4*y*n ∧ 2*(m:ℝ) ≤ T := by
  have hz₁ : z ≤ 1 := by linarith
  have ht₀ : 0 < T := pos_of_mul_pos_right (by linarith : 0 < z^5*T) (by positivity)
  let l := ⌈1/z⌉₊
  let m := ⌈z*T⌉₊
  let s := ⌈z^2*m⌉₊
  obtain ⟨hl,hlu⟩ := roundUp (show 1 ≤ 1/z by rw [le_div_iff₀ hz];linarith)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hz.le hz₁ (by decide : 5 ≠ 0)) ht₀.le
  obtain ⟨hm,hmu⟩ := roundUp (ht.trans h₁)
  have h₃ : z^5*T ≤ z^2*m := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hz₁
      (by decide : 3 ≤ 5)) ht₀.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg z)]
  obtain ⟨hs,hsu⟩ := roundUp (ht.trans h₃)
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hmt : 2*(m:ℝ) ≤ T := by
    change (m:ℝ) ≤ _ at hmu
    linarith [mul_le_mul_of_nonneg_right hz' ht₀.le]
  have hls : (l:ℝ)*z^2 ≤ 2*z := by
    refine (mul_le_mul_of_nonneg_right hlu (sq_nonneg z)).trans_eq ?_
    field_simp
  have h₄ : (l:ℝ)*s ≤ 4*z*m := by
    refine (mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg l)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hls hm'.le]
  have hs₁ : 1 ≤ (s:ℝ) := ht.trans (h₃.trans hs)
  refine ⟨l,m,s,hl,by linarith,by exact_mod_cast hm',by exact_mod_cast hs₁,
    hs,h₃.trans hs,?_,?_,hmt⟩
  · linarith [mul_le_mul_of_nonneg_right hz' hm'.le]
  · exact h₄.trans (mul_le_mul (by linarith) (by linarith) hm'.le (by linarith))

theorem exponent (hρ : 0 < ρ) (hy : 0 < y) (hy' : y ≤ 1)
    (ha : 5 ≤ a) (ha' : 5 ≤ (a-1)*ρ) (hz : z = y^a) :
    z ≤ y^5 ∧ z ≤ y ∧ ∀ l : ℕ, 1/z ≤ (l:ℝ) → 1/y^5 ≤ (y*l)^ρ := by
  subst z
  have he : y^a ≤ y^5 := by
    have := Real.rpow_le_rpow_of_exponent_ge hy hy' ha
    simpa using this
  refine ⟨he,he.trans (pow_le_of_le_one hy.le hy' (by decide)),?_⟩
  intro l hl
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hy hy' (show (1-a)*ρ ≤ -5 by linarith)
  rw [Real.rpow_mul hy.le,Real.rpow_sub hy,Real.rpow_one,Real.rpow_neg hy.le] at h₁
  have h₂ : y/y^a ≤ y*l := by
    rw [div_eq_mul_inv,← one_div];exact mul_le_mul_of_nonneg_left hl hy.le
  exact le_trans (by simpa [one_div] using h₁) (Real.rpow_le_rpow (by positivity) h₂ hρ.le)

end SixVertexEH.Transfer
end
end

-- Source Bridge.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {V : Type} {H : SimpleGraph V} {d ε x c : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)}

def LocalStep (H : SimpleGraph V) (d c : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ c → ∀ n : ℕ, x^(-d) ≤ (n:ℝ) → ∀ G : SimpleGraph (Fin n),
    Avoids G H → RestrictionIn G Finset.univ x (x^d*n) ∨
    ∃ k : ℕ, 2 ≤ k ∧ (k:ℝ) ≤ 1/x ∧ LayoutIn Gᶜ Finset.univ k ((n:ℝ)/(k:ℝ)^d) x

theorem subStep (hd : 8 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : x = ε^(5*d)) (hn : ε^(-10*d^2) ≤ (n:ℝ)) (X : Finset (Fin n))
    (hX : ε^d*n ≤ sz X) :
    x^(-d) ≤ sz X ∧ ε^(10*d^2)*n ≤ x^d*sz X := by
  subst x
  have h₁ : 5*d*d + d ≤ 10*d^2 := by nlinarith
  constructor
  · refine le_trans ?_ hX
    rw [← Real.rpow_mul he.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε^d))
    rw [← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by linarith)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (ε^(5*d))^d))
    rw [← mul_assoc,← Real.rpow_mul he.le,← Real.rpow_add he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge he he' h₁) (by positivity)

theorem bigLayout (h : LocalStep H d c) (hd : 8 ≤ d) (he : 0 < ε) (he' : ε < 1/2)
    (hc : ε^(5*d) ≤ c) (hn : ε^(-10*d^2) ≤ (n:ℝ)) (hf : Avoids G H) :
    RestrictionIn G Finset.univ (ε^(5*d)) (ε^(10*d^2)*n) ∨
    ∃ k : ℕ, 1/ε ≤ (k:ℝ) ∧ LayoutIn Gᶜ Finset.univ k (ε^(10*d^2)*n) (ε^d) := by
  by_cases hh : RestrictionIn G Finset.univ (ε^(5*d)) (ε^(10*d^2)*n)
  · exact .inl hh
  refine .inr (lem_4_7 d ε n Gᶜ ⟨by linarith,he,he',hn,?_⟩)
  intro X hX
  obtain ⟨h₁,h₂⟩ := subStep hd he (by linarith) rfl hn X hX
  obtain ⟨Q,i,hi⟩ := Bootstrap.realise G X
  have hq : Avoids Q H := fun ⟨e⟩ => hf ⟨i.comp e⟩
  rcases h _ (by positivity) hc _ h₁ Q hq with u|⟨k,hk,hku,hb⟩
  · exact (hh (Bulk.restrMap i u le_rfl h₂)).elim
  · refine ⟨k,hk,hku,k,le_rfl,Layouts.ambient (Layouts.lift (Embedding.complEquiv i) hb) hi.le⟩

end SixVertexEH.Transfer
end
end

-- Source GetSide.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH.Transfer
variable {U W : Type} {H : SimpleGraph U} {K : SimpleGraph W} {n : ℕ}
  {x y z ρ c w a d b : ℝ} {G : SimpleGraph (Fin n)}

theorem restrictedOrExit (h : LocalStep H d c) (hd : 8 ≤ d)
    (hK : Works K ρ) (hm : MixingCondition H K b)
    (hy : 0 < y) (hy' : y ≤ 1/16) (hz : 0 < z) (hzy : z ≤ y^5) (hzc : z ≤ c) (hzb : z < b)
    (hp : ∀ l : ℕ, 1/z ≤ (l:ℝ) → 1/y^5 ≤ (y*l)^ρ)
    (hn : 1 ≤ z^5*((z^2)^(10*d^2)*n))
    (hf : Avoids G H) (hsp : Sparse Gᶜ y Finset.univ) :
    Exit Gᶜ y (z^5*((z^2)^(10*d^2)*n)) := by
  have hzy' := hzy.trans (pow_le_of_le_one hy.le (by linarith) (by decide))
  have hz' : z ≤ 1/16 := hzy'.trans hy'
  have hz₁ : z ≤ 1 := by linarith
  have ht : z^2 ≤ z := pow_le_of_le_one hz.le hz₁ (by decide)
  have he : 0 < z^2 := by positivity
  have he' : z^2 ≤ 1 := ht.trans hz₁
  have hx : (z^2)^(5*d) ≤ z := by
    refine le_trans ?_ ht
    simpa using Real.rpow_le_rpow_of_exponent_ge he he' (show 1 ≤ 5*d by linarith)
  let T := (z^2)^(10*d^2)*n
  have hT : z^5*T ≤ T := mul_le_of_le_one_left (by unfold T;positivity)
    (pow_le_one₀ hz.le hz₁)
  have htn : T ≤ n := mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one he.le he' (by positivity))
  have hbig : (z^2)^(-10*d^2) ≤ (n:ℝ) := by
    rw [neg_mul,Real.rpow_neg he.le,← one_div,div_le_iff₀ (by positivity),mul_comm]
    exact hn.trans hT
  rcases bigLayout h hd he (by linarith) (hx.trans hzc) hbig hf with hh|⟨k,hk,hu⟩
  · have hy₄ := hx.trans (hzy.trans (pow_le_pow_of_le_one hy.le (by linarith) (by decide : 4 ≤ 5)))
    exact .inl (Draws.weaken (LeafStep.restrCompl (G:=Gᶜ) (by simpa using hh)) hy₄ hT)
  obtain ⟨l,m,s,hl,hlz,hm',hs,hs',hw,hls,hls',hb⟩ := sizes hz hz' hzy' hn htn
  have hlk : l ≤ k := by
    have h₁ : (l:ℝ) ≤ 1/z^2 := by
      rw [le_div_iff₀ he];linarith
    exact_mod_cast h₁.trans hk
  have hsparse : (z^2)^d ≤ z^10 := by
    have h₁ := Real.rpow_le_rpow_of_exponent_ge he he' (show 5 ≤ d by linarith)
    simpa [← pow_mul] using h₁
  exact familyExit hK hm hz hzb hf hsp hy (by linarith) hzy
    ((one_div_le_one_div_of_le hz hzy').trans hl) (hp l hl) hlz hm' hs hs' hw hls hls' hb
    (Clean.layoutLower (Layouts.cut hu hlk) le_rfl hsparse)

theorem side (h : LocalStep H d c) (hd : 8 ≤ d) (hc : 0 < c)
    (hK : EH K) (hm : MixingCondition H K b) : LeafStep.Side Hᶜ := by
  obtain ⟨ρ,hK⟩ := hK
  have hρ := hK.1
  have hb := hm.1
  let a := 5/ρ + 5
  have ha : 5 ≤ a := by unfold a; linarith [show 0 < 5/ρ by positivity]
  have ha' : 5 ≤ (a-1)*ρ := by
    unfold a
    rw [show (5/ρ+5-1)*ρ = 5+4*ρ by field_simp;ring]
    linarith
  let D := a*(5+2*(10*d^2))
  refine ⟨8,D,min (1/16) (min c (b/2)),by positivity,?_⟩
  intro y hy hy₀ n hn J hf hsp
  obtain ⟨hy',hu⟩ := le_min_iff.mp hy₀
  obtain ⟨hyc,hyb⟩ := le_min_iff.mp hu
  let z := y^a
  have hz : 0 < z := by unfold z;positivity
  obtain ⟨hzy,hzy',hp⟩ := exponent hρ hy (by linarith) ha ha' (show z = y^a from rfl)
  have he : y^D = z^5*(z^2)^(10*d^2) := by
    unfold D
    rw [Real.rpow_mul hy.le,Real.rpow_add hz]
    have h₂ := Real.rpow_natCast_mul hz.le 2 (10*d^2)
    norm_num at h₂
    rw [h₂]
    simp [z]
  rw [Real.rpow_neg hy.le,← one_div,div_le_iff₀ (by positivity),mul_comm,he,mul_assoc] at hn
  have hf' : Avoids Jᶜ H := by simpa using LeafStep.freeCompl hf
  have u := restrictedOrExit h hd hK hm hy hy' hz hzy (hzy'.trans hyc)
    (by linarith) hp hn hf' (by simpa using hsp)
  rw [compl_compl] at u
  rw [he,mul_assoc]
  exact u

end SixVertexEH.Transfer
end
end

-- Source Five.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type}

/-- Theorem 4.1. The two local conditions imply EH for the leaf extension. -/
theorem thm_4_1 [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
    (H : SimpleGraph V) (p : U) (D x₀ : ℝ) (K : SimpleGraph W)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      EH K ∧
      TraceCondition H D ∧
      MixingCondition H K x₀) : EH H := by
  obtain ⟨hf,hq,ha,hk,ht,hm⟩ := hyp
  obtain ⟨d,c,hd,hc,h⟩ := lem_4_6 F H p D ⟨hf,hq,ha,ht⟩
  exact LeafStep.both (LeafStep.sideOfLeaf hf hq ha) (Transfer.side h hd hc hk hm)

/-- The path input, using the two local tests on four and five vertices. -/
theorem pathFive_eh : EH (pathGraph 5) :=
  PathFive.ofTransfer thm_4_1

/-- Theorem 2.3. Every nonempty graph with at most five vertices has EH. -/
theorem thm_2_3 [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 5) : EH G :=
  Reduction.fiveFromPrimes bull_eh pentagon_eh pathFive_eh G hn

/-- Corollary 5.2. One leaf in each orientation. -/
theorem cor_5_2 [Fintype V] (H : SimpleGraph V)
    (hyp : Fintype.card V = 6 ∧
      PrimeOn H Finset.univ ∧
      (∃ v, degIn H v Finset.univ = 1) ∧
      (∃ v, degIn H v Finset.univ = 4)) : EH H := by
  exact LeafStep.orderSix H hyp (fun hn F => thm_2_3 F hn)

theorem LeafStep.sixSide {H : SimpleGraph (Fin 6)} (a p q : Fin 6)
    (hl : ∀ u, H.Adj a u ↔ u = p) (hq : H.Adj p q) (hqa : q ≠ a) :
    LeafStep.Side H := by
  apply LeafStep.byDeletion hl hq hqa
  intro X _ _ h F
  rw [Fintype.card_fin] at h
  exact thm_2_3 F (by omega)

theorem graphN_eh : EH graphN := by
  apply LeafStep.both
  · apply LeafStep.sixSide 2 1 0 <;> try unfold graphN
    all_goals decide +kernel
  · apply LeafStep.sixSide 1 4 0 <;> try unfold graphN
    all_goals decide +kernel

theorem graphJ_eh : EH graphJ := by
  apply LeafStep.both
  · apply LeafStep.sixSide 4 3 2 <;> try unfold graphJ
    all_goals decide +kernel
  · apply LeafStep.sixSide 5 4 0 <;> try unfold graphJ
    all_goals decide +kernel

end SixVertexEH
end
end

-- Source PureStep.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {U V W : Type} {w x δ q : ℝ} {k T₀ : ℕ} {G H : SimpleGraph V} {X : Finset V}

/-- Purity in Section 10 allows a different choice for each pair. -/
def PureBlockade (J : SimpleGraph V) (X : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, Blocks X B w ∧
    Pairwise (fun i j => CompleteTo J (B i) (B j) ∨ Anticomplete J (B i) (B j))

/-- Alternative to the trace test in Lemma 10.5. -/
def CombPurity (H : SimpleGraph U) (δ q : ℝ) (T₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Avoids G H → ∀ T : ℕ, T₀ ≤ T →
    ∀ w : ℝ, 0 < w → ∀ (B : Fin T → Finset (Fin n)) e r,
    RootedComb Gᶜ Finset.univ B e r w →
    ∃ k : ℕ, (T : ℝ) ^ δ ≤ (k : ℝ) ∧ k ≤ T ∧
      PureBlockade Gᶜ Finset.univ k (w / (T : ℝ) ^ q)

theorem PureBlockade.layout (h : PureBlockade G X k w) (hx : 0 < x) :
    LayoutIn G X k w x := by
  obtain ⟨B,hb,hp⟩ := h
  refine ⟨B,hb,fun i j hij => (hp hij).imp_right ?_⟩
  intro ha
  have he : cross G (B i) (B j) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    exact ha _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2 h'
  simp [density,he,hx.le]

namespace Layouts

theorem pureStep (hδ : 0 < δ) (hq : 1 ≤ q) (hc : CombPurity H δ q T₀) :
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ 4 ≤ n ∧ CombStep H B n := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4:ℝ) ^ (1/δ))
  let n := max (max 4 T₀) N
  let B := max 1 ((q+6)/δ)
  refine ⟨B,n,le_max_left ..,by unfold n;omega,?_⟩
  intro A ha m hmp G hg x y hx _ hy T hT hyT hu C e r hr
  have hT₀ : T₀ ≤ T := by unfold n at hT;omega
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast (by unfold n at hT;omega : 1 ≤ T)
  have ht' : 0 < (T:ℝ) := by linarith
  obtain ⟨k,hk,hk',hp⟩ := hc m G hg T hT₀ _ (by positivity) C e r hr
  have hk₄ : 4 ≤ (k:ℝ) := by
    refine le_trans ?_ hk
    have h₄ : (4:ℝ)^(1/δ) ≤ (T:ℝ) := hN.le.trans
      (Nat.cast_le.mpr (by unfold n at hT;omega))
    have h := Real.rpow_le_rpow (by positivity) h₄ hδ.le
    rwa [← Real.rpow_mul (by norm_num),div_mul_cancel₀ _ hδ.ne',Real.rpow_one] at h
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hn : q+6 ≤ δ*A := by
    have h : (q+6)/δ ≤ (A:ℝ) := (le_max_right _ _).trans (by linarith : B ≤ (A:ℝ))
    rw [div_le_iff₀ hδ,mul_comm] at h
    exact h
  have hm : (T:ℝ)^(q+6) ≤ (k:ℝ)^A := by
    refine (Real.rpow_le_rpow_of_exponent_le ht hn).trans ?_
    rw [Real.rpow_mul ht'.le,Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hk A
  have h₁ : (T:ℝ) ≤ (T:ℝ)^(q+6) := Real.self_le_rpow_of_one_le ht (by linarith)
  refine .inr ⟨k,(Nat.cast_le.mpr hk').trans hu,.inr
    ⟨hk₄,hyT.trans (h₁.trans hm),Clean.layoutLower (hp.layout hx) ?_ le_rfl⟩⟩
  have hi : 1/(T:ℝ) ≤ y := by
    rw [div_le_iff₀ ht',mul_comm]
    exact (div_le_iff₀ hy).mp hyT
  calc
    _ ≤ (m:ℝ)/(T:ℝ)^(q+6) := div_le_div_of_nonneg_left hmp.le (by positivity) hm
    _ = (1/(T:ℝ))^4*m/(T:ℝ)^2/(T:ℝ)^q := by
      rw [Real.rpow_add ht',show (T:ℝ)^(6:ℝ) = (T:ℝ)^6 by norm_num]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by positivity) hi 4) hmp.le) (by positivity)) (by positivity)

end Layouts

/-- Lemma 10.5. The second test of Theorem 4.1 is retained. -/
theorem lem_10_5 [Fintype U] [Fintype V] [Fintype W] [Nonempty W] (F : SimpleGraph U)
    (H : SimpleGraph V) (p : U) (x₀ : ℝ) (K : SimpleGraph W) (δ q : ℝ) (T₀ : ℕ)
    (hyp : EH F ∧
      (∃ q, F.Adj p q) ∧
      AddsLeaf F H p ∧
      EH K ∧
      MixingCondition H K x₀ ∧
      0 < δ ∧
      δ ≤ 1 ∧
      1 ≤ q ∧
      CombPurity H δ q T₀) : EH H := by
  obtain ⟨hf,hp,ha,hk,hm,hδ,_,hq,hc⟩ := hyp
  obtain ⟨B,n,hB,hn,h⟩ := Layouts.pureStep hδ hq hc
  obtain ⟨A,a,c,hA,ha',hc',u⟩ := Layouts.testOfComb hf hp ha hB hn h
  obtain ⟨d,c',hd,hc'',h'⟩ := Layouts.ofTest hA ha' hc' u
  exact LeafStep.both (LeafStep.sideOfLeaf hf hp ha) (Transfer.side h' hd hc'' hk hm)

end SixVertexEH
end
end

-- Source Six.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V : Type} {G : SimpleGraph V} {H : SimpleGraph (Fin 6)}
  {a b c d e f : V}

theorem orderedRows {n : ℕ} {T : SimpleGraph (Fin n)} (F : Fin n → V)
    (h : ∀ i j, i < j → (G.Adj (F i) (F j) ↔ T.Adj i j)) :
    ∀ i j, G.Adj (F i) (F j) ↔ T.Adj i j := by
  intro i j
  rcases lt_trichotomy i j with hl|he|hg
  · exact h i j hl
  · subst j; simp
  · exact ⟨fun ha => ((h j i hg).mp ha.symm).symm,fun ha => ((h j i hg).mpr ha.symm).symm⟩

/-- Specify an induced copy by the fifteen unordered adjacency tests. -/
theorem sixRows (h : ∀ i j, (∀ k, H.Adj i k ↔ H.Adj j k) → i = j)
    (h01 : G.Adj a b ↔ H.Adj 0 1)
    (h02 : G.Adj a c ↔ H.Adj 0 2)
    (h03 : G.Adj a d ↔ H.Adj 0 3)
    (h04 : G.Adj a e ↔ H.Adj 0 4)
    (h05 : G.Adj a f ↔ H.Adj 0 5)
    (h12 : G.Adj b c ↔ H.Adj 1 2)
    (h13 : G.Adj b d ↔ H.Adj 1 3)
    (h14 : G.Adj b e ↔ H.Adj 1 4)
    (h15 : G.Adj b f ↔ H.Adj 1 5)
    (h23 : G.Adj c d ↔ H.Adj 2 3)
    (h24 : G.Adj c e ↔ H.Adj 2 4)
    (h25 : G.Adj c f ↔ H.Adj 2 5)
    (h34 : G.Adj d e ↔ H.Adj 3 4)
    (h35 : G.Adj d f ↔ H.Adj 3 5)
    (h45 : G.Adj e f ↔ H.Adj 4 5) :
    Nonempty (H ↪g G) := by
  refine inducedOfRows h ![a,b,c,d,e,f] (orderedRows _ ?_)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (absurd hij (by decide))
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h23
  · exact h24
  · exact h25
  · exact h34
  · exact h35
  · exact h45

end SixVertexEH
end
end
