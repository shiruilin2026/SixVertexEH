import Proof02
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- Source RmMaps.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

/-- Tuples, with the constant o in positions not yet used. -/
def tuples (o : V) (U : Finset V) (I : Finset (Fin r)) :=
  Fintype.piFinset (fun i => if i ∈ I then U else {o})

theorem memT : f ∈ tuples o U I ↔
    (∀ i ∈ I, f i ∈ U) ∧ (∀ i ∉ I, f i = o) := by
  unfold tuples
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  rintro ⟨h,h'⟩ i
  by_cases hi : i ∈ I
  · simpa [hi] using h i hi
  simp [hi,h' _ hi]

theorem tupleSize (o : V) (U : Finset V) (I : Finset (Fin r)) :
    sz (tuples o U I) = sz U ^ I.card := by
  have eq : (tuples o U I).card = U.card ^ I.card := by
    rw [tuples,Fintype.card_piFinset]
    calc
      _ = ∏ i : Fin r, if i ∈ I then U.card else 1 := by
        refine prod_congr rfl fun i _ => ?_
        split <;> simp_all
      _ = _ := by rw [← prod_filter];simp
  rw [sz,eq,Nat.cast_pow];rfl

theorem subT (hs : X ⊆ Y) (o : V) (I : Finset (Fin r)) : tuples o X I ⊆ tuples o Y I := by
  intro f hf
  obtain ⟨h₁,h₂⟩ := memT.mp hf
  exact memT.mpr ⟨fun i hi => hs (h₁ i hi),h₂⟩

theorem drop (hf : f ∈ tuples o U I) (i) :
    Function.update f i o ∈ tuples o U (I.erase i) := by
  obtain ⟨h₁,h₂⟩ := memT.mp hf
  refine memT.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [Function.update_of_ne hne]
    exact h₁ j hj
  intro j hj
  by_cases h : j = i
  · subst j; simp
  rw [Function.update_of_ne h,h₂ j (fun e => hj (mem_erase.mpr ⟨h,e⟩))]

def extend (i : Fin r) (f : Fin r → V) (W : Finset V) :=
  W.image fun x => Function.update f i x

theorem extendSize (i : Fin r) (f : Fin r → V) (W : Finset V) :
    sz (extend i f W) = sz W := by
  have hi : Function.Injective (fun x => Function.update f i x) := by
    intro x y e
    simpa using congrFun e i
  rw [extend,sz,card_image_of_injective _ hi];rfl

theorem extendDisj (hf : f ∈ tuples o U I) (hg : g ∈ tuples o U I)
    (hi : i ∉ I) (hne : f ≠ g) : Disjoint (extend i f X) (extend i g Y) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  obtain ⟨y,_,eq⟩ := mem_image.mp he'
  apply hne
  funext j
  by_cases h : j = i
  · subst j
    exact ((memT.mp hf).2 _ hi).trans ((memT.mp hg).2 _ hi).symm
  simpa [Function.update_of_ne h] using congrFun eq.symm j

end SixVertexEH.Asymmetric
end
end

-- Source RmDraw.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def allNear (G : SimpleGraph V) (U : Finset V) (I : Finset (Fin r)) (f : Fin r → V) :=
  U.filter fun v => ∀ i ∈ I, G.Adj (f i) v

def draws (U : Finset V) (j : ℕ) := Fintype.piFinset fun _ : Fin j => U

theorem memDraw {e : Fin j → V} : e ∈ draws U j ↔ ∀ i, e i ∈ U := Fintype.mem_piFinset

theorem drawSize (U : Finset V) (j : ℕ) : sz (draws U j) = sz U ^ j := by
  rw [sz,draws,Fintype.card_piFinset]
  simp [sz]

def pool (G : SimpleGraph V) (U : Finset V) (e : Fin j → V) := allNear G U univ e

theorem poolSub (G : SimpleGraph V) (U : Finset V) (e : Fin j → V) :
    pool G U e ⊆ U := filter_subset _ _

theorem double {T B : Type} [DecidableEq T] (X : Finset T) (Y : Finset B) (R : B → Finset T)
    (hs : ∀ b ∈ Y, R b ⊆ X) :
    ∑ b ∈ Y, sz (R b) = ∑ x ∈ X, sz (Y.filter fun b => x ∈ R b) := by
  have eq (b) (hb : b ∈ Y) : sz (R b) = ∑ x ∈ X, if x ∈ R b then (1:ℝ) else 0 := by
    rw [← sum_filter]
    have he : X.filter (fun x => x ∈ R b) = R b := by
      ext x
      exact mem_filter.trans ⟨And.right,fun hx => ⟨hs b hb hx,hx⟩⟩
    simp [he,sz]
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  simp [sz]

theorem totalPool (G : SimpleGraph V) (U : Finset V) (j : ℕ) :
    ∑ e ∈ draws U j, sz (pool G U e) = ∑ x ∈ U, sz (trace G x U)^j := by
  rw [double U _ (pool G U) (fun e _ => poolSub G U e)]
  refine sum_congr rfl fun x hx => ?_
  have he : (draws U j).filter (fun e => x ∈ pool G U e) = draws (trace G x U) j := by
    ext e
    rw [mem_filter,memDraw,memDraw]
    constructor
    · rintro ⟨h,hh⟩ i
      exact mem_filter.mpr ⟨h i,((mem_filter.mp hh).2 i (mem_univ _)).symm⟩
    intro h
    exact ⟨fun i => (mem_filter.mp (h i)).1,
      mem_filter.mpr ⟨hx,fun i _ => (mem_filter.mp (h i)).2.symm⟩⟩
  rw [he,drawSize]

def poor (G : SimpleGraph V) (U : Finset V) (I : Finset (Fin r)) (b : ℝ) (f : Fin r → V) :=
  sz (allNear G U I f) < b

def miss (G : SimpleGraph V) (o : V) (U Z : Finset V) (I : Finset (Fin r)) (b : ℝ) :=
  (tuples o Z I).filter (poor G U I b)

theorem totalMiss (G : SimpleGraph V) (o : V) (U : Finset V) (I : Finset (Fin r))
    (j : ℕ) (hb : 0 < b) :
    ∑ e ∈ draws U j, sz (miss G o U (pool G U e) I b) ≤ sz U ^ I.card * b^j := by
  let A := tuples o U I
  let R := fun e : Fin j → V => miss G o U (pool G U e) I b
  have hs (e) (_ : e ∈ draws U j) : R e ⊆ A :=
    (filter_subset _ _).trans (subT (poolSub G U e) o I)
  rw [double A _ R hs]
  have hl (f) (_ : f ∈ A) : sz ((draws U j).filter fun e => f ∈ R e) ≤ b^j := by
    by_cases h : poor G U I b f
    · have sub : ((draws U j).filter fun e => f ∈ R e) ⊆ draws (allNear G U I f) j := by
        intro e he
        obtain ⟨he,hf⟩ := mem_filter.mp he
        apply memDraw.mpr
        intro k
        refine mem_filter.mpr ⟨memDraw.mp he k,?_⟩
        intro i hi
        have hv := (memT.mp (mem_filter.mp hf).1).1 i hi
        exact ((mem_filter.mp hv).2 k (mem_univ _)).symm
      refine (Count.mono sub).trans ?_
      rw [drawSize]
      exact pow_le_pow_left₀ (Count.nn _) (le_of_lt h) _
    have emp : ((draws U j).filter fun e => f ∈ R e) = ∅ := by
      exact eq_empty_of_forall_notMem fun _ he => h (mem_filter.mp (mem_filter.mp he).2).2
    rw [emp]
    simpa [sz] using (pow_nonneg hb.le j)
  refine (sum_le_sum hl).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← tupleSize o]
  rfl

end SixVertexEH.Asymmetric
end
end

-- Source RmScale.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def first (r : ℕ) := 4*r^2
def second (r : ℕ) := 4*first r + 4*r
def third (r : ℕ) := second r + r
def depth (r : ℕ) := r*third r + 5

theorem exponentBudget (r : ℕ) (hr : 2 ≤ r) :
    r*third r + 2 + 4*r ≤ (second r - first r)*(2*r) := by
  unfold third second first
  have eq : 4*(4*r^2)+4*r-4*r^2 = 12*r^2+4*r := by omega
  rw [eq]
  nlinarith [Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) r]

structure Bounds (r s : ℕ) (δ N : ℝ) : Prop where
  order : 2 ≤ r
  positive : 0 < δ
  small : δ ≤ 1/32
  smallR : (r:ℝ)*δ ≤ 1/32
  smallS : (s:ℝ)*δ ≤ 1/16
  total : 0 < N
  large : 1 ≤ δ^(depth r)*N

theorem Bounds.unit (h : Bounds r s δ N) : δ ≤ 1 := h.small.trans (by norm_num)

theorem Bounds.shrink (h : Bounds r s δ N) {i j : ℕ} (hij : i < j) :
    δ^j ≤ δ^i/32 := by
  refine (pow_le_pow_of_le_one h.positive.le h.unit hij).trans ?_
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h.small (pow_nonneg h.positive.le i)]

theorem Bounds.basic (h : Bounds r s δ N) :
    first r + 2 ≤ depth r ∧ 4 * (δ^(depth r)*N) ≤ δ^(third r)*N := by
  have hr := h.order
  have ht : third r ≤ r * third r := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : first r ≤ third r := by unfold third second;omega
  constructor
  · unfold depth;omega
  have he : third r < depth r := by unfold depth;omega
  linarith only [mul_le_mul_of_nonneg_right (h.shrink he) h.total.le,
    mul_pos (pow_pos h.positive (third r)) h.total]

theorem Bounds.denseSize (h : Bounds r s δ N) (hu : δ^(first r)*N ≤ sz U) :
    1 ≤ δ*sz U := by
  have ht := h.basic.1
  have hb := pow_le_pow_of_le_one h.positive.le h.unit
    (by omega : first r + 1 ≤ depth r)
  rw [pow_succ] at hb
  linarith only [h.large,mul_le_mul_of_nonneg_right hb h.total.le,
    mul_le_mul_of_nonneg_left hu h.positive.le]

theorem Bounds.errorBudget (h : Bounds r s δ N) (hu : δ^(first r)*N ≤ sz U) :
    (δ^(second r)*N)^(2*r) ≤
      (sz U)^(2*r) * (δ^(r*third r+2)*δ^(4*r)) := by
  have hp := h.positive
  have hn := h.total
  have hs : first r ≤ second r := by unfold second;omega
  have eq : δ^(second r)*N = δ^(second r-first r)*(δ^(first r)*N) := by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hs]
  rw [eq,mul_pow,← pow_mul,← pow_add,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _)
    (pow_le_pow_of_le_one hp.le h.unit (exponentBudget r h.order)) (by positivity)
    (pow_nonneg (Count.nn _) _)

end SixVertexEH.Asymmetric
end
end

-- Source RmDensity.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

theorem dominate [Fintype V] (G : SimpleGraph V) (X : Finset V) (ha : 0 ≤ a)
    (h : ∀ x ∈ X, sz (trace G x X) ≤ a) : sz X ≤ G.indepNum * (1+a) := by
  obtain ⟨K,e,he⟩ := Bootstrap.realise G X
  have hle : K.indepNum ≤ G.indepNum := by
    simpa using Bootstrap.cliqueNum_le_embedding (Embedding.complEquiv e)
  have aux : Sparse K (a/sz X) univ → sz X ≤ G.indepNum*(1+a) := by
    intro hs
    have hh := Bootstrap.domination _ _ hs
    rw [Fintype.card_fin] at hh
    have h' : (a/sz X)*X.card ≤ a := by
      change a/sz X * sz X ≤ a
      rcases (Count.nn X).eq_or_lt with he|hp
      · rw [← he,mul_zero]; exact ha
      exact (div_mul_cancel₀ _ hp.ne').le
    exact hh.trans (mul_le_mul (Nat.cast_le.mpr hle) (by linarith only [h'])
      (by have := Count.nn X;positivity) (Nat.cast_nonneg _))
  apply aux
  intro i hi
  have hp : 0 < sz X := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [Count.univ,Fintype.card_fin,show a/sz X * X.card = a by
    change a/sz X * sz X = a;field_simp]
  have hm : e i ∈ X := (congrArg (fun S => e i ∈ S) he).mp
    (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have eq := Bootstrap.degreeMap e i (Finset.univ)
  rw [he] at eq
  exact le_trans (Nat.cast_le.mpr eq.ge) (h _ hm)

theorem density [Fintype V] (h : Bounds r s δ N) (hs : G.indepNum < s)
    (hu : δ^(first r)*N ≤ sz U) :
    sz U/2 ≤ sz (U.filter fun x => δ*sz U ≤ sz (trace G x U)) := by
  let T := U.filter fun x => δ*sz U ≤ sz (trace G x U)
  have sub : T ⊆ U := filter_subset _ _
  have hp := h.positive
  have hn := Count.nn U
  have hh : ∀ x ∈ U \ T, sz (trace G x (U \ T)) ≤ δ*sz U := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine (Count.mono (Count.traceMono G x sdiff_subset)).trans ?_
    exact le_of_not_ge (fun h' => hx' (mem_filter.mpr ⟨hx,h'⟩))
  have hb := dominate G _ (by positivity) hh
  rw [Count.sub sub] at hb
  have ht := mul_le_mul (Nat.cast_le.mpr hs.le : (G.indepNum:ℝ) ≤ s)
    (show 1+δ*sz U ≤ 2*(δ*sz U) by linarith only [h.denseSize hu]) (by positivity)
    (Nat.cast_nonneg _)
  change _ ≤ sz T
  linarith only [hb,ht,hn,mul_le_mul_of_nonneg_right h.smallS hn]

end SixVertexEH.Asymmetric
end
end

-- Source RmAverage.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

/-- A joint choice by counting, using one budget for the size and
another for the number of exceptional tuples. -/
theorem select {T : Type} {S : Finset T} {p q : T → ℝ}
    (hS : 0 < sz S) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hp : ∀ e ∈ S, p e ≤ m) (hq : ∀ e ∈ S, 0 ≤ q e)
    (hl : sz S * (3*a*m) ≤ ∑ e ∈ S, p e)
    (hu : ∑ e ∈ S, q e ≤ sz S * (a*b)) :
    ∃ e ∈ S, a*m ≤ p e ∧ q e ≤ b := by
  by_contra! h
  have hi (e) (he : e ∈ S) : p e * b ≤ a*m*b + q e*m := by
    rcases lt_or_ge (p e) (a*m) with hh|hh
    · linarith only [mul_lt_mul_of_pos_right hh hb,mul_le_mul_of_nonneg_right (hq e he) hm.le]
    linarith only [mul_le_mul_of_nonneg_right (hp e he) hb.le,
      mul_lt_mul_of_pos_right (h e he hh) hm,show 0 < a*m*b by positivity]
  have hs := sum_le_sum hi
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at hs
  unfold sz at hl hu hS
  linarith only [hs,mul_le_mul_of_nonneg_right hl hb.le,mul_le_mul_of_nonneg_right hu hm.le,
    show 0 < (S.card:ℝ)*a*m*b by positivity]

end SixVertexEH.Asymmetric
end
end

-- Source RmPool.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

theorem choosePool [Fintype V] (h : Bounds r s δ N) (hs : G.indepNum < s)
    (hu : δ^(first r)*N ≤ sz U) (hn : sz U ≤ N) (o : V) (I : Finset (Fin r)) :
    ∃ Z ⊆ U, δ^(4*r)*sz U ≤ sz Z ∧
      sz (miss G o U Z I (δ^(second r)*N)) ≤ δ^(r*third r+2)*N^I.card := by
  have hp := h.positive
  have ht := h.total
  have hr := h.order
  have hU := (show 0 < δ^(first r)*N by positivity).trans_le hu
  let A := U.filter fun x => δ*sz U ≤ sz (trace G x U)
  have h₁ : sz U/2 ≤ sz A := density h hs hu
  have he : 3*δ^(4*r) ≤ δ^(2*r)/2 := by
    linarith only [h.shrink (by omega : 2*r < 4*r),show 0 < δ^(2*r) by positivity]
  have lower : sz (draws U (2*r)) * (3*δ^(4*r)*sz U) ≤ ∑ e ∈ draws U (2*r), sz (pool G U e) := by
    rw [totalPool,drawSize]
    calc
      _ ≤ sz A * (δ*sz U)^(2*r) := by
        rw [mul_pow]
        linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ sz U * (sz U)^(2*r)),
          mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ δ^(2*r)*(sz U)^(2*r))]
      _ = ∑ _x ∈ A, (δ*sz U)^(2*r) := by simp [sz]
      _ ≤ ∑ x ∈ A, sz (trace G x U)^(2*r) :=
        sum_le_sum fun _ hx => pow_le_pow_left₀ (by positivity) (mem_filter.mp hx).2 _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => pow_nonneg (Count.nn _) _)
  have upper : ∑ e ∈ draws U (2*r), sz (miss G o U (pool G U e) I (δ^(second r)*N)) ≤
      sz (draws U (2*r)) * (δ^(4*r) * (δ^(r*third r+2)*N^I.card)) := by
    refine (totalMiss G o U I _ (by positivity)).trans ?_
    rw [drawSize]
    refine (mul_le_mul (pow_le_pow_left₀ hU.le hn _) (h.errorBudget hu)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have hdraw : 0 < sz (draws U (2*r)) := by rw [drawSize];positivity
  obtain ⟨e,_,hl,hb⟩ := select hdraw (by positivity) (by positivity) hU
    (p:=fun e => sz (pool G U e))
    (q:=fun e => sz (miss G o U (pool G U e) I (δ^(second r)*N)))
    (fun _ _ => Count.mono (poolSub ..)) (fun _ _ => Count.nn _) lower upper
  exact ⟨_,poolSub ..,hl,hb⟩

end SixVertexEH.Asymmetric
end
end

-- Source RmLoss.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def Pair (G : SimpleGraph V) (A : Finset V) (δ z : ℝ) :=
  ∃ X ⊆ A, ∃ Y ⊆ A, Disjoint X Y ∧ z ≤ sz X ∧ z ≤ sz Y ∧
    ∀ x ∈ X, sz (trace Gᶜ x Y) ≤ 2*δ*sz Y

theorem eraseCost (W X : Finset V) : sz W - sz (W \ X) ≤ sz X := by
  have hs : W ⊆ (W \ X) ∪ X := by
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
  linarith only [Count.mono hs, Count.unionBound (W \ X) X]

def thin (G : SimpleGraph V) (A W : Finset V) (δ : ℝ) :=
  A.filter fun x => sz (trace Gᶜ x W) < δ*sz W

theorem thinSize (hn : ¬ Pair G A δ z) (hd : 0 < δ) (hz : 1 ≤ z)
    (hw : W ⊆ A) (hl : 4*z ≤ sz W) : sz (thin G A W δ) ≤ 2*z := by
  by_contra! h
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ z)
  obtain ⟨X,hx,hX⟩ := exists_subset_card_eq
    (show ⌈z⌉₊ ≤ (thin G A W δ).card from (Nat.ceil_le.mpr (by
      change z ≤ sz (thin G A W δ); linarith)))
  have he : sz X = ⌈z⌉₊ := by rw [sz,hX]
  have hu : sz X ≤ 2*z := by linarith
  have hy : sz W ≤ 2*sz (W \ X) := by linarith only [hu,hl,eraseCost W X]
  apply hn
  refine ⟨X,hx.trans (filter_subset _ _),W \ X,sdiff_subset.trans hw,?_,?_,by linarith,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  · rw [he];exact Nat.le_ceil _
  intro x hx'
  have hh : sz (trace Gᶜ x W) < δ*sz W := (mem_filter.mp (hx hx')).2
  refine (Count.mono (Count.traceMono Gᶜ x sdiff_subset)).trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_left hy hd.le]

/-- The current set of choices for the vertex being embedded. -/
def choices (G : SimpleGraph V) (U : Finset V) (I J : Finset (Fin r)) (f : Fin r → V) :=
  (allNear G U I f).filter fun v => ∀ j ∈ J, Gᶜ.Adj (f j) v

theorem memChoices : x ∈ choices G U I J f ↔
    (x ∈ U ∧ ∀ i ∈ I, G.Adj (f i) x) ∧ ∀ i ∈ J, Gᶜ.Adj (f i) x := by
  simp only [choices,allNear,mem_filter]

theorem cSub (G : SimpleGraph V) (U : Finset V) (I J : Finset (Fin r)) (f : Fin r → V) :
    choices G U I J f ⊆ U := fun _ hx => (memChoices.mp hx).1.1

theorem cInsert (G : SimpleGraph V) (U : Finset V) (I J : Finset (Fin r)) (f : Fin r → V)
    (i : Fin r) :
    choices G U I (insert i J) f = trace Gᶜ (f i) (choices G U I J f) := by
  ext x
  rw [memChoices]
  have ht (K : SimpleGraph V) (u : V) (X) : x ∈ trace K u X ↔ x ∈ X ∧ K.Adj u x := mem_filter
  rw [ht,memChoices]
  simp only [forall_mem_insert]
  tauto

theorem cUpdate (hi : i ∉ I) (hj : i ∉ J) (G : SimpleGraph V) (U : Finset V)
    (f : Fin r → V) (x : V) :
    choices G U I J (Function.update f i x) = choices G U I J f := by
  have he (K : Finset (Fin r)) (h : i ∉ K) (j) (hj : j ∈ K) : Function.update f i x j = f j :=
    Function.update_of_ne (fun (e : j = i) => h (e ▸ hj)) ..
  ext v
  rw [memChoices,memChoices]
  exact and_congr (and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h =>
    by rw [he I hi j h]) (forall_congr' fun j => forall_congr' fun h => by rw [he J hj j h])

end SixVertexEH.Asymmetric
end
end

-- Source RmOne.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def botch (G : SimpleGraph V) (o : V) (U Z : Finset V) (K I J : Finset (Fin r))
    (δ N : ℝ) :=
  (tuples o Z K).filter fun f => sz (choices G U I J f) < δ^(second r+J.card)*N

theorem threshold (h : Bounds r s δ N) (J : Finset (Fin r)) :
    δ^(third r)*N ≤ δ^(second r+J.card)*N := by
  have hc : J.card ≤ r := by simpa using card_le_univ J
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.positive.le h.unit
    (Nat.add_le_add_left hc _)) h.total.le

theorem unionLe {T E : Type} [DecidableEq E] (R : Finset T) (B : T → Finset E)
    (hb : ∀ g ∈ R, sz (B g) ≤ b) : sz (R.biUnion B) ≤ sz R*b := by
  unfold sz at *
  have h := (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul] at h
  exact le_trans (by exact_mod_cast card_biUnion_le) h

theorem unionSize {T : Type} [DecidableEq T] (A B : Finset T) : sz (A ∪ B) ≤ sz A + sz B := by
  unfold sz
  exact_mod_cast card_union_le A B

set_option maxHeartbeats 460000 in
theorem oneLoss (h : Bounds r s δ N) (hn : ¬ Pair G A δ (δ^(depth r)*N))
    (hu : U ⊆ A) (hz : Z ⊆ A) (hA : sz A ≤ N)
    (hi : i ∈ K) (hi' : i ∉ I) (hj : i ∉ J) (o : V) :
    sz (botch G o U Z K I (insert i J) δ N) ≤
      sz (botch G o U Z K I J δ N) + 2*δ^(depth r)*N^K.card := by
  let R := (tuples o Z (K.erase i)).filter fun f =>
    δ^(second r+J.card)*N ≤ sz (choices G U I J f)
  let B (g : Fin r → V) := extend i g (thin G A (choices G U I J g) δ)
  have hR : sz R ≤ N^(K.card-1) := by
    refine (Count.mono (show R ⊆ tuples o Z (K.erase i) from filter_subset _ _)).trans ?_
    rw [tupleSize,card_erase_of_mem hi]
    exact pow_le_pow_left₀ (Count.nn _) ((Count.mono hz).trans hA) _
  have hB (g) (hg : g ∈ R) : sz (B g) ≤ 2*(δ^(depth r)*N) := by
    unfold B
    rw [extendSize]
    exact thinSize hn h.positive h.large ((cSub ..).trans hu)
      (h.basic.2.trans ((threshold h J).trans (mem_filter.mp hg).2))
  have hcost : sz (R.biUnion B) ≤ 2*δ^(depth r)*N^K.card := by
    refine (unionLe R B hB).trans ?_
    refine (mul_le_mul_of_nonneg_right hR (show 0 ≤ 2*(δ^(depth r)*N) by
      have := h.positive;have := h.total;positivity)).trans_eq ?_
    have he : N^(K.card-1)*N = N^K.card := by
      rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
    calc
      _ = 2*δ^(depth r)*(N^(K.card-1)*N) := by ring
      _ = _ := by rw [he]
  have sub : botch G o U Z K I (insert i J) δ N ⊆
      botch G o U Z K I J δ N ∪ R.biUnion B := by
    intro f hf
    obtain ⟨ht,hl⟩ := mem_filter.mp hf
    rcases lt_or_ge (sz (choices G U I J f)) (δ^(second r+J.card)*N) with hl'|hl'
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hl'⟩)
    apply mem_union_right
    rw [cInsert,card_insert_of_notMem hj,← Nat.add_assoc,pow_succ] at hl
    let g := Function.update f i o
    have he : choices G U I J g = choices G U I J f := cUpdate hi' hj G U f o
    refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨drop ht i,he.symm ▸ hl'⟩,?_⟩
    refine mem_image.mpr ⟨f i,?_,by simp [g]⟩
    have hv : sz (trace Gᶜ (f i) (choices G U I J g)) < δ*sz (choices G U I J g) := by
      rw [he]
      linarith only [hl,mul_le_mul_of_nonneg_left hl' h.positive.le]
    exact mem_filter.mpr ⟨hz ((memT.mp ht).1 i hi),hv⟩
  exact (Count.mono sub).trans ((unionSize ..).trans (add_le_add (le_refl _) hcost))

end SixVertexEH.Asymmetric
end
end

-- Source RmAll.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

theorem allLoss (h : Bounds r s δ N) (hn : ¬ Pair G A δ (δ^(depth r)*N))
    (hu : U ⊆ A) (hz : Z ⊆ A) (hA : sz A ≤ N) (o : V)
    (hm : sz (miss G o U Z K (δ^(second r)*N)) ≤ δ^(r*third r+2)*N^K.card)
    (hi : I ⊆ K) (hj : J ⊆ K) (hd : Disjoint J I) :
    sz (botch G o U Z K I J δ N) ≤
      δ^(r*third r+2)*N^K.card + J.card*(2*δ^(depth r)*N^K.card) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.cast_zero,zero_mul,add_zero]
    refine (Count.mono ?_).trans hm
    intro f hf
    obtain ⟨ht,hb⟩ := mem_filter.mp hf
    rw [card_empty,Nat.add_zero] at hb
    refine mem_filter.mpr ⟨ht,lt_of_le_of_lt (Count.mono ?_) hb⟩
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact memChoices.mpr ⟨⟨hx,fun i h => he _ (hi h)⟩,by simp⟩
  | @insert i J hij ih =>
    rw [insert_subset_iff] at hj
    rw [Finset.disjoint_insert_left] at hd
    have he := oneLoss h hn hu hz hA hj.1 hd.1 hij o
    rw [card_insert_of_notMem hij,Nat.cast_add,Nat.cast_one]
    linarith only [he,ih hj.2 hd.2]

theorem botchSize (h : Bounds r s δ N) (K J : Finset (Fin r)) :
    δ^(r*third r+2)*N^K.card + J.card*(2*δ^(depth r)*N^K.card) ≤
    δ * (δ^(third r)*N)^K.card := by
  have hp := h.positive
  have ht := h.total
  have hc : J.card ≤ r := by simpa using card_le_univ J
  have hc' : K.card ≤ r := by simpa using card_le_univ K
  have hs : (J.card:ℝ)*δ ≤ 1/32 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp.le).trans h.smallR
  have hx : δ^4 ≤ δ := by simpa using pow_le_pow_of_le_one hp.le h.unit (by decide : 1 ≤ 4)
  have hy : (J.card:ℝ)*δ^4 ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hs
  have hz : δ^2 + J.card*(2*δ^5) ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_right hy hp.le,
      mul_le_mul_of_nonneg_right h.small hp.le,hp]
  have he : δ^(r*third r) ≤ δ^(third r*K.card) := by
    apply pow_le_pow_of_le_one hp.le h.unit
    rw [Nat.mul_comm r]
    exact Nat.mul_le_mul_left _ hc'
  calc
    _ = (δ^2 + J.card*(2*δ^5))*δ^(r*third r)*N^K.card := by
      rw [depth,pow_add,pow_add]
      ring
    _ ≤ δ*δ^(third r*K.card)*N^K.card := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

end SixVertexEH.Asymmetric
end
end

-- Source RmCopy.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

structure Copy (H : SimpleGraph (Fin r)) (G : SimpleGraph V)
    (K : Finset (Fin r)) (f : Fin r → V) : Prop where
  ne : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → f i ≠ f j
  bits : ∀ i ∈ K, ∀ j ∈ K, G.Adj (f i) (f j) ↔ H.Adj i j

def embeddings (H : SimpleGraph (Fin r)) (G : SimpleGraph V) (o : V) (U : Finset V)
    (K : Finset (Fin r)) := (tuples o U K).filter (Copy H G K)

def candidates (H : SimpleGraph (Fin r)) (G : SimpleGraph V) (U : Finset V)
    (i : Fin r) (K : Finset (Fin r)) (f : Fin r → V) :=
  choices G U (K.filter (H.Adj i)) (K.filter (fun j => ¬H.Adj i j)) f

theorem addCopy (hi : i ∉ K) (hz : Z ⊆ U) (hf : f ∈ embeddings H G o Z K)
    (hx : x ∈ candidates H G U i K f) :
    Function.update f i x ∈ embeddings H G o U (insert i K) := by
  obtain ⟨ht,hc⟩ := mem_filter.mp hf
  obtain ⟨hf,ho⟩ := memT.mp ht
  obtain ⟨⟨hx,he⟩,hn⟩ := memChoices.mp hx
  have eq (j) (hj : j ∈ K) := Function.update_of_ne
    (show j ≠ i from fun e => hi (e ▸ hj)) x f
  have extra (j) (hj : j ∈ K) : x ≠ f j ∧ (G.Adj x (f j) ↔ H.Adj i j) := by
    by_cases h : H.Adj i j
    · have ha := (he j (mem_filter.mpr ⟨hj,h⟩)).symm
      exact ⟨ha.ne,iff_of_true ha h⟩
    have ha := (hn j (mem_filter.mpr ⟨hj,h⟩)).symm
    exact ⟨ha.ne,iff_of_false ha.2 h⟩
  refine mem_filter.mpr ⟨memT.mpr ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rwa [Function.update_self]
    rw [eq j h]
    exact hz (hf j h)
  · intro j hj
    rw [mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1,ho j hj.2]
  · intro j hj k hk hne
    rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hk with e|e
    · exact (hne (h.trans e.symm)).elim
    · rw [h,Function.update_self,eq k e]
      exact (extra k e).1
    · rw [e,Function.update_self,eq j h]
      exact (extra j h).1.symm
    rw [eq j h,eq k e]
    exact hc.ne _ h _ e hne
  intro j hj k hk
  rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hk with e|e
  · simp [h,e]
  · rw [h,Function.update_self,eq k e]
    exact (extra k e).2
  · rw [e,Function.update_self,eq j h,adj_comm,adj_comm (G:=H)]
    exact (extra j h).2
  rw [eq j h,eq k e]
  exact hc.bits _ h _ e

theorem grow (hi : i ∉ K) (hz : Z ⊆ U) {T : Finset (Fin r → V)}
    (ht : T ⊆ embeddings H G o Z K)
    (hm : ∀ f ∈ T, m ≤ sz (candidates H G U i K f)) :
    sz T * m ≤ sz (embeddings H G o U (insert i K)) := by
  let B := fun f => extend i f (candidates H G U i K f)
  have hd : (T : Set (Fin r → V)).PairwiseDisjoint B := fun f hf g hg hne =>
    extendDisj (mem_filter.mp (ht hf)).1 (mem_filter.mp (ht hg)).1 hi hne
  have hs : T.biUnion B ⊆ embeddings H G o U (insert i K) := by
    intro g hg
    obtain ⟨f,hf,hg⟩ := mem_biUnion.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact addCopy hi hz (ht hf) hx
  refine le_trans ?_ (Count.mono hs)
  unfold sz
  rw [card_biUnion hd,Nat.cast_sum]
  refine le_trans (by simp : (T.card:ℝ)*m ≤ ∑ _f ∈ T, m) (sum_le_sum ?_)
  intro f hf
  change m ≤ sz (extend i f _)
  rw [extendSize]
  exact hm f hf

end SixVertexEH.Asymmetric
end
end

-- Source RmBack.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def target (δ N : ℝ) (r k : ℕ) :=
  (1-k*δ)*(δ^(third r)*N)^k

theorem surviving (h : Bounds r s δ N) (hn : ¬ Pair G A δ (δ^(depth r)*N))
    (hu : U ⊆ A) (hz : Z ⊆ U) (hA : sz A ≤ N) (hi : i ∉ K)
    (hm : sz (miss G o U Z K (δ^(second r)*N)) ≤ δ^(r*third r+2)*N^K.card)
    (he : target δ N r K.card ≤ sz (embeddings H G o Z K)) :
    target δ N r (insert i K).card ≤ sz (embeddings H G o U (insert i K)) := by
  let I := K.filter (H.Adj i)
  let J := K.filter fun j => ¬H.Adj i j
  have hd : Disjoint J I := Finset.disjoint_left.mpr fun _ hj hi =>
    (mem_filter.mp hj).2 (mem_filter.mp hi).2
  let B := botch G o U Z K I J δ N
  have hb : sz B ≤ δ * (δ^(third r)*N)^K.card :=
    (allLoss h hn hu (hz.trans hu) hA o hm (filter_subset _ _) (filter_subset _ _) hd).trans
      (botchSize h K J)
  let E := embeddings H G o Z K
  let T := E \ B
  have sub : E ⊆ T ∪ B := by
    intro f hf
    by_cases h : f ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hf,h⟩)
  have hT : (1-(K.card+1:ℕ)*δ)*(δ^(third r)*N)^K.card ≤ sz T := by
    rw [Nat.cast_add,Nat.cast_one]
    change target δ N r K.card ≤ sz E at he
    unfold target at he
    linarith only [he,(Count.mono sub).trans (unionSize T B),hb]
  have good (f) (hf : f ∈ T) : δ^(third r)*N ≤ sz (candidates H G U i K f) := by
    obtain ⟨hf,hf'⟩ := mem_sdiff.mp hf
    refine (threshold h J).trans (le_of_not_gt ?_)
    exact fun e => hf' (mem_filter.mpr ⟨(mem_filter.mp hf).1,e⟩)
  rw [card_insert_of_notMem hi,target,pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hT (mul_nonneg (pow_nonneg h.positive.le _) h.total.le)).trans
    (grow hi hz (show T ⊆ E from sdiff_subset) good)

theorem backwards [Fintype V] (h : Bounds r s δ N) (hn : ¬ Pair G A δ (δ^(depth r)*N))
    (hs : G.indepNum < s) (hA : sz A ≤ N) (H : SimpleGraph (Fin r)) (o : V)
    (K : Finset (Fin r)) (hu : U ⊆ A)
    (hsize : δ^(4*r*(r-K.card))*N ≤ sz U) :
    target δ N r K.card ≤ sz (embeddings H G o U K) := by
  induction K using Finset.induction_on generalizing U with
  | empty =>
    have hm : (fun _ => o) ∈ embeddings H G o U (∅ : Finset (Fin r)) := by
      exact mem_filter.mpr ⟨memT.mpr ⟨by simp,by simp⟩,⟨by simp,by simp⟩⟩
    have hc := card_pos.mpr ⟨_,hm⟩
    simp only [target,card_empty,Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul,sz]
    exact_mod_cast hc
  | @insert i K hi ih =>
    have hk : K.card + 1 ≤ r := by
      simpa [card_insert_of_notMem hi] using card_le_univ (insert i K)
    rw [card_insert_of_notMem hi] at hsize
    have ht : δ^(first r)*N ≤ sz U := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ h.total.le) hsize
      apply pow_le_pow_of_le_one h.positive.le h.unit
      rw [first,sq,← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    obtain ⟨Z,hz,hZ,hm⟩ := choosePool h hs ht ((Count.mono hu).trans hA) o K
    apply surviving h hn hu hz hA hi hm
    apply ih (hz.trans hu)
    have eq : 4*r*(r-K.card) = 4*r+4*r*(r-(K.card+1)) := by
      rw [show r-K.card = 1+(r-(K.card+1)) by omega,Nat.mul_add,Nat.mul_one]
    rw [eq,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsize (pow_nonneg h.positive.le _)).trans hZ

end SixVertexEH.Asymmetric
end
end

-- Source RmPair.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

theorem getPair [Fintype V] (h : Bounds r s δ (sz A)) (hs : G.indepNum < s)
    (hg : Avoids G H) : Pair G A δ (δ^(depth r)*sz A) := by
  by_contra hn
  obtain ⟨o,_⟩ := Count.nonempty h.total
  have he := backwards h hn hs le_rfl H o univ (Subset.refl A) (by simp)
  have ht : 0 < target δ (sz A) r (univ : Finset (Fin r)).card := by
    rw [target,card_univ,Fintype.card_fin]
    have hp := h.positive
    have hN := h.total
    exact mul_pos (by linarith only [h.smallR]) (by positivity)
  obtain ⟨f,hf⟩ := Count.nonempty (ht.trans_le he)
  have hc := (mem_filter.mp hf).2
  exact hg ⟨⟨⟨f,fun i j eq => by
    by_contra hne
    exact hc.ne i (mem_univ _) j (mem_univ _) hne eq⟩,
    fun {i j} => hc.bits i (mem_univ _) j (mem_univ _)⟩⟩

theorem common (h : Pair G A δ z) (hz : 0 < z)
    (hk : 4*(j:ℝ)*δ ≤ 1)
    (hx : ∀ X ⊆ A, z ≤ sz X → ∃ C ⊆ X, C.card = j ∧ G.IsClique C)
    (hy : ∀ X ⊆ A, z/2 ≤ sz X → ∃ C ⊆ X, C.card = j ∧ G.IsClique C) :
    ∃ C ⊆ A, C.card = j+j ∧ G.IsClique C := by
  obtain ⟨X,hX,Y,hY,hD,hx',hy',hb⟩ := h
  obtain ⟨C,hC,hj,hc⟩ := hx X hX hx'
  let B := C.biUnion fun v => trace Gᶜ v Y
  have hy₀ := hz.trans_le hy'
  have hB : sz B ≤ sz Y/2 := by
    refine (Count.biBound ..).trans ((sum_le_sum (fun v hv => hb v (hC hv))).trans ?_)
    rw [sum_const,nsmul_eq_mul,hj]
    linarith only [mul_le_mul_of_nonneg_right hk hy₀.le]
  obtain ⟨D,hD',hj',hd'⟩ := hy (Y \ B) (sdiff_subset.trans hY)
    (by linarith only [hB,hy',eraseCost Y B])
  have hs : D ⊆ Y := hD'.trans sdiff_subset
  have dis := hD.mono hC hs
  have adj (x) (hx : x ∈ C) (y) (hy : y ∈ D) : G.Adj x y := by
    have he : x ≠ y := fun e => Finset.disjoint_left.mp dis hx (e.symm ▸ hy)
    by_contra hn
    have ht (J : SimpleGraph V) (e : J.Adj x y) : y ∈ trace J x Y := mem_filter.mpr ⟨hs hy,e⟩
    exact (mem_sdiff.mp (hD' hy)).2 (mem_biUnion.mpr ⟨x,hx,ht Gᶜ ⟨he,hn⟩⟩)
  refine ⟨C ∪ D,union_subset (hC.trans hX) (hs.trans hY),?_,?_⟩
  · rw [card_union_of_disjoint dis,hj,hj']
  intro x hx y hy hne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hc hx hy hne
  · exact adj x hx y hy
  · exact (adj y hy x hx).symm
  exact hd' hx hy hne

end SixVertexEH.Asymmetric
end
end

-- Source RmClique.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

def step (r : ℕ) (δ : ℝ) := 2/δ^(depth r)

theorem clique [Fintype V] (hr : 2 ≤ r) (hp : 0 < δ) (hd : δ ≤ 1/32)
    (hr' : r*δ ≤ 1/32) (hs' : s*δ ≤ 1/16)
    (hs : G.indepNum < s) (hg : Avoids G H)
    (hj : 2^j ≤ 2*s) (ha : step r δ ^ j ≤ sz A) :
    ∃ C ⊆ A, C.card = 2^j ∧ G.IsClique C := by
  induction j generalizing A with
  | zero =>
    rw [pow_zero] at ha
    obtain ⟨x,hx⟩ := Count.nonempty ((by norm_num : (0:ℝ) < 1).trans_le ha)
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ j ih =>
    have hd' : δ^(depth r) ≤ 1 := pow_le_one₀ hp.le (by linarith)
    have hstep : 1 ≤ step r δ := by
      rw [step,le_div_iff₀ (by positivity)]
      linarith
    have h₁ := one_le_pow₀ hstep (n:=j)
    have hsize : step r δ ^ j ≤ δ^(depth r)*sz A/2 := by
      rw [pow_succ,step,mul_div_assoc',div_le_iff₀ (by positivity)] at ha
      unfold step
      linarith only [ha]
    have hl : 1 ≤ δ^(depth r)*sz A := by linarith only [hsize,h₁]
    have hpos : 0 < sz A := (by positivity : 0 < step r δ^(j+1)).trans_le ha
    have h := getPair ⟨hr,hp,hd,hr',hs',hpos,hl⟩ hs hg
    have hk : 2^j ≤ s := by rw [pow_succ] at hj;omega
    have hx : 4*((2^j:ℕ):ℝ)*δ ≤ 1 := by
      linarith only [hs',mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : ((2^j:ℕ):ℝ) ≤ s) hp.le]
    rw [pow_succ,mul_two]
    exact common h (by linarith only [hl]) hx
      (fun _ _ h' => ih (by omega) (by linarith only [hsize,h',hl]))
      (fun _ _ h' => ih (by omega) (hsize.trans h'))

def rate (r s : ℕ) : ℝ := 1/(16*r*s)

theorem rateFacts (hr : 2 ≤ r) (hs : 2 ≤ s) :
    0 < rate r s ∧ rate r s ≤ 1/32 ∧ (r:ℝ)*rate r s ≤ 1/32 ∧ (s:ℝ)*rate r s ≤ 1/16 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  unfold rate
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    linarith
  field_simp
  linarith

theorem stepGe (hr : 2 ≤ r) (hs : 2 ≤ s) : 1 ≤ step r (rate r s) := by
  obtain ⟨hp,hu,_⟩ := rateFacts hr hs
  rw [step,le_div_iff₀ (by positivity)]
  have h : rate r s ^ depth r ≤ 1 := pow_le_one₀ hp.le (by linarith)
  linarith

end SixVertexEH.Asymmetric
end
end

-- Source RmLogs.lean
section
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical BigOperators
namespace SixVertexEH.Asymmetric
variable {V : Type} {G : SimpleGraph V} {U X Y W Z A : Finset V} {x y o : V}
  {r s t j l : ℕ} {H : SimpleGraph (Fin r)} {I J K : Finset (Fin r)}
  {i : Fin r} {f g : Fin r → V} {δ m z N a b : ℝ}

open Real

def constant (r : ℕ) : ℝ := 2*(1 + depth r * (logb 2 (16*r) + 1))

theorem baseLog (hs : 2 ≤ s) : 1 ≤ logb 2 (s:ℝ) := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ s by exact_mod_cast hs)
  rwa [logb_self_eq_one (by norm_num)] at h

theorem roundLog (hs : 2 ≤ s) :
    s ≤ 2 ^ ⌈logb 2 (s:ℝ)⌉₊ ∧ 2 ^ ⌈logb 2 (s:ℝ)⌉₊ ≤ 2*s ∧
    (⌈logb 2 (s:ℝ)⌉₊:ℝ) ≤ 2*logb 2 (s:ℝ) := by
  have hl := baseLog hs
  let x := logb 2 (s:ℝ)
  have hh : (2:ℝ)^x = s := rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ x from le_trans zero_le_one hl)
  have ha := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₁
  have hb := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₂.le
  rw [hh,rpow_natCast] at ha
  rw [rpow_natCast,rpow_add_one (by norm_num),hh,mul_comm] at hb
  have h₃ : s ≤ 2^⌈x⌉₊ := by exact_mod_cast ha
  have h₄ : 2^⌈x⌉₊ ≤ 2*s := by exact_mod_cast hb
  refine ⟨h₃,h₄,?_⟩
  change (⌈x⌉₊:ℝ) ≤ 2*x
  change 1 ≤ x at hl
  linarith only [h₂,hl]

theorem logStep (hr : 2 ≤ r) (hs : 2 ≤ s) :
    logb 2 (step r (rate r s)) ≤ (1+depth r*(logb 2 (16*r)+1)) * logb 2 (s:ℝ) := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have ht := logb_nonneg hb (by linarith : (1:ℝ) ≤ 16*r)
  have hl := baseLog hs
  have he : step r (rate r s) = 2*(16*(r:ℝ)*s)^depth r := by
    rw [step,rate,one_div,inv_pow,div_inv_eq_mul]
  rw [he,logb_mul (by positivity) (by positivity),logb_self_eq_one hb,logb_pow,
    logb_mul (by positivity) (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right ht hl) (Nat.cast_nonneg (depth r))]

theorem orderLog [Fintype V] (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) (hts : t ≤ s)
    (hg : Avoids G H) (hi : G.indepNum < s) (hc : G.cliqueNum < t) :
    logb 2 (Fintype.card V:ℝ) ≤ constant r * logb 2 (s:ℝ) * logb 2 (t:ℝ) := by
  let B := step r (rate r s)
  let j := ⌈logb 2 (t:ℝ)⌉₊
  obtain ⟨hl,hu,hj⟩ := roundLog ht
  have hx : (Fintype.card V:ℝ) < B^j := by
    by_contra! h
    obtain ⟨hp,hd,hr',hs'⟩ := rateFacts hr hs
    obtain ⟨C,_,hC,hcl⟩ := clique (A:=univ) hr hp hd hr' hs' hi hg
      (hu.trans (Nat.mul_le_mul_left _ hts)) (by rw [Count.univ];exact h)
    exact hc.not_ge (hl.trans (hC ▸ hcl.card_le_cliqueNum))
  have hb : 1 ≤ B := stepGe hr hs
  have hpos := logb_nonneg (by norm_num : (1:ℝ) < 2) (one_le_pow₀ hb (n:=j))
  have hlog : logb 2 (Fintype.card V:ℝ) ≤ logb 2 (B^j) := by
    rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)).eq_or_lt with h|h
    · rw [← h,logb_zero]
      exact hpos
    exact logb_le_logb_of_le (by norm_num) h hx.le
  rw [logb_pow] at hlog
  have he := mul_le_mul hj (logStep hr hs) (logb_nonneg (by norm_num) hb)
    (by linarith only [baseLog ht] : 0 ≤ 2*logb 2 (t:ℝ))
  change _ ≤ j * logb 2 (step r (rate r s)) at hlog
  unfold j at hlog
  unfold constant
  linarith only [he,hlog]

end SixVertexEH.Asymmetric
end
end

-- Source RmEnd.lean
section
noncomputable section
open SimpleGraph Real
open scoped Classical
namespace SixVertexEH

/-- Orders admissible for the asymmetric induced Ramsey problem. -/
def admOrders {V : Type} (H : SimpleGraph V) (s t : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin n), Avoids G H ∧ G.indepNum < s ∧ G.cliqueNum < t}


namespace Asymmetric
variable {r s t : ℕ} {H : SimpleGraph (Fin r)}

theorem admissibleOne (H : SimpleGraph (Fin r)) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    1 ∈ admOrders H s t := by
  let G : SimpleGraph (Fin 1) := ⊥
  have small (K : SimpleGraph (Fin 1)) : K.cliqueNum ≤ 1 := by
    obtain ⟨X,hX⟩ := K.exists_isNClique_cliqueNum
    rw [← hX.card_eq]
    simpa using Finset.card_le_univ X
  have hi : G.indepNum ≤ 1 := by simpa using small Gᶜ
  refine ⟨G,?_,lt_of_le_of_lt hi hs,lt_of_le_of_lt (small G) ht⟩
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective _ f.injective
  simp only [Fintype.card_fin] at h
  omega

theorem logarithm (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t)
    {n : ℕ} (hn : n ∈ admOrders H s t) :
    logb 2 (n:ℝ) ≤ constant r * logb 2 (s:ℝ) * logb 2 (t:ℝ) := by
  obtain ⟨G,hg,hi,hc⟩ := hn
  rcases le_total t s with h|h
  · simpa only [Fintype.card_fin] using orderLog hr hs ht h hg hi hc
  have ha : Avoids Gᶜ Hᶜ := by
    rintro ⟨f⟩
    have e := Embedding.complEquiv f
    rw [compl_compl,compl_compl] at e
    exact hg ⟨e⟩
  have hh := orderLog hr ht hs h ha (by rwa [indepNum_compl]) (by rwa [cliqueNum_compl])
  rw [Fintype.card_fin,mul_right_comm] at hh
  exact hh

theorem bounded (H : SimpleGraph (Fin r)) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    BddAbove (admOrders H s t) := by
  let M := constant r * logb 2 (s:ℝ) * logb 2 (t:ℝ)
  refine ⟨⌈(2:ℝ)^M⌉₊,?_⟩
  intro n hn
  by_cases hz : n = 0
  · rw [hz];exact Nat.zero_le _
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (logarithm hr hs ht hn)
  rw [rpow_logb (by norm_num) (by norm_num) (by positivity)] at h
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

end Asymmetric

/-- Proposition 20.4. An explicit maximum avoids any convention for the
supremum of an unbounded set of natural numbers. The constant depends only on r. -/
theorem prop_20_4 (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, ∀ (H : SimpleGraph (Fin r)) (s t : ℕ), 2 ≤ s → 2 ≤ t →
    ∃ n : ℕ, IsGreatest (admOrders H s t) n ∧
      Real.logb 2 (n : ℝ) ≤ C * Real.logb 2 (s : ℝ) * Real.logb 2 (t : ℝ) := by

  refine ⟨Asymmetric.constant r,?_⟩
  intro H s t hs ht
  have hb := Asymmetric.bounded H hr hs ht
  have hm := Nat.sSup_mem (show (admOrders H s t).Nonempty from
    ⟨1,Asymmetric.admissibleOne H hr hs ht⟩) hb
  exact ⟨_,⟨hm,fun _ => le_csSup hb⟩,Asymmetric.logarithm hr hs ht hm⟩

end SixVertexEH
end
end
