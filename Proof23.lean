import Proof22

-- Source BAvg.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def avg (S : Finset I) (g : I → ℝ) := (∑ i ∈ S, g i) / sz S

theorem avgEq (S : Finset I) (g : I → ℝ) :
    avg S g = mean S (fun _ => 1 / sz S) g := by
  rw [avg,mean,← Finset.mul_sum,one_div,div_eq_mul_inv,mul_comm]

theorem avgLe {g h : I → ℝ} (hh : ∀ i ∈ S, g i ≤ h i) : avg S g ≤ avg S h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum hh) (Count.nn S)

theorem avgConst (hs : 0 < sz S) (m : ℝ) : avg S (fun _ => m) = m := by
  rw [avg,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ m hs.ne'

theorem avgBound (hs : 0 < sz S) {g : I → ℝ} (hg : ∀ i ∈ S, g i ≤ m) :
    avg S g ≤ m := (avgLe hg).trans_eq (avgConst hs m)

theorem avgNN {g : I → ℝ} (hg : ∀ i ∈ S, 0 ≤ g i) : 0 ≤ avg S g :=
  div_nonneg (Finset.sum_nonneg hg) (Count.nn S)

theorem avgAdd (S : Finset I) (g h : I → ℝ) :
    avg S (fun i => g i + h i) = avg S g + avg S h := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem divide (S : Finset I) (g : I → ℝ) (d : ℝ) :
    (∑ i ∈ S, g i) / d = ∑ i ∈ S, g i / d := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem avgSwap {T : Type} (S : Finset I) (X : Finset T) (g : I → T → ℝ) :
    avg S (fun i => avg X (g i)) = avg X (fun x => avg S (fun i => g i x)) := by
  simp only [avg,← divide]
  rw [Finset.sum_comm,div_right_comm]

theorem mix {T : Type} (S : Finset I) (π : I → ℝ) (X : Finset T) (g : I → T → ℝ) :
    mean S π (fun i => avg X (g i)) = avg X (fun x => mean S π (fun i => g i x)) := by
  simp only [avg,mean,← mul_div_assoc,Finset.mul_sum,← divide]
  rw [Finset.sum_comm]

def cell (J : SimpleGraph V) (P W : Finset V) (x : V) :=
  W.filter (fun y => trace J y P = trace J x P)

theorem home (J : SimpleGraph V) (P : Finset V) (hx : x ∈ W) :
    x ∈ cell J P W x := Finset.mem_filter.mpr ⟨hx,rfl⟩

theorem cellPos (J : SimpleGraph V) (P : Finset V) (hx : x ∈ W) :
    0 < sz (cell J P W x) := Count.pos ⟨x,home J P hx⟩

theorem agree (hx : x ∈ W) (hy : y ∈ cell J P W x) :
    x ∈ cell J P W y ∧ cell J P W y = cell J P W x := by
  have he := (Finset.mem_filter.mp hy).2
  refine ⟨Finset.mem_filter.mpr ⟨hx,he.symm⟩,?_⟩
  simp only [cell,he]

theorem redraw (J : SimpleGraph V) (P W : Finset V) (g : V → ℝ) :
    avg W (fun x => avg (cell J P W x) g) = avg W g := by
  unfold avg
  congr 1
  have he (x) : (∑ y ∈ cell J P W x, g y) / sz (cell J P W x) =
      ∑ y ∈ W, if y ∈ cell J P W x then g y / sz (cell J P W x) else 0 := by
    rw [← Finset.sum_filter,← divide,show W.filter (fun y => y ∈ cell J P W x) =
      cell J P W x by ext; simp [cell]]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hh (x) (hx : x ∈ W) :
      (if y ∈ cell J P W x then g y / sz (cell J P W x) else 0) =
      if x ∈ cell J P W y then g y / sz (cell J P W y) else 0 := by
    by_cases h : y ∈ cell J P W x
    · rw [ite_eq_left h,ite_eq_left (agree hx h).1,(agree hx h).2]
    rw [ite_eq_right h,ite_eq_right (fun h' => h (agree hy h').1)]
  rw [Finset.sum_congr rfl hh,← Finset.sum_filter,show W.filter (fun x => x ∈ cell J P W y) =
    cell J P W y by ext; simp [cell],Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (cellPos J P hy).ne'

end SixVertexEH.Sample
end
end

-- Source BInc.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def points (J : SimpleGraph V) (R B : Finset V) :=
  (R ×ˢ B).filter (fun e => J.Adj e.1 e.2)

def coin (J : SimpleGraph V) (R B : Finset V) (e : V × V) :=
  (1/sz R)*(1/sz (trace J e.1 B))

def part (J : SimpleGraph V) (P B : Finset V) (e : V × V) :=
  cell J P (trace J e.1 B) e.2

theorem point {e : V × V} :
    e ∈ points J R B ↔ e.1 ∈ R ∧ e.2 ∈ trace J e.1 B := by
  simp only [points,Finset.mem_filter,Finset.mem_product,trace,and_assoc]

theorem partHome {e : V × V} (he : e ∈ points J R B) (P : Finset V) :
    e.2 ∈ part J P B e := home J P (point.mp he).2

theorem partSub (J : SimpleGraph V) (P B : Finset V) (e : V × V) :
    part J P B e ⊆ trace J e.1 B := Finset.filter_subset _ _

theorem sampling (J : SimpleGraph V) (R B : Finset V) (g : V × V → ℝ) :
    mean (points J R B) (coin J R B) g =
      avg R (fun a => avg (trace J a B) (fun x => g (a,x))) := by
  simp only [avgEq,mean,points,Finset.sum_filter,Finset.sum_product,coin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold trace
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp [mul_assoc]

theorem marginal (h : ColumnSetting J A B R N q) (hq : 0 < q) :
    Marginal (points J R B) (coin J R B) Prod.snd B (incidence J R B) := by
  refine ⟨fun e _ => mul_nonneg (div_nonneg (by norm_num) (Count.nn _))
    (div_nonneg (by norm_num) (Count.nn _)),?_,incidenceLaw h hq,?_⟩
  · rw [sampling]
    have he (a) (ha : a ∈ R) : avg (trace J a B) (fun _ => (1:ℝ)) = 1 :=
      avgConst (rowPos h hq ha) _
    rw [avg,Finset.sum_congr rfl he]
    exact avgConst (rowsPos h hq) 1
  intro g
  rw [sampling]
  simp only [mean,incidence,avg,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm (s:=B)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold trace
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_filter,hx,true_and]
  split <;> ring

theorem sameLaw (J : SimpleGraph V) (P R B : Finset V) (g : V → ℝ) :
    mean (points J R B) (coin J R B) (fun e => avg (part J P B e) g) =
      mean (points J R B) (coin J R B) (fun e => g e.2) := by
  rw [sampling,sampling]
  simp only [part,redraw]

end SixVertexEH.Sample
end
end

-- Source BFee.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def small (J : SimpleGraph V) (P W : Finset V) (m : ℝ) :=
  W.filter (fun x => sz (cell J P W x) < m)

def fee (J : SimpleGraph V) (P B : Finset V) (m : ℝ) (e : V × V) : ℝ :=
  if sz (part J P B e) < m then 1 else 0

theorem feeNN (J : SimpleGraph V) (P B : Finset V) (m : ℝ) (e : V × V) :
    0 ≤ fee J P B m e := by unfold fee; split <;> norm_num

theorem smallBound (hd : 0 < d) (h : ∀ U ⊆ W, d ≤ sz U → Profile.Large J P U m) :
    sz (small J P W m) < d := by
  by_contra! hn
  obtain ⟨X,hx,hw,he⟩ := h _ (Finset.filter_subset _ _) hn
  obtain ⟨z,hz⟩ := Count.nonempty (hd.trans_le hn)
  have hm := (Count.nn _).trans_lt (Finset.mem_filter.mp hz).2
  obtain ⟨x,hx'⟩ := Count.nonempty (hm.trans_le hw)
  have hs : X ⊆ cell J P W x := fun y hy =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hx hy)).1,he y hy x hx'⟩
  exact (not_lt.mpr (hw.trans (Count.mono hs))) (Finset.mem_filter.mp (hx hx')).2

theorem feeRow (J : SimpleGraph V) (P B : Finset V) (m : ℝ) (a : V) :
    avg (trace J a B) (fun x => fee J P B m (a,x)) =
      sz (small J P (trace J a B) m) / sz (trace J a B) := by
  simp only [avg,fee]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem feeBound (h : ColumnSetting J A B R N q) (hq : 0 < q)
    (he : D ⊆ R) (hd : sz D ≤ q^((1:ℝ)/20)*sz R)
    (hg : ∀ a ∈ R \ D, ∀ U ⊆ trace J a B, q^3*N ≤ sz U → Profile.Large J P U m) :
    mean (points J R B) (coin J R B) (fee J P B m) ≤ q^((1:ℝ)/20)+q := by
  rw [sampling,avg,div_le_iff₀ (rowsPos h hq)]
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
  have hw (a) (ha : a ∈ R) :
      avg (trace J a B) (fun x => fee J P B m (a,x)) ≤ (if a ∈ D then 1 else 0) + q := by
    rw [feeRow,div_le_iff₀ (rowPos h hq ha)]
    split
    next h' =>
      exact (Count.mono (Finset.filter_subset _ _)).trans
        (le_mul_of_one_le_left (Count.nn _) (by linarith))
    next h' =>
      have hh := smallBound (show 0 < q^3*N by positivity) (hg a (Finset.mem_sdiff.mpr ⟨ha,h'⟩))
      linarith only [hh,mul_le_mul_of_nonneg_left (h.row_degree a ha) hq.le]
  refine (Finset.sum_le_sum hw).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,show R.filter (fun a => a ∈ D) = D by
    ext a; exact Finset.mem_filter.trans (and_iff_right_of_imp fun hh => he hh),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  unfold sz at hd ⊢
  linarith only [hd]

end SixVertexEH.Sample
end
end

-- Source BTally.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def tally (B : Finset V) (D : Finset (V × V)) (x : V) :=
  ∑ y ∈ B, if (x,y) ∈ D then (1:ℝ) else 0

theorem tallyNN (B : Finset V) (D : Finset (V × V)) (x : V) : 0 ≤ tally B D x :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem tallySum {T : Finset (V × V)} (ht : T ⊆ B ×ˢ B) (hx : X ⊆ B) :
    (∑ x ∈ X, tally B T x) ≤ sz T := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => tallyNN ..)).trans ?_
  unfold tally
  rw [← Finset.sum_product' (f:=fun x y => if (x,y) ∈ T then (1:ℝ) else 0),
    ← Finset.sum_filter,show (B ×ˢ B).filter (fun e => e ∈ T) = T by
      ext e; exact Finset.mem_filter.trans (and_iff_right_of_imp fun hh => ht hh)]
  simp [sz]

theorem charge (h : ColumnSetting J A B R N q) (hq : 0 < q)
    {T : Finset (V × V)} (ht : T ⊆ B ×ˢ B) (hs : sz T ≤ q^100*(N:ℝ)^2) :
    mean (points J R B) (coin J R B) (fun e => tally B T e.2 / (q^10*N)) ≤ q^88 := by
  rw [sampling]
  apply avgBound (rowsPos h hq)
  intro a ha
  rw [avg,← divide,div_le_iff₀ (rowPos h hq ha)]
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
  rw [div_le_iff₀ (by positivity)]
  refine (tallySum ht (Count.traceSub ..)).trans (hs.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (h.row_degree a ha)
    (by positivity : 0 ≤ q^98*N)]

theorem within (h : Law B μ) (hd : 0 ≤ δ) (hm : 0 < m)
    {e : V × V} (he : e ∈ points J R B) (P : Finset V) :
    avg (part J P B e) (delta J B μ e.2) ≤
      δ + fee J P B m e + tally B (far J B P μ δ) e.2 / m := by
  let U := part J P B e
  let T := far J B P μ δ
  have hh : 0 < sz U := Count.pos ⟨_,partHome he P⟩
  have hn := tallyNN B T e.2
  by_cases hu : sz U < m
  · refine (avgBound hh (fun _ _ => deltaLe h J e.2 _)).trans ?_
    rw [fee,ite_eq_left hu]
    linarith only [hd,div_nonneg hn hm.le]
  have hs : (∑ y ∈ U, delta J B μ e.2 y) ≤
      ∑ y ∈ U, (δ + if (e.2,y) ∈ T then 1 else 0) := by
    refine Finset.sum_le_sum fun y hy => ?_
    split
    · exact (deltaLe h J _ _).trans (le_add_of_nonneg_left hd)
    next hh =>
      rw [add_zero]
      by_contra! hl
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Count.traceSub _ _ _ (point.mp he).2, Count.traceSub _ _ _ (partSub J P B e hy)⟩,
        hl,(Finset.mem_filter.mp hy).2.symm⟩)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  have hb : (∑ y ∈ U, if (e.2,y) ∈ T then (1:ℝ) else 0) ≤ tally B T e.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ((partSub J P B e).trans (Count.traceSub ..))
      (fun _ _ _ => by split <;> norm_num)
  rw [fee,ite_eq_right hu,add_zero,avg]
  refine le_trans (b:=δ+tally B T e.2 / sz U) ?_
    (add_le_add le_rfl (div_le_div_of_nonneg_left hn hm (le_of_not_gt hu)))
  rw [div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne']
  unfold sz U at *
  linarith only [hs,hb]

end SixVertexEH.Sample
end
end

-- Source BError.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def mismatch (J : SimpleGraph V) (x y : V) (X Y : Finset V) :=
  avg X (fun a => avg Y (fun b => |bit J x y - bit J a b|))

def err (J : SimpleGraph V) (P B : Finset V) (e l : V × V) :=
  mismatch J e.2 l.2 (part J P B e) (part J P B l)

def shift (J : SimpleGraph V) (P B : Finset V) (e : V × V) (v : V) :=
  avg (part J P B e) (fun x => diff J e.2 x v)

theorem triangle {e l : V × V} (he : e ∈ points J R B) (_hl : l ∈ points J R B)
    (P : Finset V) :
    err J P B e l ≤ avg (part J P B l) (shift J P B e) + shift J P B l e.2 := by
  have hu := Count.pos (show (part J P B e).Nonempty from ⟨_,partHome he P⟩)
  unfold err mismatch
  rw [avgSwap]
  unfold shift
  rw [← avgAdd]
  apply avgLe
  intro b _
  rw [← avgConst hu (diff J l.2 b e.2),← avgAdd]
  refine avgLe fun a _ => ?_
  unfold diff
  rw [swap J l.2 e.2,swap J b e.2,add_comm]
  exact abs_sub_le _ _ _

theorem exchange (S : Finset I) (π : I → ℝ) (h : I → I → ℝ) :
    mean S π (fun i => mean S π (fun j => h j i)) = both S π h := by
  unfold both mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem errorBound (h : ColumnSetting J A B R N q) (hq : 0 < q)
    (hs : sz (far J B P (incidence J R B) δ) ≤ q^100*(N:ℝ)^2) (hd : 0 ≤ δ)
    (hw : mean (points J R B) (coin J R B) (fee J P B (q^10*N)) ≤ w) :
    both (points J R B) (coin J R B) (err J P B) ≤ 2*(δ+w+q^88) := by
  let S := points J R B
  let π := coin J R B
  let μ := incidence J R B
  let H := fun (e l : V × V) => shift J P B e l.2
  have hm := marginal h hq
  have hh : both S π H ≤ δ+w+q^88 := by
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
    have he (e) : mean S π (H e) = avg (part J P B e) (delta J B μ e.2) := by
      unfold H shift
      rw [mix]
      exact congrArg (avg _) (funext fun x => hm.push (diff J e.2 x))
    unfold both
    simp_rw [he]
    refine (meanLe hm.pos (fun _ he => within hm.law hd (by positivity : 0 < q^10*N) he P)).trans ?_
    rw [meanAdd,meanAdd,constMean hm.one]
    exact add_le_add (add_le_add le_rfl hw) (charge h hq (Finset.filter_subset _ _) hs)
  have hb : both S π (err J P B) ≤ both S π H + both S π H := by
    refine le_trans (b:=both S π H + mean S π (fun i => mean S π (fun j => H j i))) ?_
      (add_le_add le_rfl (exchange S π H).le)
    unfold both
    rw [← meanAdd]
    apply meanLe hm.pos
    intro e he
    change _ ≤ mean S π (fun l => shift J P B e l.2) + _
    unfold S π
    rw [← sameLaw J P R B (shift J P B e),← meanAdd]
    exact meanLe hm.pos fun _ hl => triangle he hl P
  rw [two_mul]
  exact hb.trans (add_le_add hh hh)

end SixVertexEH.Sample
end
end

-- Source BOverlap.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem bitNN (J : SimpleGraph V) (a b : V) : 0 ≤ bit J a b := by
  unfold bit
  split <;> norm_num

theorem sumBit (J : SimpleGraph V) (a : V) (X : Finset V) :
    (∑ v ∈ X, bit J a v) = sz (trace J a X) := by
  unfold bit trace
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem rowBit (h : ColumnSetting J A B R N q) (hq : 0 < q) (hx : x ∈ B) :
    mean (points J R B) (coin J R B) (fun e => bit J x e.1) ≤ q^((1:ℝ)/4) := by
  rw [sampling,avg,div_le_iff₀ (rowsPos h hq)]
  have he (a) (ha : a ∈ R) : avg (trace J a B) (fun _ => bit J x a) = bit J x a :=
    avgConst (rowPos h hq ha) _
  rw [Finset.sum_congr rfl he,sumBit]
  exact h.col_degree _ hx

def overlap (J : SimpleGraph V) (P B : Finset V) (e l : V × V) :=
  avg (part J P B e) (fun x => bit J x l.1)

def extra (J : SimpleGraph V) (P B : Finset V) (e l : V × V) :=
  2 * overlap J P B e l + bit J e.2 l.1

def pairCost (J : SimpleGraph V) (P B : Finset V) (t : ℕ) (e l : V × V) :=
  (t:ℝ)^220 * err J P B e l + extra J P B e l

theorem overlapNN (J : SimpleGraph V) (P B : Finset V) (e l : V × V) :
    0 ≤ overlap J P B e l := avgNN fun _ _ => bitNN ..

theorem errNN (J : SimpleGraph V) (P B : Finset V) (e l : V × V) :
    0 ≤ err J P B e l := avgNN fun _ _ => avgNN fun _ _ => abs_nonneg _

theorem pairNN (J : SimpleGraph V) (P B : Finset V) (t : ℕ) (e l : V × V) :
    0 ≤ pairCost J P B t e l := add_nonneg (mul_nonneg (by positivity) (errNN ..))
  (add_nonneg (mul_nonneg (by norm_num) (overlapNN ..)) (bitNN ..))

theorem extraBound (h : ColumnSetting J A B R N q) (hq : 0 < q) (P : Finset V) :
    both (points J R B) (coin J R B) (extra J P B) ≤ 3*q^((1:ℝ)/4) := by
  have hm := marginal h hq
  refine (meanLe hm.pos (h:=fun _ => 3*q^((1:ℝ)/4)) ?_).trans_eq (constMean hm.one _)
  intro e he
  unfold extra overlap
  rw [meanAdd,meanMul,mix]
  have hx := rowBit h hq (Count.traceSub _ _ _ (point.mp he).2)
  have hy : avg (part J P B e)
      (fun x => mean (points J R B) (coin J R B) (fun l => bit J x l.1)) ≤ q^((1:ℝ)/4) :=
    avgBound (Count.pos ⟨_,partHome he P⟩) (fun _ hh =>
      rowBit h hq (Count.traceSub _ _ _ (partSub J P B e hh)))
  linarith only [hx,hy]

theorem pairBound (h : ColumnSetting J A B R N q) (hq : 0 < q)
    (hs : sz (far J B P (incidence J R B) δ) ≤ q^100*(N:ℝ)^2) (hd : 0 ≤ δ)
    (hw : mean (points J R B) (coin J R B) (fee J P B (q^10*N)) ≤ w) (t : ℕ) :
    both (points J R B) (coin J R B) (pairCost J P B t) ≤
      (t:ℝ)^220*(2*(δ+w+q^88)) + 3*q^((1:ℝ)/4) := by
  unfold both pairCost
  simp_rw [meanAdd,meanMul]
  exact add_le_add (mul_le_mul_of_nonneg_left (errorBound h hq hs hd hw) (by positivity))
    (extraBound h hq P)

end SixVertexEH.Sample
end
end

-- Source BCost.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

theorem loadBound (hq : 0 < q) (hu : q ≤ Cut.cap) (ht : 1000 ≤ w)
    (ht' : w ≤ q^(-(1/100000:ℝ))) :
    w*(q^((1:ℝ)/20)+q) +
      w^2*(w^220*(2*(q^((1:ℝ)/200)+(q^((1:ℝ)/20)+q)+q^88)) + 3*q^((1:ℝ)/4)) < 3/4 := by
  let δ := q^((1:ℝ)/200)
  have h₁ : q ≤ 1 := (hu.trans Cut.capSmall).trans (by norm_num)
  have h₂ : 1 ≤ w := by linarith
  have h₀ : 0 < w := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/w^223 := Cut.reciprocal hq hu h₀ ht' (by norm_num)
  have hs := (le_div_iff₀ (by positivity)).mp hd'
  have hh : δ*w^222 ≤ 1/1000 := by
    rw [pow_succ w 222,← mul_assoc] at hs
    linarith only [hs,mul_le_mul_of_nonneg_left ht (show 0 ≤ δ*w^222 by positivity)]
  have hh' : δ*w ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h₂ (by decide : (222:ℕ) ≠ 0)) hd.le).trans hh
  have hh'' : δ*w^2 ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by decide : 2 ≤ 222)) hd.le).trans hh
  have hb {x : ℝ} (hx : (1:ℝ)/200 ≤ x) : q^x ≤ δ := Real.rpow_le_rpow_of_exponent_ge hq h₁ hx
  have h₃ : q ≤ δ := by simpa using hb (by norm_num : (1:ℝ)/200 ≤ 1)
  have h₄ : q^88 ≤ δ := by simpa using hb (by norm_num : (1:ℝ)/200 ≤ ↑(88:ℕ))
  have h₅ := hb (by norm_num : (1:ℝ)/200 ≤ 1/20)
  have h₆ := hb (by norm_num : (1:ℝ)/200 ≤ 1/4)
  have ha : q^((1:ℝ)/20)+q ≤ 2*δ := by linarith
  have hc : q^((1:ℝ)/200)+(q^((1:ℝ)/20)+q)+q^88 ≤ 4*δ := by
    change δ+_+_ ≤ _
    linarith
  linarith only [hh,hh',hh'',mul_le_mul_of_nonneg_left ha h₀.le,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ w^222),
    mul_le_mul_of_nonneg_left h₆ (sq_nonneg w)]

theorem drawBudget (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : (1000:ℝ) ≤ t) (ht' : (t:ℝ) ≤ q^(-(1/100000:ℝ)))
    (hs : sz (far J B P (incidence J R B) (q^((1:ℝ)/200))) ≤ q^100*(N:ℝ)^2)
    (hw : mean (points J R B) (coin J R B) (fee J P B (q^10*N)) ≤ q^((1:ℝ)/20)+q) :
    t * mean (points J R B) (coin J R B) (fee J P B (q^10*N)) +
      (t:ℝ)^2 * both (points J R B) (coin J R B) (pairCost J P B t) < 3/4 :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (pairBound h hq hs (by positivity) hw t) (sq_nonneg _)))
    (loadBound hq hu ht ht')

end SixVertexEH.Sample
end
end

-- Source BChosen.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

structure Chosen (J : SimpleGraph V) (B R P : Finset V) (F : Fin t → V × V) (m : ℝ) : Prop where
  valid : ∀ i, F i ∈ points J R B
  width : ∀ i, m ≤ sz (part J P B (F i))
  stable : NoSet J ⌊Real.sqrt t⌋₊ (Prod.snd ∘ F)
  distinct : Function.Injective (Prod.snd ∘ F)
  error : ∀ i j, i ≠ j → err J P B (F i) (F j) ≤ 1/(t:ℝ)^220
  overlaps : ∀ i, (∑ j ∈ Finset.univ.erase i, overlap J P B (F i) (F j)) < 1/2

theorem chosen {F : Fin t → V × V} (ht : 0 < (t:ℝ)) (hf : ∀ i, F i ∈ points J R B)
    (hs : NoSet J ⌊Real.sqrt t⌋₊ (Prod.snd ∘ F))
    (hc : ∀ i, fee J P B m (F i) < 1 ∧
      (∑ j ∈ Finset.univ.erase i, pairCost J P B t (F i) (F j)) < 1) :
    Chosen J B R P F m := by
  have hh (i j) (hne : i ≠ j) : pairCost J P B t (F i) (F j) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum
      (f:=fun j => pairCost J P B t (F i) (F j)) (fun _ _ => pairNN ..)
      (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩)) (hc i).2
  have hb (i j) : 0 ≤ (t:ℝ)^220 * err J P B (F i) (F j) :=
    mul_nonneg (by positivity) (errNN ..)
  refine ⟨hf,?_,hs,?_,?_,?_⟩
  · intro i
    by_contra! hw
    have := (hc i).1
    simp [fee,hw] at this
  · intro i j he
    change (F i).2 = (F j).2 at he
    by_contra hn
    have ha : bit J (F i).2 (F j).1 = 1 := by
      rw [he]
      simp [bit,(Finset.mem_filter.mp (point.mp (hf j)).2).2.symm]
    have hu := hh i j hn
    unfold pairCost extra at hu
    linarith only [hu,ha,hb i j,overlapNN J P B (F i) (F j)]
  · intro i j hn
    have hu := hh i j hn
    unfold pairCost extra at hu
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu,bitNN J (F i).2 (F j).1,overlapNN J P B (F i) (F j)]
  · intro i
    have he (j : Fin t) (_ : j ∈ Finset.univ.erase i) :
        2 * overlap J P B (F i) (F j) ≤ pairCost J P B t (F i) (F j) := by
      unfold pairCost extra
      linarith only [hb i j,bitNN J (F i).2 (F j).1]
    have hx := (Finset.sum_le_sum he).trans_lt (hc i).2
    rw [← Finset.mul_sum] at hx
    linarith only [hx]

end SixVertexEH.Sample
end
end

-- Source BSampled.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}

def Rich (J : SimpleGraph V) (B R : Finset V) (N : ℕ) (q : ℝ) :=
  ∀ P ⊆ B, sz P ≤ q^(-(1:ℝ)/100) →
    ∃ D ⊆ R, sz D ≤ q^((1:ℝ)/20)*sz R ∧
      ∀ a ∈ R \ D, ∀ U ⊆ trace J a B, q^3*N ≤ sz U → Profile.Large J P U (q^10*N)

theorem getSample (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : (1000:ℝ) ≤ t) (ht' : (t:ℝ) ≤ q^(-(1/100000:ℝ)))
    (hl : 100000 ≤ q^(-(1/400:ℝ))) (hr : Rich J B R N q)
    (hs : poly J B ⌊Real.sqrt t⌋₊ (fun x => t*incidence J R B x) < 1/4) :
    ∃ P, ∃ F : Fin t → V × V, Chosen J B R P F (q^10*N) := by
  have h₁ := (hu.trans Cut.capSmall).trans (by norm_num : (1:ℝ)/16 ≤ 1)
  have hm := marginal h hq
  have hd : q^((1:ℝ)/200) ≤ 1 := Real.rpow_le_one hq.le h₁ (by norm_num)
  obtain ⟨P,hp,hp',hc⟩ := probes hm.law J hd ⌊q^(-(1:ℝ)/100)⌋₊
  have hsize : sz P ≤ q^(-(1:ℝ)/100) :=
    (Nat.cast_le.mpr hp').trans (Nat.floor_le (by positivity))
  obtain ⟨D,he,hw,hg⟩ := hr P hp hsize
  have hfee := feeBound h hq he hw hg
  have hf := hc.trans (mul_le_mul (exponential hq h₁ hl)
    (pow_le_pow_left₀ (Count.nn B) (show sz B ≤ (N:ℝ) from Nat.cast_le.mpr h.bound) 2)
    (sq_nonneg _) (by positivity))
  have hb := drawBudget h hq hu ht ht' hf hfee
  obtain ⟨F,hF,hF',hc'⟩ := select hm (fun _ hi => Count.traceSub _ _ _ (point.mp hi).2)
    _ _ (fun _ _ => feeNN ..) (fun _ _ _ _ => pairNN ..) hb hs
  exact ⟨P,F,chosen (by linarith) hF hF' hc'⟩

theorem thresholds :
    ∃ c : ℝ, 0 < c ∧ c ≤ Cut.cap ∧ ∀ q, 0 < q → q ≤ c →
      let t := cutLength q 200000
      (1000:ℝ) ≤ t ∧ (t:ℝ) ≤ q^(-(1/100000:ℝ)) ∧ 100000 ≤ q^(-(1/400:ℝ)) ∧
      ∀ {V : Type} (J : SimpleGraph V) (B : Finset V) (μ : V → ℝ), Law B μ →
        (∀ X ⊆ B, 1/(t:ℝ)^4 ≤ wt μ X → (t:ℝ)^(-(1:ℝ)/10) < conditionalDensity J μ X) →
        poly J B ⌊Real.sqrt t⌋₊ (fun x => t*μ x) < 1/4 := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 smallPoly
  obtain ⟨c,hc,hc',hh⟩ := threshold (by norm_num : (0:ℝ) < 1/200000)
    (by positivity : (0:ℝ) < 128^40 + n)
  refine ⟨c,hc,hc',?_⟩
  intro q hq hu
  have hs := hh q hq hu
  let t := cutLength q 200000
  have ht : q^(-(1/200000:ℝ)) ≤ (t:ℝ) := by
    unfold t cutLength
    rw [neg_div]
    exact Nat.le_ceil _
  have ha := tRange hq (hu.trans hc') (by linarith only [hs,Nat.cast_nonneg (α:=ℝ) n])
    (show t = cutLength q 200000 from rfl)
  have hnt : n ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hs,ht])
  refine ⟨le_trans (by norm_num : (1000:ℝ) ≤ 128^40) ha.1,ha.2.1,?_,hn t hnt⟩
  have h₁ := ((hu.trans hc').trans Cut.capSmall).trans (by norm_num : (1:ℝ)/16 ≤ 1)
  exact le_trans (by linarith only [hs,Nat.cast_nonneg (α:=ℝ) n] :
    100000 ≤ q^(-(1/200000:ℝ))) (Real.rpow_le_rpow_of_exponent_ge hq h₁ (by norm_num))

end SixVertexEH.Sample
end
end

-- Source BPrivate.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

theorem privateRow (h : Chosen J B R P F m) (i : Fin t) :
    ∃ X ⊆ part J P B (F i), sz (part J P B (F i))/2 ≤ sz X ∧
      ∀ j, ∀ x ∈ X, (J.Adj (F j).1 x ↔ j = i) := by
  let U := part J P B (F i)
  let H := fun j => trace J (F j).1 U
  let T := Finset.univ.erase i
  have hu : 0 < sz U := Count.pos ⟨_,partHome (h.valid i) P⟩
  have hh (j) : sz (H j) = overlap J P B (F i) (F j) * sz U := by
    unfold overlap avg
    rw [div_mul_cancel₀ _ hu.ne',← sumBit]
    exact Finset.sum_congr rfl fun _ _ => swap ..
  have hs : sz (T.biUnion H) < sz U / 2 := by
    refine (Count.biBound ..).trans_lt ?_
    simp_rw [hh]
    rw [← Finset.sum_mul]
    linarith only [mul_lt_mul_of_pos_right (h.overlaps i) hu]
  have ht : T.biUnion H ⊆ U := Finset.biUnion_subset.mpr (fun _ _ => Count.traceSub ..)
  refine ⟨U \ T.biUnion H,Finset.sdiff_subset,?_,?_⟩
  · rw [Count.sub ht]
    change sz U / 2 ≤ _
    linarith
  intro j x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  constructor
  · intro ha
    by_contra hne
    exact hn (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,Finset.mem_filter.mpr ⟨hx,ha⟩⟩)
  rintro rfl
  exact (Finset.mem_filter.mp (partSub J P B _ hx)).2

theorem handleOf (h : ColumnSetting J A B R N q) (he : ∀ i, e i ∈ R)
    (hu : ∀ i, U i ⊆ B) (hn : ∀ i, (U i).Nonempty)
    (hs : ∀ i j, ∀ x ∈ U i, (J.Adj (e j) x ↔ j = i)) :
    Handles J U e ∧ Pairwise (fun i j => Disjoint (U i) (U j)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hij
    obtain ⟨x,hx⟩ := hn j
    exact (hs j i x hx).mp (hij.symm ▸ (hs j j x hx).mpr rfl)
  · intro i j
    exact ⟨fun hv => Finset.disjoint_left.mp h.apart (h.rows (he i)) (hu j hv),hs j i⟩
  intro i j hij
  exact Finset.disjoint_left.mpr fun x hi hj =>
    hij ((hs j i x hj).mp ((hs i i x hi).mpr rfl))

end SixVertexEH.Sample
end
end

-- Source BRestrict.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

def wrong (J : SimpleGraph V) (x y : V) := if J.Adj x y then Jᶜ else J

theorem errorEntries (J : SimpleGraph V) (x y a b : V) :
    bit (wrong J x y) a b ≤ |bit J x y - bit J a b| := by
  by_cases h : J.Adj x y
  · have he : wrong J x y = Jᶜ := by simp [wrong,h]
    rw [he]
    by_cases ha : J.Adj a b
    · simp [bit,h,ha,compl_adj]
    simp [bit,h,ha,compl_adj]
    split <;> norm_num
  simp only [wrong,bit,ite_eq_right h]
  split <;> norm_num

theorem mismatchBound (J : SimpleGraph V) (x y : V)
    (hx : 0 < sz X) (hy : 0 < sz Y) :
    density (wrong J x y) X Y ≤ mismatch J x y X Y := by
  unfold mismatch avg density
  rw [← divide,div_right_comm,div_mul_eq_div_div,Count.sumDegree]
  have h := Finset.sum_le_sum (s:=X) fun a _ =>
    Finset.sum_le_sum (s:=Y) fun b _ => errorEntries J x y a b
  simp_rw [sumBit] at h
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hx.le) hy.le

theorem halfError (hs : X ⊆ A) (ht : Y ⊆ B)
    (hx : sz A / 2 ≤ sz X) (hy : sz B / 2 ≤ sz Y)
    (ha : 0 < sz A) (hb : 0 < sz B) (hd : 0 ≤ d)
    (hh : mismatch J x y A B ≤ d) :
    density (wrong J x y) X Y ≤ 4*d := by
  have h₁ := (Count.densityIff ha hb).mp ((mismatchBound J x y ha hb).trans hh)
  rw [Count.densityIff (by linarith : 0 < sz X) (by linarith : 0 < sz Y)]
  refine (Count.shrink _ hs ht).trans (h₁.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (by positivity) (Count.nn X)) hd]

theorem wrongSwap (J : SimpleGraph V) (x y : V) : wrong J x y = wrong J y x := by
  unfold wrong
  rw [adj_comm]

end SixVertexEH.Sample
end
end

-- Source BSlice.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

theorem sliceRow {H : Fin t → SimpleGraph V} {c : Fin t → ℝ}
    (hc : ∀ j, 0 < c j) (hx : 0 < sz X) (hu : ∀ j, 0 < sz (U j))
    (hh : ∀ j, i ≠ j → density (H j) X (U j) ≤ c j)
    (hn : 0 < n) (hw : n ≤ X.card) :
    ∃ Y ⊆ X, Y.card = n ∧ ∀ j, i ≠ j → density (H j) Y (U j) ≤ t*c j := by
  let T := Finset.univ.erase i
  let g := fun x j => (degIn (H j) x (U j):ℝ) / (c j * sz (U j))
  have hg (x j) : 0 ≤ g x j :=
    div_nonneg (Nat.cast_nonneg _) (mul_pos (hc j) (hu j)).le
  have he (j) (hj : j ∈ T) : (∑ x ∈ X, g x j) ≤ sz X := by
    unfold g
    rw [← divide,← Count.sumDegree,div_le_iff₀ (mul_pos (hc j) (hu j))]
    linarith only [(Count.densityIff hx (hu j)).mp (hh j (Finset.mem_erase.mp hj).1.symm)]
  have hs : (∑ x ∈ X, ∑ j ∈ T, g x j) ≤ sz X*t := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum he).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    have ht : T.card ≤ t := (Finset.card_le_card (Finset.erase_subset ..)).trans_eq
      (by simp)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hx.le
  obtain ⟨Y,hy,hy',hs'⟩ := Average.trimLinear hs hw
  have hY : 0 < sz Y := Nat.cast_pos.mpr (by omega)
  refine ⟨Y,hy,hy',?_⟩
  intro j hj
  rw [Finset.sum_comm] at hs'
  have hh' : (∑ x ∈ Y, g x j) ≤ sz Y*t :=
    le_trans (Finset.single_le_sum (s:=T) (f:=fun j => ∑ x ∈ Y, g x j)
      (fun j _ => Finset.sum_nonneg (fun x _ => hg x j))
      (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ j⟩)) hs'
  unfold g at hh'
  rw [← divide,← Count.sumDegree,div_le_iff₀ (mul_pos (hc j) (hu j))] at hh'
  rw [Count.densityIff hY (hu j)]
  linarith only [hh']

end SixVertexEH.Sample
end
end

-- Source BTrim.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

def factor (S : Finset (Fin t)) (i : Fin t) : ℝ := if i ∈ S then t else 1

theorem sliceAll (ht : 0 < (t:ℝ)) (hd : 0 < d) (hn : 0 < n)
    (hu : ∀ i, n ≤ (U i).card)
    (hh : ∀ i j, i ≠ j → density (wrong J (z₀ i) (z₀ j)) (U i) (U j) ≤ d)
    (T : Finset (Fin t)) :
    ∃ L : Fin t → Finset V, (∀ i, L i ⊆ U i) ∧ (∀ i ∈ T, (L i).card = n) ∧
      (∀ i ∉ T, L i = U i) ∧
      ∀ i j, i ≠ j → density (wrong J (z₀ i) (z₀ j)) (L i) (L j) ≤
        factor T i * (factor T j * d) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨U,fun _ => Finset.Subset.refl _,by simp,fun _ _ => rfl,?_⟩
    simpa [factor] using hh
  | @insert i T hi ih =>
    obtain ⟨L,hl,hc,he,hs⟩ := ih
    have hw (j) : n ≤ (L j).card := by
      by_cases h : j ∈ T
      · exact (hc _ h).ge
      rw [he j h]
      exact hu j
    have hp (j) : 0 < sz (L j) := Nat.cast_pos.mpr (hn.trans_le (hw j))
    have hm (j) : 0 < factor T j * d := by
      unfold factor
      split <;> positivity
    have hh' (j) (hj : i ≠ j) :
        density (wrong J (z₀ i) (z₀ j)) (L i) (L j) ≤ factor T j * d := by
      simpa [factor,hi] using hs i j hj
    obtain ⟨Y,hy,hy',hY⟩ := sliceRow (H:=fun j => wrong J (z₀ i) (z₀ j))
      hm (hp i) hp hh' hn (hw i)
    let K : Fin t → Finset V := Function.update L i Y
    have hki : K i = Y := Function.update_self ..
    have hk {j} (hj : j ≠ i) : K j = L j := Function.update_of_ne hj ..
    have hf {j} (hj : j ≠ i) : factor (insert i T) j = factor T j := by simp [factor,hj]
    have hfi : factor (insert i T) i = t := by simp [factor]
    refine ⟨K,?_,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; rw [hki]; exact hy.trans (hl i)
      rw [hk hj]; exact hl _
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · subst j; rw [hki]; exact hy'
      rw [hk (fun h' => hi (h' ▸ h))]
      exact hc j h
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      rw [hk hj.1,he j hj.2]
    intro a b hab
    by_cases ha : a = i
    · subst a
      rw [hki,hk hab.symm,hfi,hf hab.symm]
      exact hY b hab
    by_cases hb : b = i
    · subst b
      rw [hki,hk ha,hfi,hf ha,wrongSwap,Count.densitySwap]
      linarith only [hY a hab.symm]
    rw [hk ha,hk hb,hf ha,hf hb]
    exact hs a b hab

end SixVertexEH.Sample
end
end

-- Source BIndex.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
variable {V I : Type}

/-- Index graph of the almost complete pairs in G. The two ordered density
tests express the same symmetric condition. -/
def denseIndex (G : SimpleGraph V) (U : I → Finset V) (x : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ 1 - x ≤ density G (U i) (U j) ∧ 1 - x ≤ density G (U j) (U i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Sample
open Marker Probe Inc
variable {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

theorem indexSmall (hd : d < 1/2)
    (hh : ∀ i j, i ≠ j → density (wrong J (z₀ i) (z₀ j)) (U i) (U j) ≤ d)
    (hn : NoSet J ⌊Real.sqrt t⌋₊ z₀) (hz : Function.Injective z₀) :
    SmallError J U d ∧ ((denseIndex Jᶜ U d).cliqueNum:ℝ) < Real.sqrt t := by
  constructor
  · intro i j hij
    have he := hh i j hij
    unfold wrong at he
    split at he
    · exact (min_le_right _ _).trans he
    exact (min_le_left _ _).trans he
  obtain ⟨C,hc⟩ := (denseIndex Jᶜ U d).exists_isNClique_cliqueNum
  have hi : J.IsIndepSet (C.image z₀) := by
    intro x hx y hy hxy ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun e => hxy (congrArg z₀ e)
    have he := hh i j hij
    rw [wrong,ite_eq_left ha] at he
    have hb : 1-d ≤ density Jᶜ (U i) (U j) := (hc.isClique hi hj hij).2.1
    linarith only [hd,hb,he]
  have hl := hn (C.image z₀) (fun _ hx => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,rfl⟩) hi
  rw [Finset.card_image_of_injective _ hz,hc.card_eq] at hl
  exact (Nat.cast_lt.mpr hl).trans_le (Nat.floor_le (by positivity))

theorem trimScale (ht : 1000 ≤ w) :
    w*(w*(4*(1/w^220))) ≤ 1/w^200 ∧ 1/w^200 < 1/2 := by
  have ht' : 1 ≤ w := by linarith
  have hw : 0 < w := by linarith
  constructor
  · have hh : 4 ≤ w^18 := le_trans (by linarith) (le_self_pow₀ ht' (by decide))
    field_simp
    exact hh
  exact one_div_lt_one_div_of_lt (by norm_num) (lt_of_lt_of_le (by linarith : 2 < w)
    (le_self_pow₀ ht' (by decide : (200:ℕ) ≠ 0)))

end Sample
end SixVertexEH
end
end

-- Source BOutput.lean
section
noncomputable section
open SimpleGraph Filter
open scoped Classical BigOperators
namespace SixVertexEH.Sample
open Marker Probe Inc
variable {V I : Type} {J : SimpleGraph V} {A B R X Y P W D : Finset V}
  {p a b u v x y z : V} {q δ θ τ m d w : ℝ} {N k n t r s : ℕ} {μ ν : V → ℝ}
  {S : Finset I} {π : I → ℝ} {f : I → V}
variable {F : Fin t → V × V} {U L : Fin t → Finset V} {e z₀ : Fin t → V} {i j : Fin t}

def Output (J : SimpleGraph V) (B R : Finset V) (N t : ℕ) (q : ℝ) :=
  ∃ (m : ℕ) (U : Fin t → Finset V) (e : Fin t → V),
    q ^ 12 * N ≤ (m : ℝ) ∧ Blocks B U m ∧ (∀ i, (U i).card = m) ∧ Handles J U e ∧
    (∀ i, e i ∈ R) ∧ SmallError J U (1 / (t : ℝ) ^ 200) ∧
    ((denseIndex Jᶜ U (1 / (t : ℝ) ^ 200)).cliqueNum : ℝ) < Real.sqrt t

theorem output (h : ColumnSetting J A B R N q) (hq : 0 < q) (hu : q ≤ Cut.cap)
    (ht : (1000:ℝ) ≤ t) (hc : Chosen J B R P F (q^10*N)) : Output J B R N t q := by
  have ht₀ : 0 < (t:ℝ) := by linarith
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.positive
  let n := ⌈q^12*N⌉₊
  have hn' : 0 < n := Nat.ceil_pos.mpr (by positivity)
  let z := Prod.snd ∘ F
  let e := Prod.fst ∘ F
  let W := fun i => part J P B (F i)
  have hw (i) : 0 < sz (W i) :=
    lt_of_lt_of_le (by positivity : 0 < q^10*N) (hc.width i)
  choose X hx hx' ha using privateRow hc
  have hX (i) : n ≤ (X i).card := by
    apply Nat.ceil_le.mpr
    change q^12*N ≤ sz (X i)
    linarith only [hx' i,hc.width i,Profile.dim hq hu hn (by decide : 10 < 12),
      show 0 < q^10*N by positivity]
  have he (i) : e i ∈ R := (point.mp (hc.valid i)).1
  have hb (i j) (hij : i ≠ j) :
      density (wrong J (z i) (z j)) (X i) (X j) ≤ 4*(1/(t:ℝ)^220) :=
    halfError (hx i) (hx j) (hx' i) (hx' j) (hw i) (hw j) (by positivity) (hc.error i j hij)
  obtain ⟨U,hU,hU',_,he'⟩ := sliceAll ht₀ (by positivity) hn' hX hb Finset.univ
  have hs (i) : (U i).card = n := hU' i (Finset.mem_univ i)
  have hn'' (i) : (U i).Nonempty := Finset.card_pos.mp (by rw [hs]; exact hn')
  have hb' (i) : U i ⊆ B :=
    (hU i).trans ((hx i).trans ((partSub ..).trans (Count.traceSub ..)))
  obtain ⟨hh,hd⟩ := handleOf h he hb' hn'' (fun i j x hv => ha i j x (hU i hv))
  refine ⟨n,U,e,Nat.le_ceil _,⟨fun i => ⟨hb' i,hn'' i,by rw [sz,hs]⟩,hd⟩,
    hs,hh,he,indexSmall (trimScale ht).2 ?_ hc.stable hc.distinct⟩
  intro i j hij
  apply le_trans _ (trimScale ht).1
  simpa [factor,z] using he' i j hij

end SixVertexEH.Sample
end
end

-- Source BEnd.lean
section
noncomputable section
open SimpleGraph
open scoped Classical
namespace SixVertexEH
open Sample

/-- Lemma 14.10. The incidence law has no large conditionally sparse set.
The handles are rows in J while the index graph records pairs in G. -/
theorem lem_14_10 :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q ≤ c →
    ∀ (n : ℕ) (J : SimpleGraph (Fin n)) (A B R : Finset (Fin n)) (N : ℕ),
    ColumnSetting J A B R N q → ProfileExclusions J A B N q →
    let t := cutLength q 200000
    let μ := incidence J R B
    (∀ X ⊆ B, 1 / (t : ℝ) ^ 4 ≤ (∑ x ∈ X, μ x) →
      (t : ℝ) ^ (-(1 : ℝ) / 10) < conditionalDensity J μ X) →
    ∃ (m : ℕ) (U : Fin t → Finset (Fin n)) (e : Fin t → Fin n),
      q ^ 12 * N ≤ (m : ℝ) ∧ Blocks B U m ∧ (∀ i, (U i).card = m) ∧ Handles J U e ∧
      (∀ i, e i ∈ R) ∧ SmallError J U (1 / (t : ℝ) ^ 200) ∧
      ((denseIndex Jᶜ U (1 / (t : ℝ) ^ 200)).cliqueNum : ℝ) < Real.sqrt t := by
  obtain ⟨c,hc,hc',h₁⟩ := thresholds
  obtain ⟨d,hd,h₂⟩ := lem_14_7
  obtain ⟨z,hz,h₃⟩ := thm_14_9
  refine ⟨min c (min d z),lt_min hc (lt_min hd hz),?_⟩
  intro q hq hu n J A B R N h he t μ hg
  obtain ⟨ha,hb⟩ := le_min_iff.mp hu
  obtain ⟨ht,ht',hl,hh⟩ := h₁ q hq ha
  have hu' := ha.trans hc'
  have hr : Rich J B R N q := by
    intro P hp hw
    obtain ⟨D,hD,hD',hf⟩ := h₂ q hq (le_min_iff.mp hb).1 n J A B R N h he P hp hw
    refine ⟨D,hD,hD',?_⟩
    intro a hmem
    simp only [Finset.mem_sdiff] at hmem
    obtain ⟨W,hW⟩ := hf a (Finset.mem_sdiff.mpr hmem)
    exact h₃ q hq (le_min_iff.mp hb).2 n J A B R N h he P hp hw a
      hmem.1 W hW
  obtain ⟨P,F,hf⟩ := getSample h hq hu' ht ht' hl hr (hh J B μ (Inc.incidenceLaw h hq) hg)
  exact output h hq hu' ht hf

end SixVertexEH
end
end

-- Source LPool.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}

def Apart (G : SimpleGraph V) (Q : Finset (Finset V)) :=
  ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → CompleteTo G X Y

theorem disjoint (hh : CompleteTo G X Y) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun _ hx hy => (hh _ hx _ hy).ne rfl

theorem reverse (hh : CompleteTo G X Y) : CompleteTo G Y X :=
  fun _ hy _ hx => (hh _ hx _ hy).symm

theorem apartInsert (hp : Apart G Q) (hx : ∀ Y ∈ Q, CompleteTo G X Y) :
    Apart G (insert X Q) := by
  intro A ha B hb hn
  rcases Finset.mem_insert.mp ha with h|h <;> rcases Finset.mem_insert.mp hb with e|e
  · exact (hn (h.trans e.symm)).elim
  · subst A; exact hx _ e
  · subst B; exact reverse (hx _ h)
  exact hp _ h _ e hn

structure Pool (G : SimpleGraph V) (W : Finset V) (w δ : ℝ) (Q : Finset (Finset V)) : Prop where
  pieces : ∀ X ∈ Q, X ⊆ W ∧ w ≤ sz X
  apart : Apart G Q
  cost : sz W ≤ (∑ X ∈ Q, sz X) + sz Q*δ

def Solid (G : SimpleGraph V) (W : Finset V) (w δ : ℝ) :=
  ∀ X ⊆ W, ∀ Y ⊆ W, CompleteTo G X Y → w ≤ sz X → w ≤ sz Y →
    sz X + sz Y + δ < sz W

theorem enough (hW : W ⊆ B) (hq : Pool G W w δ Q) (hw : 0 < w) (ht : t ≤ Q.card)
    (hs : s ≤ w) : AntiIn Gᶜ B t s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card Q by simpa using ht)
  let F := fun i => (f i).val
  have hc {i j} (hij : i ≠ j) : CompleteTo G (F i) (F j) :=
    hq.apart _ (f i).property _ (f j).property
      (fun he => hij (f.injective (Subtype.ext he)))
  have hi (i) := (hq.pieces _ (f i).property).2
  exact ⟨F,⟨fun i => ⟨(hq.pieces _ (f i).property).1.trans hW,Count.nonempty (hw.trans_le (hi i)),
    hs.trans (hi i)⟩,fun _ _ hij => disjoint (hc hij)⟩,
    fun _ _ hij _ ha _ hb e => e.2 (hc hij _ ha _ hb)⟩

theorem exchange (hq : Pool G W w δ Q) (hw : 0 < w) (ha : A ∈ Q)
    (hx : X ⊆ A) (hy : Y ⊆ A) (hh : CompleteTo G X Y)
    (hx' : w ≤ sz X) (hy' : w ≤ sz Y) (hs : sz A ≤ sz X + sz Y + δ) :
    ∃ T, Pool G W w δ T ∧ Q.card < T.card := by
  let S := Q.erase A
  have hv (Z) (hz : Z ∈ S) : CompleteTo G A Z :=
    hq.apart _ ha _ (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1.symm
  have hn {Z} (hz : Z ⊆ A) (hz' : w ≤ sz Z) : Z ∉ S := by
    intro hi
    obtain ⟨v,hv'⟩ := Count.nonempty (hw.trans_le hz')
    exact (hv Z hi v (hz hv') v hv').ne rfl
  have hne : X ≠ Y := by
    obtain ⟨v,hv'⟩ := Count.nonempty (hw.trans_le hx')
    exact fun he => (hh v hv' v (he ▸ hv')).ne rfl
  have hn' : X ∉ insert Y S := by simp [hne,hn hx hx']
  have hf : Apart G S := fun _ hi _ hj => hq.apart _
    (Finset.mem_of_mem_erase hi) _ (Finset.mem_of_mem_erase hj)
  have hf' := apartInsert (X:=Y) hf (fun Z hz _ hu => hv Z hz _ (hy hu))
  let T := insert X (insert Y S)
  have hc : T.card = Q.card + 1 := by
    unfold T
    rw [Finset.card_insert_of_notMem hn',Finset.card_insert_of_notMem (hn hy hy'),
      Finset.card_erase_add_one ha]
  refine ⟨T,⟨?_,apartInsert hf' ?_,?_⟩,by omega⟩
  · intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨hx.trans (hq.pieces _ ha).1,hx'⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨hy.trans (hq.pieces _ ha).1,hy'⟩
    exact hq.pieces _ (Finset.mem_of_mem_erase hz)
  · intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hh
    exact fun _ hu => hv Z hz _ (hx hu)
  have hh' : sz T = sz Q + 1 := by simp [sz,hc]
  rw [hh']
  unfold T
  rw [Finset.sum_insert hn',Finset.sum_insert (hn hy hy')]
  have he : (∑ Z ∈ S, sz Z) + sz A = ∑ Z ∈ Q, sz Z := Finset.sum_erase_add _ _ ha
  linarith only [hq.cost,hs,he]

end SixVertexEH.ExactPairs
end
end

-- Source LSolid.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}

theorem solid (hW : W ⊆ B) (ha : ¬ AntiIn Gᶜ B t s) (hs : s ≤ w) (hw : 0 < w)
    (hd : 0 ≤ δ) (hb : w ≤ sz W) (hl : t*(h+δ) ≤ sz W) :
    ∃ U ⊆ W, h ≤ sz U ∧ Solid G U w δ := by
  let T := W.powerset.powerset.filter (Pool G W w δ)
  have hi : ({W} : Finset (Finset V)) ∈ T := by
    refine Finset.mem_filter.mpr ⟨by simp,?_,?_,?_⟩
    · simpa using hb
    · simp [Apart]
    simp [sz,hd]
  obtain ⟨Q,hQ,hm⟩ := Finset.exists_max_image T Finset.card ⟨_,hi⟩
  have hq := (Finset.mem_filter.mp hQ).2
  have hne : Q.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by simp) (hm _ hi))
  obtain ⟨U,hu,hmax⟩ := Finset.exists_max_image Q sz hne
  refine ⟨U,(hq.pieces _ hu).1,?_,?_⟩
  · have ht : sz Q ≤ (t:ℝ) := Nat.cast_le.mpr
      (le_of_not_ge (fun hn => ha (enough hW hq hw hn hs)))
    have hh := hq.cost.trans (add_le_add (Finset.sum_le_sum hmax) le_rfl)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    change sz W ≤ sz Q * sz U + sz Q * δ at hh
    have hh' := mul_le_mul_of_nonneg_right ht (add_nonneg (Count.nn U) hd)
    have ht' : 0 < (t:ℝ) := (Count.pos hne).trans_le ht
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hh,hh',hl]
  intro X hx Y hy hxy hx' hy'
  by_contra! hs'
  obtain ⟨Z,hz,hz'⟩ := exchange hq hw hu hx hy hxy hx' hy' hs'
  exact hz'.not_ge (hm Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun _ hv => Finset.mem_powerset.mpr (hz.pieces _ hv).1),hz⟩))

theorem giant (h : Solid G U w δ) (hw : 0 < w) (hx : X ⊆ U) (hd : sz U ≤ sz X + δ)
    (hs : w ≤ sz X) : ∃ C, CoPart G X C ∧ sz X < sz C + 2*w := by
  let T := X.powerset.filter (fun Y => sz Y < w ∧ CompleteTo G Y (X \ Y))
  have ht : ∅ ∈ T := Finset.mem_filter.mpr ⟨by simp,by simpa [sz] using hw,by simp [CompleteTo]⟩
  obtain ⟨Y,hy,hm⟩ := Finset.exists_max_image T sz ⟨_,ht⟩
  obtain ⟨hy,hy',he⟩ := Finset.mem_filter.mp hy
  have hyx := Finset.mem_powerset.mp hy
  have hn : 0 < sz (X \ Y) := by rw [Count.sub hyx]; linarith only [hy',hs]
  obtain ⟨a,ha⟩ := Count.nonempty hn
  obtain ⟨C,hc,hac⟩ := Cut.part G ha
  have hcx := hc.1.trans Finset.sdiff_subset
  have hcy : Disjoint Y C := Finset.disjoint_left.mpr (fun _ h' hh => (Finset.mem_sdiff.mp (hc.1 hh)).2 h')
  have hs' := Finset.union_subset hyx hcx
  have he' : CompleteTo G C (X \ C) := by
    intro u hu v hv
    by_cases hh : v ∈ Y
    · exact (he v hh u (hc.1 hu)).symm
    obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
    exact hc.2.2 u hu v (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv,hh⟩,hv'⟩)
  have hf : CompleteTo G (Y ∪ C) (X \ (Y ∪ C)) := by
    intro u hu v hv
    obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hu with hh|hh
    · exact he _ hh _ (Finset.mem_sdiff.mpr ⟨hv,fun hn => hv' (Finset.mem_union_left _ hn)⟩)
    exact he' _ hh _ (Finset.mem_sdiff.mpr ⟨hv,fun hn => hv' (Finset.mem_union_right _ hn)⟩)
  have hh : w ≤ sz (Y ∪ C) := by
    by_contra! hh
    have hm' := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs',hh,hf⟩)
    rw [Count.union hcy] at hm'
    linarith only [hm',Count.pos (show C.Nonempty from ⟨a,hac⟩)]
  have hm' : sz (X \ (Y ∪ C)) < w := by
    by_contra! hh'
    have hl := h _ (hs'.trans hx) _ (Finset.sdiff_subset.trans hx) hf hh hh'
    rw [Count.sub hs'] at hl
    linarith only [hl,hd]
  refine ⟨C,⟨hcx,hc.2.1,he'⟩,?_⟩
  rw [Count.sub hs',Count.union hcy] at hm'
  linarith only [hm',hy']

end SixVertexEH.ExactPairs
end
end

-- Source LRect.lean
section
noncomputable section
open SimpleGraph
open scoped Classical BigOperators
namespace SixVertexEH.ExactPairs
variable {V : Type} {G : SimpleGraph V} {A B C D X Y W U H L : Finset V}
  {a b c d u v x y z : V} {t k m n : ℕ} {w δ ε τ r s h p : ℝ}
  {Q : Finset (Finset V)}

def Hard (G : SimpleGraph V) (A B : Finset V) (w : ℝ) :=
  ¬ ∃ X ⊆ A, ∃ Y ⊆ B, sz A ≤ sz X + 3*w ∧ sz B ≤ sz Y + 3*w ∧ CompleteTo G X Y

theorem flip (hh : Hard G A B w) : Hard G B A w := by
  rintro ⟨Y,hy,X,hx,hy',hx',hc⟩
  exact hh ⟨X,hx,Y,hy,hx',hy',reverse hc⟩

theorem meet {P T : V → Finset V}
    (ha : 0 < sz A) (hb : 0 < sz B)
    (hp : ∀ a ∈ A, P a ⊆ B ∧ sz B/2 < sz (P a))
    (ht : ∀ b ∈ B, T b ⊆ A ∧ sz A/2 < sz (T b)) :
    ∃ a ∈ A, ∃ b ∈ B, b ∈ P a ∧ a ∈ T b := by
  have hi {X Y : Finset V} {H : V → Finset V} (hx : 0 < sz X)
      (hh : ∀ x ∈ X, H x ⊆ Y ∧ sz Y/2 < sz (H x)) :
      sz X * (sz Y/2) < ∑ x ∈ X, ∑ y ∈ Y, if y ∈ H x then (1:ℝ) else 0 := by
    have h (x) (hx : x ∈ X) : sz Y/2 < ∑ y ∈ Y, if y ∈ H x then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,show Y.filter (fun y => y ∈ H x) = H x by
        ext; exact Finset.mem_filter.trans (and_iff_right_of_imp fun hy => (hh x hx).1 hy),
        Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (hh _ hx).2
    simpa only [Finset.sum_const,nsmul_eq_mul,sz] using Finset.sum_lt_sum_of_nonempty (Count.nonempty hx) h
  by_contra! hn
  have h₁ := hi ha hp
  have h₂ := hi hb ht
  rw [Finset.sum_comm] at h₂
  have hh := add_lt_add h₁ h₂
  rw [← Finset.sum_add_distrib] at hh
  have h (a) (ha : a ∈ A) :
      (∑ b ∈ B, if b ∈ P a then (1:ℝ) else 0) + (∑ b ∈ B, if a ∈ T b then (1:ℝ) else 0) ≤ sz B := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (b:=∑ _ ∈ B, (1:ℝ)) (Finset.sum_le_sum ?_) (by simp [sz])
    intro b hb
    by_cases hp' : b ∈ P a
    · simp [hp',hn a ha b hb hp']
    simp [hp']
    split <;> norm_num
  have hu := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  change _ ≤ sz A * sz B at hu
  linarith only [hu,hh]

theorem nearComponents (h : Solid G B w δ) (hw : 0 < w) (hs : 6*w ≤ sz B)
    (hd : ε ≤ δ) (he : ε ≤ w) (ha : ∀ a ∈ A, sz B ≤ sz (trace G a B) + ε) :
    ∃ T : V → Finset V, ∀ a ∈ A,
      CoPart G (trace G a B) (T a) ∧ sz B ≤ sz (T a) + 3*w ∧ sz B/2 < sz (T a) := by
  have hh (a) (h' : a ∈ A) : ∃ C, CoPart G (trace G a B) C ∧
      sz B ≤ sz C + 3*w ∧ sz B/2 < sz C := by
    have hn := ha a h'
    obtain ⟨C,hc,hh⟩ := giant h hw (Count.traceSub G a B) (by linarith only [hn,hd])
      (by linarith only [hs,hn,hw,he])
    exact ⟨C,hc,by linarith only [hn,hh,he],by linarith only [hs,hn,hh,he]⟩
  choose! T ht using hh
  exact ⟨T,ht⟩

theorem four (hA : Solid G A w δ) (hB : Solid G B w δ)
    (hw : 0 < w) (ha : 6*w ≤ sz A) (hb : 6*w ≤ sz B)
    (hd : ε ≤ δ) (he : ε ≤ w)
    (hx : ∀ a ∈ A, sz B ≤ sz (trace G a B) + ε)
    (hy : ∀ b ∈ B, sz A ≤ sz (trace G b A) + ε)
    (hh : Hard G A B w) : ¬ Cut.Three G A B := by
  intro h
  obtain ⟨T,ht⟩ := nearComponents hA hw ha hd he hy
  obtain ⟨P,hp⟩ := nearComponents hB hw hb hd he hx
  obtain ⟨a,ha',b,hb',hp',ht'⟩ := meet (P:=P) (T:=T) (by linarith : 0 < sz A) (by linarith : 0 < sz B)
    (fun a hu => ⟨(hp a hu).1.1.trans (Count.traceSub ..),(hp a hu).2.2⟩)
    (fun b hu => ⟨(ht b hu).1.1.trans (Count.traceSub ..),(ht b hu).2.2⟩)
  obtain ⟨h₁,h₂,h₃,_⟩ := Cut.rectSpec (Cut.mkRect h (ht b hb').1 (hp a ha').1 ht' hp')
  exact hh ⟨_,h₁,_,h₂,(ht b hb').2.1,(hp a ha').2.1,h₃⟩

end SixVertexEH.ExactPairs
end
end
