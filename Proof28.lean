import Proof27

-- Source YTypes.lean
section
/-!
# Words, admissible labels and the auxiliary data
Positions are numbered by Fin D. A partition into d rows of equal size B is
part of the data. This avoids imposing an order on the rows. Grid coordinates
are the integers from 1 through r, represented by Fin r with one added.
-/

noncomputable section
open SimpleGraph Filter
open scoped Classical
namespace SixVertexEH

/-- Parameters chosen before r in Section 18. -/
structure Scale where
  g : ℕ
  k : ℕ
  e : ℕ
  large : 200 ≤ g
  k_pos : 0 < k
  e_pos : 0 < e

namespace Scale
/-- Number of levels. -/
def levels (s : Scale) := 5 * s.g
/-- Row increment h. -/
def height (s : Scale) := 100 ^ (s.levels + 1)
/-- Target exponent a. -/
def power (s : Scale) := s.g * s.height
/-- Maximum size s₀ of a qualifying row family. -/
def cap (s : Scale) := s.levels * s.height
/-- Number d of rows. -/
def rows (s : Scale) := s.k ^ 3
/-- Number bᵢ of blocks at level i. -/
def count (s : Scale) (i : ℕ) := s.rows ^ (20 ^ i : ℕ)
/-- Total number D of positions. -/
def dim (s : Scale) := s.count s.levels
/-- Row width B. -/
def width (s : Scale) := s.dim / s.rows
/-- Number E of grid coordinates. -/
def expn (s : Scale) := 1000 * s.dim * s.e
/-- Number q of grid points. -/
def gridSize (s : Scale) (r : ℕ) := r ^ s.expn
/-- Alphabet size N. -/
def letters (s : Scale) (r : ℕ) := (s.gridSize r) ^ (s.dim ^ 4)
/-- Number m of fillings of a row. -/
def fill (s : Scale) (r : ℕ) := (s.letters r) ^ s.width
/-- The numerical conditions explicitly imposed on the parameters. -/
def Valid (s : Scale) : Prop :=
  2000 * (s.power + 1) ^ 2 ≤ s.k ∧ 4 * s.height ≤ s.k ∧
  100 < s.rows ∧ s.cap < s.rows ∧ 4 * s.power + 1 < s.rows ∧
  s.k ^ 2 ≤ s.width ∧ 16 * s.rows ^ 2 ≤ s.rows ^ 5 ∧
  (s.dim + 1) * 2 ^ s.cap + 1 ≤ s.dim ^ 2 / 8 ∧
  4000 * s.dim ^ 6 * (s.dim + 1) * s.dim ^ 2 < s.k.choose s.height ∧
  2 ^ (s.rows + s.dim) + 1 ≤ s.dim * s.e ∧
  3 * 2 ^ s.rows * (s.dim + 1) ^ 2 ≤ s.expn
/-- A block of positions. -/
abbrev Cell (s : Scale) := Finset (Fin s.dim)
/-- A family of blocks, including the special case of a family of rows. -/
abbrev Family (s : Scale) := Finset s.Cell
/-- Individual word on D positions. -/
abbrev Word (s : Scale) (r : ℕ) := Fin s.dim → Fin (s.letters r)
/-- The grid Γ. -/
abbrev Grid (s : Scale) (r : ℕ) := Fin s.expn → Fin r
/-- The real space of directions. -/
abbrev Dir (s : Scale) := Fin s.expn → ℝ
/-- The vector of real coordinates associated to a grid point. -/
def point (s : Scale) {r : ℕ} (v : s.Grid r) : s.Dir := fun i => ((v i).val : ℝ) + 1
end Scale

/-- Nested partitions with one recovery map at each parent. -/
structure Hierarchy (s : Scale) where
  parts : ℕ → s.Family
  decode : s.Cell → s.Family → s.Family
  number : s.Family → s.Cell → ℕ
  counts : ∀ i ≤ s.levels, (parts i).card = s.count i
  sizes : ∀ i ≤ s.levels, ∀ u ∈ parts i, u.card = s.dim / s.count i
  partition : ∀ i ≤ s.levels, ∀ x : Fin s.dim, ∃! u, u ∈ parts i ∧ x ∈ u
  refine : ∀ i < s.levels, ∀ u ∈ parts (i + 1), ∃ v ∈ parts i, u ⊆ v

namespace Hierarchy
variable {s : Scale}

/-- A row family with cardinality a positive multiple of h up to Rh. -/
def Qualifies (H : Hierarchy s) (P : s.Family) : Prop :=
  P ⊆ H.parts 0 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ s.levels ∧ P.card = t * s.height

/-- The family I(P) of indices for the local maps. -/
def indices (H : Hierarchy s) (P : s.Family) : s.Family :=
  insert Finset.univ (H.parts (P.card / s.height))

/-- Children of a level i block that are contained in Z. -/
def childrenIn (H : Hierarchy s) (i : ℕ) (u Z : s.Cell) : s.Family :=
  (H.parts (i + 1)).filter (fun v => v ⊆ u ∧ v ⊆ Z)

/-- Numerical labels for the blocks are distinct within each relevant level.
The recovery maps always return qualifying families on actual child subsets. -/
def Valid (H : Hierarchy s) : Prop :=
  (∀ P ⊆ H.parts 0, P.card ≤ s.cap →
    let U := H.parts (P.card / s.height)
    Set.InjOn (H.number P) (U : Set s.Cell) ∧
    ∀ u ∈ U, 1 ≤ H.number P u ∧ H.number P u ≤ s.dim) ∧
  ∀ i < s.levels, ∀ u ∈ H.parts i, ∀ C ⊆ H.childrenIn i u Finset.univ,
    H.Qualifies (H.decode u C)

/-- Admissibility, including the test at every noncontained parent. -/
def Admissible (H : Hierarchy s) (P L : s.Family) : Prop :=
  let Z := L.biUnion id
  H.Qualifies P ∧ L ⊆ H.parts (P.card / s.height) ∧
    (H.parts 0).filter (fun u => u ⊆ Z) = P ∧
    ∀ i < P.card / s.height, ∀ u ∈ H.parts i, ¬ u ⊆ Z →
      H.decode u (H.childrenIn i u Z) = P

/-- Admissible pairs (P,Z) as the entire label set. -/
def Label (H : Hierarchy s) :=
  {a : s.Family × s.Cell // ∃ L : s.Family, H.Admissible a.1 L ∧ L.biUnion id = a.2}

/-- The strict comparison requires strict row inclusion and weak position inclusion. -/
instance labelOrder (H : Hierarchy s) : PartialOrder H.Label where
  le a b := a.val = b.val ∨ (a.val.1 ⊂ b.val.1 ∧ a.val.2 ⊆ b.val.2)
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with he | h
    · rw [show a = b from Subtype.ext he]
      exact hbc
    rcases hbc with he | g
    · rw [show c = b from (Subtype.ext he).symm]
      exact Or.inr h
    exact Or.inr ⟨lt_trans h.1 g.1, Finset.Subset.trans h.2 g.2⟩
  le_antisymm a b hab hba := by
    rcases hab with he | h
    · exact Subtype.ext he
    rcases hba with he | g
    · exact Subtype.ext he.symm
    exact (lt_asymm h.1 g.1).elim

/-- The domain for signatures is exactly the pair of a subfamily of rows
and a subset of positions. -/
abbrev Sig (H : Hierarchy s) (r : ℕ) :=
  (↥((H.parts 0).powerset) × s.Cell) → s.Grid r
end Hierarchy

/-- A coloured grid graph, a direction relation and the local maps. -/
structure WordData (s : Scale) (H : Hierarchy s) (r : ℕ) where
  localMap : s.Family → s.Cell → s.Word r → s.Grid r
  pad : s.Grid r
  grid : SimpleGraph (s.Grid r)
  palette : Finset (s.Family ⊕ ℕ)
  color : s.Grid r → s.Grid r → (s.Family ⊕ ℕ)
  allow : s.Family → s.Dir → H.Sig r → (s.Cell → s.Grid r) → (s.Cell → s.Grid r) → Prop

namespace WordData
variable {s : Scale} {H : Hierarchy s} {r : ℕ}

/-- The padded signature on positions of agreement. -/
def signature (D : WordData s H r) (Z : s.Cell) (x : s.Word r) : H.Sig r :=
  fun i => if i.1.val.card ≤ s.cap ∧ i.2 ∈ H.indices i.1.val ∧ i.2 ⊆ Z
    then D.localMap i.1.val i.2 x else D.pad

/-- The padded vector on blocks outside L. -/
def vector (D : WordData s H r) (P L : s.Family) (x : s.Word r) : s.Cell → s.Grid r :=
  fun u => if u ∈ H.parts (P.card / s.height) \ L then D.localMap P u x else D.pad

/-- The signature and the vector exhibit the same ordered nonconstant pair of values. -/
def Meet (H : Hierarchy s) (σ τ : H.Sig r) (ξ η : s.Cell → s.Grid r) : Prop :=
  ∃ i u, σ i = ξ u ∧ ξ u ≠ η u ∧ η u = τ i

/-- Conditions (i)–(iv), locality and the fixed edge colours in Section 18.
Each possible L is in the palette. Additional colours have natural number
names. The density requirement applies to the entire finite palette. -/
def Valid (D : WordData s H r) : Prop :=
  (∀ P ⊆ H.parts 0, P.card ≤ s.cap → ∀ u ∈ H.indices P, ∀ x y,
    (∀ i ∈ u, x i = y i) → D.localMap P u x = D.localMap P u y) ∧
  (∀ P L, H.Admissible P L → Sum.inl L ∈ D.palette) ∧
  (∀ v w, D.grid.Adj v w → D.color v w ∈ D.palette ∧ D.color v w = D.color w v) ∧
  (∀ a b c, D.grid.Adj a b → D.grid.Adj b c → ¬ D.grid.Adj c a) ∧
  (∀ a b c d, D.grid.Adj a b → D.grid.Adj b c → D.grid.Adj c d → D.grid.Adj d a →
    a = c ∨ b = d) ∧
  (∀ X Y : Finset (s.Grid r), (s.gridSize r : ℝ) ^ ((19 : ℝ) / 20) ≤ sz X →
    (s.gridSize r : ℝ) ^ ((19 : ℝ) / 20) ≤ sz Y → ∀ a ∈ D.palette,
    ∃ x ∈ X, ∃ y ∈ Y, D.grid.Adj x y ∧ D.color x y = a) ∧
  (∀ P, H.Qualifies P → ∀ w σ ξ η, D.allow P w σ ξ η → D.allow P (-w) σ η ξ) ∧
  (∀ P Q, H.Qualifies P → H.Qualifies Q → ∀ w z σ σ' τ τ' ξ ξ' η η' u u' v v',
    D.allow P w σ ξ η → D.allow P w σ' ξ' η' → D.allow Q z τ u v → D.allow Q z τ' u' v' →
    ¬ (Meet H σ σ' u v ∧ Meet H τ τ' ξ η)) ∧
  (∀ P, H.Qualifies P → ∀ σ (Y : Finset s.Dir), (s.gridSize r : ℝ) ^ ((1 : ℝ) / 20) ≤ sz Y →
    (∀ p ∈ Y, ∃ (v : s.Grid r) (i : ℕ), 1 ≤ i ∧ i ≤ s.dim ∧ p = (i : ℝ)⁻¹ • s.point v) →
    ∀ ξ : s.Dir → s.Cell → s.Grid r, ∃ p ∈ Y, ∃ p' ∈ Y, p ≠ p' ∧ D.allow P (p' - p) σ (ξ p) (ξ p'))

/-- All four conditions for an edge witnessed by P,L. -/
def Edge (D : WordData s H r) (P L : s.Family) (x y : s.Word r) : Prop :=
  let Z := L.biUnion id
  let j := D.localMap P Finset.univ
  H.Admissible P L ∧ (∀ i ∈ Z, x i = y i) ∧
    (∀ Q ⊂ P, ∀ u ∈ H.indices Q, D.localMap Q u x = D.localMap Q u y) ∧
    D.grid.Adj (j x) (j y) ∧ D.color (j x) (j y) = Sum.inl L ∧
    ∃ w : s.Dir, w ≠ 0 ∧
      (∀ u ∈ H.parts (P.card / s.height) \ L,
        s.point (D.localMap P u y) - s.point (D.localMap P u x) = (H.number P u : ℝ) • w) ∧
      D.allow P w (D.signature Z x) (D.vector P L x) (D.vector P L y)

/-- Exact adjacency of the graph on words. -/
def Realizes (D : WordData s H r) (F : SimpleGraph (s.Word r)) : Prop :=
  ∀ x y, F.Adj x y ↔ ∃ P L, D.Edge P L x y

end WordData

/-- The recovery requirement of Section 19. A choice of cuts is indexed by
active parent and child number. The selected set S is their intersection with S₀. -/
def Recovery {s : Scale} (H : Hierarchy s) : Prop :=
  ∀ i < s.levels, ∀ P, H.Qualifies P → ∀ S₀ : s.Cell, ∀ A ⊆ H.parts i,
  let I := A ×ˢ (Finset.univ : Finset (Fin (2 * s.rows ^ 2)))
  ∀ v Z : (s.Cell × Fin (2 * s.rows ^ 2)) → s.Cell,
    (∀ j ∈ I, v j ∈ H.childrenIn i j.1 S₀ ∧ ¬ v j ⊆ Z j) →
    (∀ j ∈ I, ∀ l ∈ I, j ≠ l → v j ⊆ Z l) →
    ∃ U ⊆ I, ∀ u ∈ A, H.decode u (H.childrenIn i u (S₀.filter (fun a => ∀ j ∈ U, a ∈ Z j))) = P

/-- Short lists need only receive the other permitted local values. This is
encoded by requiring the output to agree when the available inputs agree.
Distinct restrictions are counted by an image on the subtype of positions in v. -/
def ShortLists {s : Scale} {H : Hierarchy s} {r : ℕ} (D : WordData s H r) : Prop :=
  ∀ (v : s.Cell) (j : ℕ), j ≤ s.cap →
  let choices := (H.parts 0).powerset.filter (fun P => P.card = j ∧ v ∈ H.indices P)
  ∀ L : s.Family → s.Word r → Finset (s.Grid r),
    (∀ P ∈ choices, ∀ x, (L P x).card ≤ s.gridSize r / r ^ s.e) →
    (∀ P ∈ choices, ∀ x y, (∀ T ⊆ P, ∀ u ∈ H.indices T, (T, u) ≠ (P, v) →
       D.localMap T u x = D.localMap T u y) → L P x = L P y) →
    let good := Finset.univ.filter (fun x : s.Word r =>
      4000 * s.dim ^ 6 ≤ (choices.filter (fun P => D.localMap P v x ∈ L P x)).card)
    (good.image (fun x => fun i : v => x i.val)).card < s.gridSize r ^ (s.dim ^ 2 / 8)


end SixVertexEH
end
end

-- Source YParts.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

theorem heightPos (s : Scale) : 0 < s.height := Nat.pow_pos (by decide)

theorem rowsPos (s : Scale) : 0 < s.rows := Nat.pow_pos s.k_pos

theorem dimPos (s : Scale) : 0 < s.dim := Nat.pow_pos (rowsPos s)

theorem widthEq (s : Scale) {j : ℕ} (hj : j ≤ s.levels) :
    s.dim / s.count j = blockSize s.rows s.levels j := by
  have h : s.dim = s.count j * blockSize s.rows s.levels j :=
    (pow_mul_pow_sub s.rows (Nat.pow_le_pow_right (by decide) hj)).symm
  rw [h,Nat.mul_div_cancel_left _ (show 0 < s.count j from Nat.pow_pos (rowsPos s))]

theorem equal (H : Hierarchy s) (j : ℕ) (hj : j ≤ s.levels) :
    EqualParts (H.parts j) (numBlocks s.rows j) (blockSize s.rows s.levels j) := by
  refine ⟨H.counts j hj,fun u hu => (H.sizes j hj u hu).trans (widthEq s hj),
    Nat.pow_pos (rowsPos s),?_,?_⟩
  · intro u hu v hv hne
    exact disjoint_left.mpr fun x hx hy =>
      hne ((H.partition j hj x).unique ⟨hu,hx⟩ ⟨hv,hy⟩)
  ext x
  obtain ⟨u,⟨hu,hx⟩,_⟩ := H.partition j hj x
  exact iff_of_true (mem_biUnion.mpr ⟨u,hu,hx⟩) (mem_univ _)

-- The next two calculations adapt the private partition lemmas in
-- Dai, Ma, Wang and Zhao, SixCycle/Blocks.lean, to the paper's input.
section
variable {Ω : Type} [DecidableEq Ω]
private theorem refines_of_subset [Fintype Ω] {P C : Family Ω} {m n w b W : ℕ}
    (hP : EqualParts P m W) (hC : EqualParts C n w) (hW : W = w * b)
    (h : ∀ v ∈ C, ∃ u ∈ P, v ⊆ u) : Refines P C b := by
  have part (u) (hu : u ∈ P) : (inside C u).biUnion id = u := by
    refine Subset.antisymm (biUnion_subset.2 fun v hv => (mem_filter.1 hv).2) fun x hx => ?_
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 (hC.cover ▸ mem_univ x)
    obtain ⟨t, ht, hvt⟩ := h v hv
    have hut : u = t := by
      by_contra hne
      exact disjoint_left.1 (hP.disj u hu t ht hne) hx (hvt hxv)
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, hut ▸ hvt⟩, hxv⟩
  refine ⟨part, fun u hu => Nat.eq_of_mul_eq_mul_right hC.pos ?_⟩
  have hd : (inside C u : Set (Finset Ω)).PairwiseDisjoint id := fun x hx y hy hne =>
    hC.disj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hne
  have hc : ((inside C u).biUnion id).card = (inside C u).card * w :=
    (card_biUnion hd).trans (sum_const_nat fun x hx => hC.width x (mem_filter.1 hx).1)
  rw [← hc, part u hu, hP.width u hu, hW, Nat.mul_comm]

private theorem blockSize_eq_mul (d : ℕ) {j R : ℕ} (hj : j < R) :
    blockSize d R j = blockSize d R (j + 1) * numBlocks d j ^ 19 := by
  have h : 20 ^ (j + 1) ≤ 20 ^ R := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at h
  rw [blockSize, blockSize, numBlocks, ← pow_mul, ← pow_add, pow_succ]
  congr 1
  omega


end

def parts (H : Hierarchy s) : Partitions (Fin s.dim) s.rows s.levels where
  blocks := H.parts
  equal := equal H
  refines j hj := refines_of_subset (equal H j hj.le) (equal H _ hj)
    (blockSize_eq_mul _ hj) (H.refine j hj)

def decode (H : Hierarchy s) : Decoder (Fin s.dim) := fun _ => H.decode

theorem qualifies : H.Qualifies P ↔ (parts H).IsRowSet s.height P := by
  constructor
  · rintro ⟨hp,i,hi,hi',hc⟩
    have eq : levelOf s.height P = i := by rw [levelOf,hc,Nat.mul_div_cancel _ (heightPos s)]
    exact ⟨hp,eq ▸ hi,eq ▸ hi',by rw [eq,hc]⟩
  rintro ⟨hp,hi,hi',hc⟩
  exact ⟨hp,_,hi,hi',hc⟩

theorem capOf (h : H.Qualifies P) : P.card ≤ s.cap := by
  obtain ⟨_,i,_,hi,hc⟩ := h
  rw [hc]
  exact Nat.mul_le_mul_right _ hi

theorem children (H : Hierarchy s) (i : ℕ) (u Z : s.Cell) :
    H.childrenIn i u Z = inside (inside ((parts H).blocks (i+1)) u) Z := by
  ext v
  simp [Hierarchy.childrenIn,inside,parts,and_assoc]

theorem admissible :
    H.Admissible P L ↔ (parts H).Admissible s.height (decode H) P L := by
  constructor
  · rintro ⟨hp,hs,hr,hd⟩
    refine ⟨qualifies.mp hp,hs,hr,?_⟩
    intro i hi u hu hn
    have h := hd i hi u hu hn
    rw [children] at h
    exact h
  rintro ⟨hp,hs,hr,hd⟩
  refine ⟨qualifies.mpr hp,hs,hr,?_⟩
  intro i hi u hu hn
  rw [children]
  exact hd i hi u hu hn

end SixVertexEH.PaperWords
end
end

-- Source YMaps.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

def usable (H : Hierarchy s) (P : s.Family) (u : s.Cell) : Prop :=
  P ⊆ H.parts 0 ∧ P.card ≤ s.cap ∧ u ∈ H.indices P

def maps (D : WordData s H r) : Maps (Fin s.dim) (Fin (s.letters r)) (s.Grid r) :=
  fun P u x => if usable H P u then D.localMap P u x else D.pad

theorem locality (hd : D.Valid) : IsLocal (maps D) := by
  intro P u x y he
  unfold maps
  split
  next h => exact hd.1 P h.1 h.2.1 u h.2.2 x y he
  rfl

theorem maps_eq (hp : H.Qualifies P) (hu : u ∈ H.indices P) :
    maps D P u x = D.localMap P u x := ite_eq_left ⟨hp.1,capOf hp,hu⟩

def idx (H : Hierarchy s) (P : s.Family) (u : s.Cell) : Fin s.dim :=
  if h : 1 ≤ H.number P u ∧ H.number P u ≤ s.dim then
    ⟨H.number P u - 1,by omega⟩ else ⟨0,dimPos s⟩

theorem idx_eq (hh : H.Valid) (hp : H.Qualifies P) (hu : u ∈ H.parts (P.card / s.height)) :
    (idx H P u).val + 1 = H.number P u := by
  have hb := (hh.1 P hp.1 (capOf hp)).2 u hu
  simp only [idx,dite_eq_left hb]
  omega

theorem idx_inj (hh : H.Valid) (P : s.Family) (hp : (parts H).IsRowSet s.height P) :
    Set.InjOn (idx H P) (↑((parts H).blocks (levelOf s.height P)) : Set s.Cell) := by
  intro u hu v hv he
  have hp' := qualifies.mpr hp
  apply (hh.1 P hp'.1 (capOf hp')).1 hu hv
  rw [← idx_eq hh hp' hu,← idx_eq hh hp' hv,he]

/-- Only the structural conditions of the coloured graph are used for
the exclusions. The size threshold is chosen beyond the full grid. -/
def grid (hd : D.Valid) : ColouredGraph s.Family (s.Grid r) (Fintype.card (s.Grid r) + 1) where
  rel x y L := D.grid.Adj x y ∧ D.color x y = Sum.inl L
  symm := by
    rintro x y L ⟨he,hL⟩
    exact ⟨he.symm,((hd.2.2.1 x y he).2).symm.trans hL⟩
  loopless := fun h => h.1.ne rfl
  unique := fun h h' => Sum.inl.inj (h.2.symm.trans h'.2)
  triangle := fun h h' h'' => hd.2.2.2.1 _ _ _ h.1 h'.1 h''.1
  square := fun h h' h'' h''' => hd.2.2.2.2.1 _ _ _ _ h.1 h'.1 h''.1 h'''.1
  rich := fun X _ _ hx _ => False.elim ((Nat.not_succ_le_self _) (hx.trans (card_le_univ X)))

def projectSig (H : Hierarchy s) (σ : s.Family × s.Cell → s.Grid r) : H.Sig r :=
  fun i => σ (i.1.val,i.2)

theorem meetOf {σ τ : s.Family × s.Cell → s.Grid r} {ξ η : s.Cell → s.Grid r}
    (h : SixCycle.Meet σ τ ξ η) (hs : ∀ i, σ i ≠ τ i → i.1 ⊆ H.parts 0) :
    WordData.Meet H (projectSig H σ) (projectSig H τ) ξ η := by
  obtain ⟨i,j,he,hf,hn⟩ := h
  have hi : σ i ≠ τ i := he.symm ▸ hf.symm ▸ hn
  exact ⟨(⟨i.1,mem_powerset.mpr (hs i hi)⟩,i.2),j,he,hn,hf.symm⟩

end SixVertexEH.PaperWords
end
end

-- Source YModel.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

/-- Records are padded off the domain of the signature. This makes
the cross prohibition valid on the larger record type too. -/
def allowed (hd : D.Valid) :
    AllowedPairs s.Family (s.Family × s.Cell) s.Cell s.Dir (s.Grid r)
      (pivots s.dim s.expn r) ((pivots s.dim s.expn r).card + 1) where
  ok P w σ ξ η := H.Qualifies P ∧ (∀ i, ¬i.1 ⊆ H.parts 0 → σ i = D.pad) ∧
    D.allow P w (projectSig H σ) ξ η
  symm := fun h => ⟨h.1,h.2.1,hd.2.2.2.2.2.2.1 _ h.1 _ _ _ _ h.2.2⟩
  cross := by
    intro P Q w z σ σ' τ τ' ξ η ξ' η' a b a' b' h₁ h₂ h₃ h₄ hc hc'
    refine hd.2.2.2.2.2.2.2.1 P Q h₁.1 h₃.1 w z _ _ _ _ ξ ξ' η η' a a' b b'
      h₁.2.2 h₂.2.2 h₃.2.2 h₄.2.2 ⟨meetOf hc ?_,meetOf hc' ?_⟩
    · intro i hn
      by_contra hh
      exact hn ((h₁.2.1 i hh).trans (h₂.2.1 i hh).symm)
    intro i hn
    by_contra hh
    exact hn ((h₃.2.1 i hh).trans (h₄.2.1 i hh).symm)
  rich := fun _ _ _ _ hs hc => False.elim ((Nat.not_succ_le_self _) (hc.trans (card_le_card hs)))

def data (hh : H.Valid) (hd : D.Valid) :
    GraphData (Fin s.dim) (Fin (s.letters r)) s.rows s.levels s.dim s.expn r
      ((pivots s.dim s.expn r).card + 1) (Fintype.card (s.Grid r) + 1) where
  parts := parts H
  h := s.height
  dec := decode H
  f := maps D
  isLocal := locality hd
  card_le := (Fintype.card_fin _).le
  q0 := D.pad
  index := idx H
  index_inj := idx_inj hh
  J := grid hd
  allowed := allowed hd

end SixVertexEH.PaperWords
end
end

-- Source YEdge.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable (hh : H.Valid) (hd : D.Valid)
include hh hd

theorem recordOff (i : s.Family × s.Cell) (hi : ¬ i.1 ⊆ H.parts 0) :
    (data hh hd).record L x i = D.pad := by
  change (if i.2 ⊆ cover L then maps D i.1 i.2 x else D.pad) = _
  simp [maps,usable,hi]

theorem recordEq :
    projectSig H ((data hh hd).record L x) = D.signature (cover L) x := by
  funext i
  have hi : i.1.val ⊆ H.parts 0 := mem_powerset.mp i.1.property
  change (if i.2 ⊆ cover L then maps D i.1.val i.2 x else D.pad) = _
  by_cases hc : i.2 ⊆ cover L
  · simp [maps,usable,hi,hc,WordData.signature]
  simp [hc,WordData.signature]

theorem vecEq (hp : H.Qualifies P) :
    (data hh hd).extValues P L x = D.vector P L x := by
  funext u
  change (if u ∈ H.parts (P.card / s.height) \ L then maps D P u x else D.pad) = _
  by_cases hu : u ∈ H.parts (P.card / s.height) \ L
  · have hi : u ∈ H.indices P := mem_insert_of_mem (mem_sdiff.mp hu).1
    simp [WordData.vector,hu,maps_eq hp hi]
  simp [WordData.vector,hu]

theorem alongEq (hp : H.Qualifies P) {w : s.Dir} :
    Along ((data hh hd).coeff P L) ((data hh hd).values P L x) ((data hh hd).values P L y) w ↔
    ∀ u ∈ H.parts (P.card / s.height) \ L,
      s.point (D.localMap P u y) - s.point (D.localMap P u x) = (H.number P u : ℝ) • w := by
  have eq (u) (hu : u ∈ H.parts (P.card / s.height) \ L) (i : Fin s.expn) :
      ((maps D P u y i).val:ℝ) - (maps D P u x i).val = ((idx H P u).val + (1:ℝ)) * w i ↔
      (s.point (D.localMap P u y) - s.point (D.localMap P u x)) i =
        ((H.number P u : ℝ) • w) i := by
    have hi : u ∈ H.indices P := mem_insert_of_mem (mem_sdiff.mp hu).1
    have hb := idx_eq hh hp (mem_sdiff.mp hu).1
    rw [maps_eq hp hi,maps_eq hp hi,← hb]
    simp [Scale.point]
  constructor
  · intro h u hu
    funext i
    exact (eq u hu i).mp (h ⟨u,hu⟩ i)
  intro h u i
  exact (eq u.val u.property i).mpr (congrFun (h u.val u.property) i)

theorem edgeEq : (data hh hd).Edge P L x y ↔ D.Edge P L x y := by
  have step (hp : H.Qualifies P) :
      (data hh hd).SameLower P x y ↔
      ∀ Q ⊂ P, ∀ u ∈ H.indices Q, D.localMap Q u x = D.localMap Q u y := by
    have he {Q : s.Family} (hQ : Q ⊂ P) {u : s.Cell} (hu : u ∈ H.indices Q) (z : s.Word r) :
        maps D Q u z = D.localMap Q u z :=
      ite_eq_left ⟨hQ.1.trans hp.1,(card_le_card hQ.1).trans (capOf hp),hu⟩
    constructor
    · intro h Q hQ u hu
      rw [← he hQ hu,← he hQ hu]
      exact h Q hQ u hu
    intro h Q hQ u hu
    exact (he hQ hu x).trans ((h Q hQ u hu).trans (he hQ hu y).symm)
  have hj (hp : H.Qualifies P) (z : s.Word r) :
      (data hh hd).vertex P z = D.localMap P univ z :=
    maps_eq hp (mem_insert_self ..)
  constructor
  · rintro ⟨ha,hb,hc,hj',w,hw,hv,hs⟩
    have ha' := admissible.mpr ha
    have hp := ha'.1
    rw [hj hp,hj hp] at hj'
    refine ⟨ha',hb,(step hp).mp hc,hj'.1,hj'.2,w,hw,(alongEq hh hd hp).mp hv,?_⟩
    rw [← vecEq hh hd hp,← vecEq hh hd hp]
    exact (recordEq (L:=L) (x:=x) hh hd) ▸ hs.2.2
  rintro ⟨ha,hb,hc,hj',hl,w,hw,hv,hs⟩
  have hp := ha.1
  refine ⟨admissible.mp ha,hb,(step hp).mpr hc,?_,w,hw,(alongEq hh hd hp).mpr hv,hp,?_,?_⟩
  · rw [hj hp,hj hp]
    exact ⟨hj',hl⟩
  · exact recordOff hh hd
  rw [recordEq,vecEq hh hd hp,vecEq hh hd hp]
  exact hs

end SixVertexEH.PaperWords
end
end

-- Source YLabel.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable {hh : H.Valid} {hd : D.Valid} {X : Finset (s.Word r)} {a b c : ↥X}
    {p q z : H.Label}

theorem lt_iff : p < q ↔ Smaller p.val q.val := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with h|h
    · exact (hn (.inl h.symm)).elim
    exact h
  intro h
  refine ⟨.inr h,?_⟩
  rintro (e|e)
  · exact h.1.2 (congrArg Prod.fst e).le
  exact h.1.2 e.1.1

def labels (hh : H.Valid) (hd : D.Valid) (X : Finset (s.Word r)) :
    Labelling ((data hh hd).induced X) H.Label where
  val a b h := ⟨((data hh hd).labels X).label a b,_,admissible.mpr
    ((data hh hd).edge_of_adj h).admissible,rfl⟩
  symm a b _ := Subtype.ext ((data hh hd).labels_symm a b)

theorem labeled (h : HasLabel (labels hh hd X) a b p) :
    ((data hh hd).induced X).Adj a b ∧ ((data hh hd).labels X).label a b = p.val := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e,rfl⟩

theorem rulesABC (h : FixedDistance ((parts H).rowSets s.height)
    ((parts H).indices s.height) (maps D) X) (hh : H.Valid) (hd : D.Valid) :
    ThreeRules (labels hh hd X) := by
  have T := (data hh hd).rules X h
  constructor
  · intro a b c p q z h₁ h₂ h₃
    obtain ⟨ha,ea⟩ := labeled h₁
    obtain ⟨hb,eb⟩ := labeled h₂
    obtain ⟨hc,ec⟩ := labeled h₃
    have H := T.triangle ha hc.symm hb
    unfold Labels.Apex at H
    rw [T.symm a c,T.symm b a,T.symm c b,ea,eb,ec] at H
    rcases H with h|h|h
    · exact .inl ⟨Subtype.ext h.1,lt_iff.mpr h.2⟩
    · have he : p = q := Subtype.ext h.1.symm
      exact .inr (.inl ⟨he,he.symm ▸ lt_iff.mpr h.2⟩)
    have he : q = z := Subtype.ext h.1.symm
    exact .inr (.inr ⟨he,he.symm ▸ lt_iff.mpr h.2⟩)
  · intro a b c p q h₁ h₂ h₃
    obtain ⟨ha,ea⟩ := labeled h₁
    obtain ⟨hb,eb⟩ := labeled h₂
    exact T.nested ha hb (by rw [ea,eb];exact lt_iff.mp h₃)
  intro a b c d p q z u h₁ h₂ h₃ h₄ hac hbd hn hm
  obtain ⟨ha,ea⟩ := labeled h₁
  obtain ⟨hb,eb⟩ := labeled h₂
  obtain ⟨hc,ec⟩ := labeled h₃
  obtain ⟨hd',ed⟩ := labeled h₄
  have H := T.square ⟨ha,hb,hc,hd',hn,hm,hac,hbd⟩
  unfold Labels.Corners at H
  rw [T.symm a d,T.symm c b,T.symm b a,T.symm d c,ea,eb,ec,ed] at H
  rcases H with h|h
  · exact .inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩
  exact .inr ⟨Subtype.ext h.1,Subtype.ext h.2.symm⟩

end SixVertexEH.PaperWords
end
end

-- Source YWalk.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable {hh : H.Valid} {hd : D.Valid} {X : Finset (s.Word r)} {a b c : ↥X}
    {p q z : H.Label}

theorem stepAgree (h : HasLabel (labels hh hd X) a b z) (hle : q ≤ z) :
    ∀ i ∈ q.val.2, a.val i = b.val i := by
  obtain ⟨ha,he⟩ := labeled h
  have hs : q.val.2 ⊆ z.val.2 := by
    rcases hle with h|h
    · exact (congrArg Prod.snd h).le
    exact h.2
  exact fun i hi => ((data hh hd).edge_of_adj ha).agrees i
    ((congrArg Prod.snd he).symm.subset (hs hi))

theorem walkAgree (h : Above (labels hh hd X) q a b) :
    ∀ i ∈ q.val.2, a.val i = b.val i := by
  induction h with
  | refl => exact fun _ _ => rfl
  | tail _ h ih =>
    obtain ⟨_,he,hl⟩ := h
    exact fun i hi => (ih i hi).trans (stepAgree he hl i hi)

def coord (D : WordData s H r) (P : s.Family) (u : s.Cell) (x : s.Word r) : s.Dir :=
  scaled (idx H P u) (maps D P u x)

def external (q : H.Label) (u : s.Cell) : Prop :=
  u ∈ H.parts (levelOf s.height q.val.1) ∧ ¬u ⊆ q.val.2

theorem stepDir (h : HasLabel (labels hh hd X) a b z) (hle : q ≤ z) :
    ∃ w : s.Dir, ∀ u, external q u →
      coord D q.val.1 u b.val - coord D q.val.1 u a.val = w := by
  obtain ⟨ha,he⟩ := labeled h
  let G := data hh hd
  have E := G.edge_of_adj ha
  rcases hle with h|h
  · have hr : q.val.1 = (G.labels X).rows a b := congrArg Prod.fst (h.trans he.symm)
    have hs : q.val.2 = cover ((G.labels X).blocks a b) := congrArg Prod.snd (h.trans he.symm)
    obtain ⟨w,_,hw,_⟩ := E.direction
    refine ⟨w,?_⟩
    intro u hu
    unfold external at hu
    rw [hr,hs] at hu
    have ho : u ∈ G.outside ((G.labels X).rows a b) ((G.labels X).blocks a b) :=
      mem_sdiff.mpr ⟨hu.1,fun e => hu.2 (subset_cover_of_mem e)⟩
    rw [hr]
    exact hw.scaled_sub ⟨u,ho⟩
  refine ⟨0,?_⟩
  intro u hu
  have hl : q.val.1 ⊂ (G.labels X).rows a b := by
    change q.val.1 ⊂ (((data hh hd).labels X).label a b).1
    rw [he]
    exact h.1
  have hm : maps D q.val.1 u a.val = maps D q.val.1 u b.val :=
    E.lower _ hl u (mem_insert_of_mem hu.1)
  rw [coord,coord,hm,sub_self]

theorem walkDir (h : Above (labels hh hd X) q a b) :
    ∃ w : s.Dir, ∀ u, external q u →
      coord D q.val.1 u b.val - coord D q.val.1 u a.val = w := by
  induction h with
  | refl => exact ⟨0,fun _ _ => sub_self _⟩
  | @tail b c _ h ih =>
    obtain ⟨_,he,hl⟩ := h
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := stepDir he hl
    refine ⟨z+w,fun u hu => ?_⟩
    rw [← hz u hu,← hw u hu,sub_add_sub_cancel]

end SixVertexEH.PaperWords
end
end

-- Source YCollapse.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable {hh : H.Valid} {hd : D.Valid} {X : Finset (s.Word r)} {a b c : ↥X}
    {p q z : H.Label}

theorem covered (E : (data hh hd).Edge P L a.val b.val)
    (hw : Above (labels hh hd X) q a c)
    (hn : ¬ ∃ v ∈ (data hh hd).outside P L, ∀ i ∈ v, c.val i = a.val i) :
    q.val.1 ⊆ P ∧ q.val.2 ⊆ cover L := by
  obtain ⟨M,hM,hm⟩ := q.property
  have ha := admissible.mp hM
  have sub : q.val.1 ⊆ P := by
    intro v hv
    rw [← ha.rows] at hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    by_contra hnv
    obtain ⟨w,hw',hsub⟩ := E.exists_outside_row hv hnv
    exact hn ⟨w,hw',fun i hi => (walkAgree hw i (hm.subset (hv' (hsub hi)))).symm⟩
  refine ⟨sub,?_⟩
  intro i hi
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp (hm.symm.subset hi)
  by_contra hni
  obtain ⟨w,hw',hsub⟩ := E.exists_outside (ha.sub hv)
    (levelOf_mono sub) (fun h => hni (h hiv))
  exact hn ⟨w,hw',fun j hj => (walkAgree hw j (hm.subset (subset_cover_of_mem hv (hsub hj)))).symm⟩

theorem collapse (h : Above (labels hh hd X) q a c)
    (hu : external q u) (he : ∀ i ∈ u, a.val i = c.val i) :
    ∀ v ∈ H.parts (levelOf s.height q.val.1), maps D q.val.1 v c.val = maps D q.val.1 v a.val := by
  obtain ⟨w,hw⟩ := walkDir h
  have hzero : w = 0 := by
    rw [← hw u hu,coord,coord,locality hd _ u a.val c.val he,sub_self]
  intro v hv
  by_cases hm : v ⊆ q.val.2
  · exact (locality hd _ _ _ _ fun i hi => walkAgree h i (hm hi)).symm
  exact scaled_injective (idx H q.val.1 v) (sub_eq_zero.mp ((hw v ⟨hv,hm⟩).trans hzero))

theorem arm (E : (data hh hd).Edge P L a.val b.val)
    (hw : Above (labels hh hd X) q a c)
    (hp : p.val.1 ⊂ P) (hpa : ∀ i ∈ p.val.2, a.val i = c.val i)
    (hpq : ¬p ≤ q)
    (hq : ¬Smaller q.val (P,cover L))
    (hn : ¬ ∃ v ∈ (data hh hd).outside P L, ∀ i ∈ v, c.val i = a.val i) :
    ∀ v ∈ H.parts (levelOf s.height P), maps D P v c.val = maps D P v a.val := by
  obtain ⟨hs,hu⟩ := covered E hw hn
  have he : q.val.1 = P := by
    by_contra hne
    exact hq ⟨ssubset_of_subset_of_ne hs hne,hu⟩
  have hbad : ¬p.val.2 ⊆ q.val.2 := fun h => hpq (.inr ⟨by rw [he];exact hp,h⟩)
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hbad
  obtain ⟨M,hM,hm⟩ := p.property
  obtain ⟨v,hv,hiv⟩ := mem_biUnion.mp (hm.symm.subset hi)
  obtain ⟨u,hu',huv,hiu⟩ := (parts H).exists_block_subset ((admissible.mp hM).sub hv)
    (show i ∈ v from hiv) (levelOf_mono hp.1) E.level_le
  have hExt : external q u :=
    ⟨by rw [he];exact hu',fun hh' => hi' (hh' hiu)⟩
  have hc := collapse hw hExt (fun j hj => hpa j (hm.subset (subset_cover_of_mem hv (huv hj))))
  rw [he] at hc
  exact hc

end SixVertexEH.PaperWords
end
end

-- Source YRule.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable {hh : H.Valid} {hd : D.Valid} {X : Finset (s.Word r)} {a b c : ↥X}
    {p q z : H.Label}

theorem outside (e : (data hh hd).Edge P L x y) : ((data hh hd).outside P L).Nonempty := by
  let G := data hh hd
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


theorem noVisible (e : (data hh hd).Edge P L x y) {v : s.Word r}
    (he : ∀ u ∈ H.parts (levelOf s.height P), maps D P u v = maps D P u x) :
    ¬ ∃ u ∈ (data hh hd).outside P L, ∀ i ∈ u, v i = y i := by
  rintro ⟨u,hu,h⟩
  exact e.value_ne hu ((he u (mem_sdiff.mp hu).1).symm.trans (locality hd _ _ _ _ h))

theorem ruleD (h : FixedDistance ((parts H).rowSets s.height)
    ((parts H).indices s.height) (maps D) X) (hh : H.Valid) (hd : D.Valid) :
    RuleD (labels hh hd X) := by
  rintro a b z hz p q q' hlt hpq hq hpq' hq' ⟨c,hp,hw,hw'⟩
  obtain ⟨ha,rfl⟩ := hz
  let G := data hh hd
  let P := (G.labels X).rows a b
  let L := (G.labels X).blocks a b
  have E : G.Edge P L a.val b.val := G.edge_of_adj ha
  have hr : p.val.1 ⊂ P := (lt_iff.mp hlt).1
  have he : ∀ i ∈ p.val.2, a.val i = b.val i :=
    stepAgree (show HasLabel (labels hh hd X) a b _ from ⟨ha,rfl⟩) hlt.le
  have hf : ∀ i ∈ p.val.2, b.val i = c.val i :=
    fun i hi => (he i hi).symm.trans (walkAgree hp i hi)
  have A := arm E hw hr (walkAgree hp) hpq (fun hs => hq (.inr hs))
  have B := arm E.symm hw' hr hf hpq' (fun hs => hq' (.inr hs))
  have hn : ¬ ∃ u ∈ G.outside P L, ∀ i ∈ u, c.val i = a.val i := by
    rintro ⟨u,hu,hu'⟩
    have hm : ¬ ∃ v ∈ G.outside P L, ∀ i ∈ v, c.val i = b.val i := by
      rintro ⟨v,hv,hv'⟩
      exact E.no_mixing h a.2 b.2 c.2 (mem_sdiff.mp hu).1 (le_refl _)
        (fun e => E.value_ne hu (G.isLocal _ _ _ _ e)) (mem_sdiff.mp hv).1 (le_refl _)
        (fun e => E.value_ne hv (G.isLocal _ _ _ _ e)) hu' hv'
    exact noVisible E.symm (B hm) ⟨u,hu,hu'⟩
  have e₁ := A hn
  have e₂ := B (noVisible E e₁)
  obtain ⟨u,hu⟩ := outside E
  exact E.value_ne hu ((e₁ u (mem_sdiff.mp hu).1).symm.trans (e₂ u (mem_sdiff.mp hu).1))

end SixVertexEH.PaperWords
end
end

-- Source YClass.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset
open scoped Classical
namespace SixVertexEH.PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

variable {hh : H.Valid} {hd : D.Valid} {X : Finset (s.Word r)} {a b c : ↥X}
    {p q z : H.Label}

theorem dimWidth (s : Scale) : s.dim = s.width * s.rows := by
  have h : 20^0 ≤ (20:ℕ)^s.levels := Nat.pow_le_pow_right (by decide) (Nat.zero_le _)
  have h₁ : s.rows ∣ s.dim := by
    exact dvd_pow_self _ (show 20^s.levels ≠ (0:ℕ) from Nat.ne_of_gt h)
  exact (Nat.div_mul_cancel h₁).symm

theorem expPos (s : Scale) : 0 < s.expn :=
  Nat.mul_pos (Nat.mul_pos (by decide) (dimPos s)) s.e_pos

theorem big (hs : s.Valid) (hr : s.expn < r) (hh : H.Valid) (hd : D.Valid) :
    ∃ X : Finset (s.Word r), FixedDistance ((parts H).rowSets s.height)
      ((parts H).indices s.height) (maps D) X ∧ s.fill r ^ (s.rows-1) ≤ X.card := by
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,hE⟩ := hs
  have hr₁ := lt_of_le_of_lt (show 1 ≤ s.expn from expPos s) hr
  have hq : 0 < s.gridSize r := Nat.pow_pos (Nat.zero_lt_of_lt hr₁)
  have hw₀ := (Nat.pow_pos s.k_pos (n:=2)).trans_le hw
  refine (data hh hd).exists_distance_class (rowsPos s)
    (show 0 < s.fill r from Nat.pow_pos (Nat.pow_pos hq)) ?_ ?_
  · rw [Fintype.card_fin,Fintype.card_fin,Scale.fill,← pow_mul,← dimWidth]
  refine (SixCycle.distance_vectors_le hr₁ hr hE).trans ?_
  exact (Nat.le_self_pow (Nat.pow_pos (dimPos s) (n:=4)).ne' (s.gridSize r)).trans
    (Nat.le_self_pow hw₀.ne' (s.letters r))

theorem avoidsA {V : Type} {F : SimpleGraph V} {L : Type} [PartialOrder L]
    (f : Labelling F L) (abc : ThreeRules f) (d : RuleD f) : Avoids Fᶜ graphA := by
  rintro ⟨e⟩
  have g := Embedding.complEquiv e
  rw [compl_compl] at g
  let k : Labelling graphAᶜ L :=
    ⟨fun x y h => f.val (g x) (g y) (g.map_adj_iff.mpr h),
      fun x y h => f.symm _ _ (g.map_adj_iff.mpr h)⟩
  have lift {x y : Fin 6} {a : L} (h : HasLabel k x y a) : HasLabel f (g x) (g y) a := by
    obtain ⟨h,rfl⟩ := h
    exact ⟨g.map_adj_iff.mpr h,rfl⟩
  have path {x y : Fin 6} {a : L} (h : Above k a x y) : Above f a (g x) (g y) := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨l,hl,h'⟩ := h
      exact ih.tail ⟨l,lift hl,h'⟩
  apply lem_17_3.2.2
  refine ⟨L,inferInstance,k,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ _ _ _ _ _ ha hb hc => abc.triangle _ _ _ _ _ _ (lift ha) (lift hb) (lift hc)
  · exact fun _ _ _ _ _ ha hb hlt => g.map_adj_iff.mp (abc.nested _ _ _ _ _ (lift ha) (lift hb) hlt)
  · intro x y z w a b c d ha hb hc hd h₁ h₂ h₃ h₄
    exact abc.square _ _ _ _ _ _ _ _ (lift ha) (lift hb) (lift hc) (lift hd)
      (g.injective.ne h₁) (g.injective.ne h₂) (mt g.map_adj_iff.mp h₃) (mt g.map_adj_iff.mp h₄)
  rintro y z a ha p q u h₁ h₂ h₃ h₄ h₅ ⟨x,hp,hq,hu⟩
  exact d _ _ _ (lift ha) p q u h₁ h₂ h₃ h₄ h₅ ⟨g x,path hp,path hq,path hu⟩

end SixVertexEH.PaperWords
end
end

-- Source YEnd.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo
open scoped Classical
namespace SixVertexEH
open PaperWords

/-- Proposition 18.1. The labels on the large class are the prescribed ones,
and each further restriction satisfies all four conclusions simultaneously. -/
theorem prop_18_1 (s : Scale) (H : Hierarchy s) (r : ℕ) (D : WordData s H r)
    (F : SimpleGraph (s.Word r))
    (hyp : s.Valid ∧
      H.Valid ∧
      s.expn < r ∧
      D.Valid ∧
      D.Realizes F) :
    ∃ X : Finset (s.Word r), s.fill r ^ (s.rows - 1) ≤ X.card ∧
    (subgraphOn F X).cliqueNum ≤ 2 ^ s.levels ∧
    (∃ f : Labelling (subgraphOn F X) H.Label, ThreeRules f ∧ RuleD f ∧
      ∀ x y h P L, D.Edge P L x.val y.val → (f.val x y h).val = (P, L.biUnion id)) ∧
    ∀ Y ⊆ X, let G := (subgraphOn F Y)ᶜ
             ¬ Rotation G ∧ Avoids G graphA ∧ (∀ l, 6 ≤ l → Avoids G (cycleGraph l)) ∧
               G.indepNum ≤ 2 ^ s.levels := by

  obtain ⟨hs,hh,hr,hd,hF⟩ := hyp
  let G := data hh hd
  have eq : F = G.graph := by
    ext x y
    rw [hF x y]
    exact exists_congr fun P => exists_congr fun L => (edgeEq hh hd).symm
  subst F
  obtain ⟨X,hX,hsz⟩ := big hs hr hh hd
  refine ⟨X,hsz,G.cliqueNum_le X hX,⟨labels hh hd X,rulesABC hX hh hd,ruleD hX hh hd,?_⟩,?_⟩
  · intro x y h P L hP
    have he := (edgeEq hh hd).mpr hP
    exact Prod.ext he.rows_eq (congrArg cover he.labelBlocks_eq)
  intro Y hy
  have hY : FixedDistance ((parts H).rowSets s.height) ((parts H).indices s.height) (maps D) Y :=
    fun _ hP _ hu _ hv _ hx _ hz => hX _ hP _ hu _ hv _ (hy hx) _ (hy hz)
  have habc := rulesABC hY hh hd
  obtain ⟨hrot,hc⟩ := lem_17_2 _ _ habc
  refine ⟨hrot,avoidsA _ habc (ruleD hY hh hd),hc,?_⟩
  rw [indepNum_compl]
  exact G.cliqueNum_le Y hY

end SixVertexEH
end
end

-- Source UScale.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

theorem chooseScale (g : ℕ) (hg : 200 ≤ g) : ∃ s : Scale, s.g = g ∧ s.Valid := by
  obtain ⟨p,hg'⟩ := SixCycle.paramsWithH g hg
  let e := 2^(p.d+p.D)+1+3*2^p.d*(p.D+1)^2
  have hk : 0 < p.k := (show 0 < 2000*(p.a+1)^2 by positivity).trans_le p.k_big
  let s : Scale := ⟨p.H,p.k,e,p.H_ge,hk,by unfold e; positivity⟩
  have hr : s.levels = p.R := p.R_eq.symm
  have hh : s.height = p.h := by rw [Scale.height,hr,p.h_eq]
  have ha : s.power = p.a := by rw [Scale.power,hh,p.a_eq]
  have hc : s.cap = p.s := by rw [Scale.cap,hr,hh,p.s_eq]
  have hd : s.rows = p.d := p.d_eq.symm
  have hD : s.dim = p.D := by
    rw [Scale.dim,Scale.count,hd,hr,p.D_eq];rfl
  have hB : s.width = p.B := by
    rw [Scale.width,hD,hd,p.D_mul,Nat.mul_div_cancel_left _ p.d_pos]
  have hlarge : 100 < p.d := by
    have h' : 2000 ≤ p.k := le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) (n:=2))) p.k_big
    rw [p.d_eq]
    exact lt_of_lt_of_le (by omega : 100 < p.k) (Nat.le_self_pow (by decide) _)
  have he : 2^(p.d+p.D)+1 ≤ p.D*e :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p.D_pos)
  have hE : 3*2^p.d*(p.D+1)^2 ≤ 1000*p.D*e :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.D_pos))
  refine ⟨s,hg',?_⟩
  unfold Scale.Valid Scale.expn
  rw [ha,hh,hd,hc,hB,hD]
  refine ⟨p.k_big,p.h_small,hlarge,p.s_small,p.a_small,p.k_sq_le_B,?_,p.uniform_width,
    p.hit_count,he,hE⟩
  have h16 : 16 ≤ p.d^3 := le_trans (by omega : 16 ≤ p.d) (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul_right _ h16).trans_eq (pow_add p.d 3 2).symm

theorem decoderSize (hs : s.Valid) :
    12*(s.dim+1)^3*(2^s.rows+1) < 2^(s.rows^2) := by
  have h : 20^s.levels ≤ s.height :=
    (Nat.pow_le_pow_left (by decide : 20 ≤ 100) s.levels).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hh : 3 * 20^s.levels + 20 ≤ s.rows := by
    have hk : s.k ≤ s.rows := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _
    have hbig : 100 ≤ s.height := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have := hs.2.1
    omega
  exact decoder_of_large hs.2.2.1.le hh rfl

end SixVertexEH.Choices
end
end

-- Source UParams.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

/-- Retain each parameter of the given manuscript scale definitionally. -/
def params (hs : s.Valid) : Params 1 where
  H := s.g
  R := s.levels
  h := s.height
  a := s.power
  s := s.cap
  k := s.k
  d := s.rows
  D := s.dim
  B := s.width
  c := s.rows^2
  R_eq := rfl
  h_eq := rfl
  a_eq := rfl
  s_eq := rfl
  d_eq := rfl
  D_eq := rfl
  B_eq := by simpa [Scale.width,Scale.count] using widthEq s (Nat.zero_le s.levels)
  H_ge := s.large
  h_pos := heightPos s
  a_pos := Nat.mul_pos (by have := s.large;omega) (heightPos s)
  d_ge := hs.2.2.1.le
  a_small := hs.2.2.2.2.1
  s_small := hs.2.2.2.1
  h_small := hs.2.1
  k_big := hs.1
  exponent := by
    have hh : 1 ≤ (s.height:ℝ) := by exact_mod_cast (heightPos s)
    have hg : (200:ℝ) ≤ s.g := by exact_mod_cast s.large
    rw [Scale.power,Nat.cast_mul]
    nlinarith
  hit_count := hs.2.2.2.2.2.2.2.2.1
  uniform_width := hs.2.2.2.2.2.2.2.1
  c_le := by
    have hl : 1 ≤ s.levels := Nat.mul_pos (by decide) (by have := s.large;omega)
    exact Nat.pow_le_pow_right (rowsPos s)
      (show 2 ≤ 20^s.levels from le_trans (by decide : 2 ≤ 20) (Nat.le_self_pow (by omega : s.levels ≠ 0) _))
  c_small := hs.2.2.2.2.2.2.1
  decoder := decoderSize hs

abbrev Partition (s : Scale) := Partitions (Fin s.dim) s.rows s.levels

theorem equalWidth (s : Scale) (T : Partition s) (i : ℕ) (hi : i ≤ s.levels)
    (u) (hu : u ∈ T.blocks i) : u.card = s.dim / s.count i :=
  ((T.equal i hi).width u hu).trans (widthEq s hi).symm

theorem heightUnique (T : Partition s) {i j : ℕ} (hi : i < s.levels) (hj : j < s.levels)
    (hu : u ∈ T.blocks i) (hv : u ∈ T.blocks j) (hs : s.Valid) : i = j := by
  have he := ((T.equal i hi.le).width u hu).symm.trans ((T.equal j hj.le).width u hv)
  unfold blockSize at he
  have hb := hs.2.2.1
  have h' := (pow_right_strictMono₀ (show 1 < s.rows by omega)).injective he
  apply (pow_right_strictMono₀ (by decide : 1 < (20:ℕ))).injective
  change 20^s.levels - 20^i = 20^s.levels - 20^j at h'
  change 20^i = (20:ℕ)^j
  have hi' := Nat.pow_le_pow_right (by decide : 0 < 20) hi.le
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 20) hj.le
  omega

theorem numerals (T : Partition s) :
    ∃ f : s.Family → s.Cell → ℕ, ∀ P ⊆ T.blocks 0, P.card ≤ s.cap →
    let U := T.blocks (P.card / s.height)
    Set.InjOn (f P) (U : Set s.Cell) ∧ ∀ u ∈ U, 1 ≤ f P u ∧ f P u ≤ s.dim := by
  let n (u : s.Cell) := if h : u.Nonempty then h.choose.val+1 else 1
  refine ⟨fun _ => n,?_⟩
  intro P _ hp
  have hl : P.card / s.height ≤ s.levels :=
    (Nat.div_le_div_right hp).trans_eq (Nat.mul_div_cancel _ (heightPos s))
  have E := T.equal _ hl
  have hn (v) (hv : v ∈ T.blocks (P.card / s.height)) : v.Nonempty :=
    card_pos.mp ((E.width v hv).symm ▸ E.pos)
  constructor
  · intro u hu v hv he
    have hi := hn u hu
    have hj := hn v hv
    change n u = n v at he
    simp only [n,dite_eq_left hi,dite_eq_left hj,Nat.add_right_cancel_iff] at he
    by_contra hne
    exact disjoint_left.mp (E.disj u hu v hv hne) hi.choose_spec
      ((Fin.ext he).symm ▸ hj.choose_spec)
  intro v hv
  simp only [n,dite_eq_left (hn v hv)]
  exact ⟨Nat.le_add_left _ _,(hn v hv).choose.isLt⟩

end SixVertexEH.Choices
end
end

-- Source URecover.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

def Rec (H : Hierarchy s) : Prop :=
  ∀ i < s.levels, OmitData.Works (H.parts i) (H.parts (i+1))
    ((parts H).rowSets s.height) (2*s.rows^2) (H.decode)

theorem family_mem : P ∈ (parts H).rowSets s.height ↔ H.Qualifies P := by
  constructor
  · exact fun h => qualifies.mpr (mem_filter.mp h).2
  exact fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,qualifies.mp h⟩

theorem recover (h : Rec H) : Recovery H := by
  intro i hi P hp S A ha I v Z hv hz
  let B := (H.parts i).attach.filter (fun u => u.val ∈ A)
  have mem (u : ↥(H.parts i)) : u ∈ B ↔ u.val ∈ A := by simp [B]
  have hit (u : ↥(H.parts i)) (hu : u ∈ B) (j : Fin (2*s.rows^2)) :
      (u.val,j) ∈ I := mem_product.mpr ⟨(mem u).mp hu,mem_univ _⟩
  let a : OmitData (H.parts i) (H.parts (i+1)) (2*s.rows^2) :=
    { base := S
      active := B
      without := fun u j => Z (u.val,j)
      spare := fun u j => v (u.val,j)
      spare_mem := by
        intro u hu j
        obtain ⟨hu',hl,_⟩ := mem_filter.mp (hv _ (hit u hu j)).1
        exact mem_filter.mpr ⟨hu',hl⟩
      spare_subset_base := fun u hu j => (mem_filter.mp (hv _ (hit u hu j)).1).2.2
      not_subset_without := fun u hu j => (hv _ (hit u hu j)).2
      subset_without := by
        intro u hu j w hw k hne
        exact hz _ (hit u hu j) _ (hit w hw k)
          (fun e => hne (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2)) }
  obtain ⟨σ,hσ⟩ := h i hi P (family_mem.mpr hp) a
  let U := B.biUnion fun u => (σ u).image fun j => (u.val,j)
  have sub : U ⊆ I := by
    intro j hj
    obtain ⟨u,hu,hm⟩ := mem_biUnion.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact hit u hu k
  have eq : S.filter (fun x => ∀ j ∈ U, x ∈ Z j) = a.meet σ := by
    ext x
    rw [OmitData.mem_meet,mem_filter]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h₁ Y hY
      obtain ⟨u,hu,j,hj,rfl⟩ := OmitData.mem_chosen.mp hY
      exact h₁ _ (mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨j,hj,rfl⟩⟩)
    intro h₁ j hj
    obtain ⟨u,hu,hm⟩ := mem_biUnion.mp hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact h₁ _ (OmitData.mem_chosen.mpr ⟨u,hu,k,hk,rfl⟩)
  refine ⟨U,sub,?_⟩
  intro u hu
  rw [eq,children]
  exact hσ ⟨u,ha hu⟩ ((mem _).mpr hu)

end SixVertexEH.Choices
end
end

-- Source UHierarchy.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

theorem subsetParent {T : Partition s} {i : ℕ} (hi : i < s.levels)
    (hu : u ∈ T.blocks (i+1)) : ∃ v ∈ T.blocks i, u ⊆ v := by
  have E := T.equal (i+1) hi
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by rw [E.width u hu];exact E.pos)
  obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp ((T.equal i hi.le).cover ▸ mem_univ x :
    x ∈ (T.blocks i).biUnion id)
  have hxv' : x ∈ v := hxv
  rw [← (T.refines i hi).part v hv] at hxv'
  obtain ⟨w,hw,hxw⟩ := mem_biUnion.mp hxv'
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  have eq : u = w := by
    by_contra hn
    exact disjoint_left.mp (E.disj _ hu _ hw hn) hx hxw
  exact ⟨v,hv,eq.symm ▸ hs⟩

theorem structural (T : Partition s) (f : s.Cell → s.Family → s.Family)
    (n : s.Family → s.Cell → ℕ) : ∃ H : Hierarchy s,
    H.parts = T.blocks ∧ H.decode = f ∧ H.number = n := by
  refine ⟨⟨T.blocks,f,n,fun i hi => (T.equal i hi).count,equalWidth s T,?_,
    fun _ hi _ hu => subsetParent (T:=T) hi hu⟩,rfl,rfl,rfl⟩
  intro i hi x
  have E := T.equal i hi
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp (E.cover ▸ mem_univ x : x ∈ (T.blocks i).biUnion id)
  refine ⟨u,⟨hu,hx⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  by_contra hn
  exact disjoint_left.mp (E.disj _ hv _ hu hn) hv' hx

theorem hierarchy (hs : s.Valid) :
    ∃ H : Hierarchy s, H.Valid ∧ Recovery H ∧ ∀ P, (H.indices P).card ≤ s.dim + 1 := by
  obtain ⟨T,hpos,dec,hdec⟩ := (params hs).exists_decoder
  let T' : Partition s := T
  obtain ⟨n,hn⟩ := numerals T'
  let R := T'.rowSets s.height
  have hr : R.Nonempty := by
    have hc : s.height ≤ (T'.blocks 0).card := by
      rw [(T'.equal 0 (by omega)).count]
      simp [numBlocks]
      exact (params hs).h_le_s.trans (params hs).s_small.le
    obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq hc
    have eq : levelOf s.height J = 1 := by rw [levelOf,hj,Nat.div_self (heightPos s)]
    have h₁ : 1 ≤ s.levels := (params hs).R_pos
    exact ⟨J,mem_filter.mpr ⟨mem_powerset.mpr hJ,hJ,eq.ge,eq.trans_le h₁,
      by rw [eq,hj,one_mul]⟩⟩
  let At (v : s.Cell) (j : ℕ) := j < s.levels ∧ v ∈ T'.blocks j
  let level (v : s.Cell) := if h : ∃ j, At v j then h.choose else 0
  have aux (i : ℕ) (hi : i < s.levels) (u) (hu : u ∈ T'.blocks i) : level u = i := by
    have ex : ∃ j, At u j := ⟨i,hi,hu⟩
    rw [show level u = ex.choose from dite_eq_left ex]
    exact heightUnique T' ex.choose_spec.1 hi ex.choose_spec.2 hu hs
  let good (P : s.Family) := if P ∈ R then P else hr.choose
  have fix (P : s.Family) (hp : P ∈ R) : good P = P := ite_eq_left hp
  have mem (P : s.Family) : good P ∈ R := by
    unfold good
    split
    · assumption
    exact hr.choose_spec
  let f (u : s.Cell) (C : s.Family) := good (dec (level u) u C)
  obtain ⟨H,e₁,e₂,e₃⟩ := structural T' f n
  have eq (P : s.Family) : H.Qualifies P ↔ P ∈ R := by
    rw [← family_mem]
    simp only [R,Partitions.rowSets,mem_filter,Partitions.IsRowSet,parts,e₁]
  refine ⟨H,⟨?_,?_⟩,recover ?_,?_⟩
  · rw [e₁,e₃]
    exact hn
  · intro i hi u hu C _
    rw [eq,e₂]
    exact mem _
  · intro i hi P hP a
    rw [family_mem,eq] at hP
    have hh : OmitData.Works (H.parts i) (H.parts (i+1)) R (2*s.rows^2) (dec i) := by
      rw [e₁]
      exact hdec i hi
    obtain ⟨σ,hσ⟩ := hh P hP a
    refine ⟨σ,fun u hu => ?_⟩
    have he := aux i hi u.val (by rw [← e₁];exact u.property)
    rw [e₂]
    simp only [f,he,hσ u hu]
    exact fix _ hP
  intro P
  unfold Hierarchy.indices
  rw [e₁]
  exact hpos P

end SixVertexEH.Choices
end
end

-- Source UAllowed.lean
section
noncomputable section
open SimpleGraph SixCycle SixCycle.Geo Finset Filter
open scoped Classical
namespace SixVertexEH.Choices
open PaperWords
variable {s : Scale} {H : Hierarchy s} {r : ℕ} {D : WordData s H r}
  {P L Q : s.Family} {u : s.Cell} {x y : s.Word r}

/-- Version of the final counting argument in SixCycle/AllowedPairs.lean
(Dai, Ma, Wang and Zhao) for an arbitrary family of at most D q vectors.
Here the grid in the manuscript starts at 1 in each coordinate. -/
theorem exists_anyAllowed (P I J : Type) [Fintype P] [Fintype I] [Fintype J] {D E e : ℕ}
    (hE : E = 1000 * D * e) (hi : Fintype.card I + 1 ≤ D * e)
    (U : ℕ → Finset (Dir E)) (hU : ∀ r, (U r).card ≤ D * r^E) :
    ∀ᶠ r : ℕ in atTop, Nonempty (AllowedPairs P I J (Dir E) (Grid E r) (U r)
      (r ^ (50 * D * e))) := by
  classical
  have hE₀ : 0 < E := by rw [hE, Nat.mul_assoc]; omega
  -- the constants that do not depend on `r`
  let k := Fintype.card J * (3 * E)
  let a := Fintype.card (Keys.FirstIndex k)
  let b := Fintype.card (Keys.SecondIndex k)
  let c := E * (Fintype.card I + 2 * Fintype.card J + 5)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop D,
    eventually_ge_atTop (Fintype.card P), eventually_gt_atTop (2 ^ a),
    eventually_gt_atTop (2 ^ b), eventually_ge_atTop (a * b * c)] with r hr hD hP ha hb hc
  have hr₀ : 0 < r := Nat.zero_lt_of_lt hr
  have hrE : r ≤ r ^ E := Nat.le_self_pow hE₀.ne' r
  have : Nonempty (Fin r) := ⟨⟨0, hr₀⟩⟩
  -- the number of elements of the sets `L` and `R`
  let n := r ^ (10 * (D * e))
  have hn : 2 ≤ n := hr.trans (Nat.le_self_pow (by omega) r)
  refine Keys.nonempty_allowedPairs (B := Fin r) (m := 3 * E) (n := n) ?_ ?_ ?_ ?_
  · rw [card_grid, Fintype.card_fin r]
    exact Keys.sq_mul_two_pow_lt hE₀ ha
  · rw [card_grid, Fintype.card_fin r]
    exact Keys.sq_mul_two_pow_lt hE₀ hb
  · have hk : r ^ (50 * D * e) = n ^ 5 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hk]
    exact Keys.lt_pow_five hn
  · have hU : #(U r) ≤ Fintype.card (Grid E r) ^ 2 := by
      rw [card_grid, sq]
      exact (hU r).trans (Nat.mul_le_mul_right _ (hD.trans hrE))
    have hconfig := Keys.card_config_le (P := P) (I := I) (J := J) (by rw [card_grid]; positivity)
      (Nat.zero_lt_of_lt hn) (by rw [card_grid]; exact hP.trans hrE) hU
    refine (Nat.mul_le_mul_right _ hconfig).trans_lt ?_
    rw [card_grid, ← pow_mul, ← Nat.mul_assoc]
    refine Keys.pow_mul_pred_pow_lt Fintype.card_pos (by positivity) ?_
    rw [← Nat.mul_assoc]
    refine Nat.mul_le_mul_right n ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin r]
    calc
      _ = r * (a * b * c) * (r ^ Fintype.card I * r ^ Fintype.card I) := by ring
      _ ≤ r * r * (r ^ Fintype.card I * r ^ Fintype.card I) := by gcongr
      _ = r ^ (2 + 2 * Fintype.card I) := by ring
      _ ≤ n := Nat.pow_le_pow_right hr₀ (by omega)


def piv (s : Scale) (r : ℕ) : Finset s.Dir :=
  univ.image fun p : Fin s.dim × s.Grid r =>
    (((p.1.val+1 : ℕ) : ℝ)⁻¹) • s.point p.2

theorem pivSize (s : Scale) (r : ℕ) : (piv s r).card ≤ s.dim*r^s.expn := by
  refine card_image_le.trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  exact congrArg (s.dim * ·) (card_grid _ _)

theorem memPiv (v : s.Grid r) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ s.dim) :
    (i : ℝ)⁻¹ • s.point v ∈ piv s r := by
  exact mem_image.mpr ⟨(⟨i-1,by omega⟩,v),mem_univ _,by simp [Nat.sub_add_cancel hi]⟩

abbrev Records (H : Hierarchy s) := ↥((H.parts 0).powerset) × s.Cell
def root (s : Scale) (r : ℕ) := r^(50*s.dim*s.e)
abbrev Permits (H : Hierarchy s) (r : ℕ) :=
  AllowedPairs s.Family (Records H) s.Cell s.Dir (s.Grid r) (piv s r) (root s r)

theorem chooseAllowed (hs : s.Valid) (H : Hierarchy s) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Permits H r) := by
  refine exists_anyAllowed _ _ _ (e:=s.e) rfl ?_ (piv s) (pivSize s)
  have ht : (H.parts 0).card = s.rows := by simpa [Scale.count] using H.counts 0 (Nat.zero_le _)
  have he : Fintype.card (Records H) = 2^(s.rows+s.dim) := by
    rw [Fintype.card_prod,Fintype.card_coe,card_powerset,ht,pow_add]
    simp [Scale.Cell]
  rw [he]
  exact hs.2.2.2.2.2.2.2.2.2.1

end SixVertexEH.Choices
end
end
