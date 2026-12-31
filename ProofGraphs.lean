import ProofCommon

/-!
# The graph table, with vertices numbered from zero
The order of the two ends of a listed edge is immaterial.
-/

open SimpleGraph
namespace SixVertexEH

/-- Simple graph specified by a list of edges. A diagonal entry gives no edge. -/
def edgeGraph (n : ℕ) (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in the explicit finite graphs can be tested by list membership. -/
instance instDecidableEdgeGraph (n : ℕ) (E : List (Fin n × Fin n)) :
    DecidableRel (edgeGraph n E).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

/-- N in the labelling of Table 1. -/
def graphN : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (1, 3), (3, 4), (0, 5), (1, 5), (3, 5)]

/-- J in the labelling of Table 1. -/
def graphJ : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5)]

/-- E in the labelling of Table 1. -/
def graphE : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]

/-- Bird in the labelling of Table 1. -/
def bird : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (2, 5)]

/-- F in the labelling of Table 1. -/
def graphF : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (1, 5), (3, 5)]

/-- Six-vertex path in the labelling of Table 1. -/
def sixPath : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

/-- Net in the labelling of Table 1. -/
def net : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]

/-- Six-cycle in the labelling of Table 1. -/
def sixCycle : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- Square with leaves in the labelling of Table 1. -/
def squareLeaves : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 5)]

/-- Pentagon with a leaf in the labelling of Table 1. -/
def pentagonLeaf : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)]

/-- House with a leaf in the labelling of Table 1. -/
def houseLeaf : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 4), (0, 5)]

/-- Domino in the labelling of Table 1. -/
def domino : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]

/-- A in the labelling of Table 1. -/
def graphA : SimpleGraph (Fin 6) :=
  edgeGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 5)]

/-- The bull, with two private leaves at vertices 0 and 1 of a triangle. -/
def bull : SimpleGraph (Fin 5) := edgeGraph 5 [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4)]

/-- The house, with roof 0 as in the house-with-leaf entry. -/
def house : SimpleGraph (Fin 5) := edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 4)]

end SixVertexEH
