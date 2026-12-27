import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! A second statement using lists, graph degrees and the set of attainable sizes.
This file imports no definitions or theorems of the proof. -/
open SimpleGraph
open scoped Classical
namespace Original54

def Increasing {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ p : List V, p.length = 6 ∧ p.Nodup ∧ p.IsChain G.Adj ∧
    p.IsChain (fun a b ↦ G.degree a ≤ G.degree b)

def admissible {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬Increasing G ∧ ∀ x y, x ≠ y → ¬G.Adj x y → Increasing (G ⊔ edge x y)

def counts (n : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ admissible G ∧ G.edgeFinset.card = s}

def question : Prop :=
  (∀ m : ℕ, 1 ≤ m → IsLeast (counts (12*m+4)) (15*m+6)) ∧
  (∀ m : ℕ, IsLeast (counts (12*m+8)) (15*m+12))

end Original54
