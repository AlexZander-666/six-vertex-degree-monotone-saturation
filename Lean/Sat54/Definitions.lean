import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.Sum

/-! Saturation for a weakly increasing path on six distinct vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Sat54

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (x : V) : ℕ := G.degree x
noncomputable def size (G : SimpleGraph V) : ℕ := #G.edgeFinset
noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x

def Step (G : SimpleGraph V) (u v : V) : Prop := G.Adj u v ∧ deg G u ≤ deg G v

def Dist (a b c d e f : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
  c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

def Route (R : V → V → Prop) (a b c d e f : V) : Prop :=
  Dist a b c d e f ∧ R a b ∧ R b c ∧ R c d ∧ R d e ∧ R e f

def HasSix (R : V → V → Prop) : Prop := ∃ a b c d e f, Route R a b c d e f

def Missing (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ¬G.Adj x y

def put (G : SimpleGraph V) (x y : V) : SimpleGraph V := G ⊔ edge x y

def Saturated (G : SimpleGraph V) : Prop :=
  ¬ HasSix (Step G) ∧ ∀ x y, Missing G x y → HasSix (Step (put G x y))

def Lower (n m : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] (G : SimpleGraph W), Fintype.card W = n → Saturated G → m ≤ size G

def Upper (n m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Fintype.card W = n ∧ Saturated G ∧ size G = m

def Exact (n m : ℕ) : Prop := Lower n m ∧ Upper n m

def Target : Prop :=
  (∀ m : ℕ, 1 ≤ m → Exact (12*m+4) (15*m+6)) ∧
  (∀ m : ℕ, Exact (12*m+8) (15*m+12))

end Sat54
