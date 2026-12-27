import Sat54.Incidence
import Sat54.Arithmetic

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

def excessLinks (G : SimpleGraph V) :=
  flow G (Bare G) (UpperV G) - num (Bare G)

theorem Frame.links (h : Frame G) (up : 0 < num (UpperV G)) :
    flow G (Bare G) (UpperV G) = num (Bare G) + excessLinks G :=
  (Nat.add_sub_of_le (h.bareUp up)).symm

theorem Frame.master (h : Frame G) (up : 0 < num (UpperV G)) :
    8 * size G + num (Exposed G) + 5 * num (Lf G) =
      10 * Fintype.card V + 2 * num (UpperV G) + 3 * extra G +
      2 * size (part G (UpperV G)) + num (Joined G) + num (Bare G) +
      2 * excessLinks G + 2 * size (part G (Bare G)) :=
  have a := h.links up
  have b := h.upperCount
  have c := h.bareCount
  have d := h.pairCount
  have e := h.soloCount
  have f := h.headcount
  have g := h.degree
  by omega

theorem part_enough (G : SimpleGraph V) (p : 0 < size (part G P)) : 2 ≤ num P :=
  Nat.le_of_not_lt fun low ↦
    have a := flow_even G P
    have b := noLoop G (show num P ≤ 1 by omega)
    by omega

theorem Frame.census (h : Frame G) (up : 0 < num (UpperV G)) {q : ℕ}
    (tr : num (Corner G) = 3*q) :
    Census (Fintype.card V) (size G) q (num (UpperV G)) (extra G)
      (size (part G (Joined G))) (num (Bare G)) (size (part G (Bare G)))
      (size (part G (UpperV G))) (excessLinks G) (num (Exposed G)) (num (Lf G)) :=
  have j := h.doubles
  ⟨up,h.leaves,h.exposedBound,h.incompatible,
   fun p ↦ have k := h.specialBounds p; by omega,
   by have := h.degree; omega,
   by have := h.master up; omega,
   by have := h.links up; have := h.upperCount; omega,
   fun o ↦
     have m := h.oneUpper o
     have n := h.links up
     have l := noLoop G o.le
     have f := flow_even G (UpperV G)
     by omega,
   fun e ↦
     have k : flow G (Bare G) (UpperV G) = 0 := empty_block e
     have a := h.links up
     by omega,
   part_enough G,
   by have := h.pairEven; have := h.pairCount; omega⟩

theorem Frame.lowOnly (h : Frame G) (up : num (UpperV G) = 0) :
    num (Lf G) = 0 ∧ num (Exposed G) = 0 ∧ num (Joined G) = 0 ∧
      extra G = 0 ∧ flow G (Bare G) (UpperV G) = 0 ∧
      flow G (UpperV G) (Solo G) = 0 :=
  have k : extra G = 0 := empty_block up
  have a := h.upperCount
  by omega

theorem Frame.bareComplete (h : Frame G) (up : num (UpperV G) = 0) :
    CompleteOn G (Bare G) :=
  have all : ∀ x, deg G x ≤ 3 := fun x ↦ Nat.le_of_not_lt (nzero.mp up x)
  have p : ∀ x, Bare G x → Peak G x := fun _ b y _ ↦ (all y).trans b.1.1.hi
  fun {x y} bx by' n ↦ Classical.byContradiction fun bad ↦
    match h.sat.peaks ⟨n,bad⟩ (p x bx) (p y by') with
    | .inl ⟨u,_⟩ => h.no_corner bx.1.1 bx.1.2 u.canEnd
    | .inr ⟨u,_⟩ => h.no_corner by'.1.1 by'.1.2 u.canEnd

theorem Frame.smallClique (h : Frame G) (up : num (UpperV G) = 0) :
    num (Bare G) ≤ 4 :=
  if p : 0 < num (Bare G) then
    match npos.mp p with
    | ⟨x,b⟩ =>
      have a := (h.bareComplete up).row b
      have t := (hits_le_deg G (Bare G) x).trans b.1.1.lo
      by omega
  else by omega

theorem Frame.onlyCubic (h : Frame G) (up : num (UpperV G) = 0)
    (s : Competes (Fintype.card V) (size G)) : num (Bare G) = 2 ∧ num (Solo G) = 2 :=
  match h.triangles with
  | ⟨q,eq⟩ =>
    have lo := h.lowOnly up
    have cnt := h.headcount
    have degs := h.degree
    have pair := h.pairCount
    have even := h.pairEven
    have sol := h.soloCount
    have bar := h.bareCount
    have dbl := flow_even G (Bare G)
    have cl := (h.bareComplete up).total
    have r := h.smallClique up
    have cases : num (Bare G)=0 ∨ num (Bare G)=1 ∨ num (Bare G)=2 ∨
        num (Bare G)=3 ∨ num (Bare G)=4 := by omega
    pure_count (q := q) s (by omega) (by omega) (by omega)
      (by rcases cases with a|a|a|a|a <;> simp only [a] at cl <;> omega)

end Sat54
