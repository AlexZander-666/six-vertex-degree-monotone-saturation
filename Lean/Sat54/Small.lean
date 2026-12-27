import Sat54.Rest

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem flow_or (G : SimpleGraph V) (R : V → Prop) (dj : ∀ x, P x → ¬Q x) :
    flow G (fun x ↦ P x ∨ Q x) R = flow G P R + flow G Q R :=
  have k : verts (fun x ↦ P x ∨ Q x) = verts P ∪ verts Q := by ext; simp
  have dis : Disjoint (verts P) (verts Q) :=
    disjoint_left.mpr fun _ a b ↦ dj _ (mem_verts.mp a) (mem_verts.mp b)
  (congrArg (fun s ↦ ∑ x ∈ s, hits G R x) k).trans (sum_union dis)

theorem coreFlow (G : SimpleGraph V) :
    flow G (Core G) (Core G) = 2*size (part G (Bare G)) +
      2*flow G (Bare G) (UpperV G) + 2*size (part G (UpperV G)) :=
  have split : ∀ R, flow G (Core G) R = flow G (Bare G) R + flow G (UpperV G) R :=
    fun R ↦ flow_or G R fun _ b u ↦ Nat.not_lt_of_le b.1.1.lo u
  have a := split (Core G)
  have b := split (Bare G)
  have c := split (UpperV G)
  have d := flow_swap G (Core G) (Bare G)
  have e := flow_swap G (Core G) (UpperV G)
  have f := flow_swap G (Bare G) (UpperV G)
  have k := flow_even G (Bare G)
  have l := flow_even G (UpperV G)
  by omega

theorem Frame.edgeSplit (h : Frame G) {q : ℕ} (tr : num (Corner G) = 3*q)
    (j : num (Joined G) = 0) (z : num (Exposed G) = 0) :
    2*size G = 15*q + flow G (Core G) (Core G) + 2*num (Lf G) + 4*num (Solo G) :=
  have a := h.upperCount
  have b := h.soloCount
  have c := h.bareCount
  have d := h.degree
  have e := h.headcount
  have r := h.pairCount
  have g := coreFlow G
  by omega

theorem Frame.noSmall (h : Frame G) {q : ℕ} (tr : num (Corner G) = 3*q)
    (j : num (Joined G) = 0) (z : num (Exposed G) = 0)
    (n : Fintype.card V = 6*q+8) (e : 2*size G ≤ 15*q+22)
    (m : num (Core G) ≤ 4) : False :=
  have a := (h.coreComplete j z m).total
  have b := h.edgeSplit tr j z
  have c := h.leaves
  have d := numCore G
  have l := h.headcount
  have r := h.pairCount
  have cases : num (Core G) = 0 ∨ num (Core G) = 1 ∨ num (Core G) = 2 ∨
      num (Core G) = 3 ∨ num (Core G) = 4 := by omega
  by rcases cases with v|v|v|v|v <;> simp only [v] at a <;> omega

end Sat54
