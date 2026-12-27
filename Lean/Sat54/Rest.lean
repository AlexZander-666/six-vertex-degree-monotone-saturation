import Sat54.Zone
import Sat54.Census

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

def Core (G : SimpleGraph V) (x : V) := Bare G x ∨ UpperV G x
def Rest (G : SimpleGraph V) (x : V) := Lf G x ∨ Solo G x ∨ Core G x

theorem Core.hi (cx : Core G x) : 3 ≤ deg G x :=
  cx.elim (fun b ↦ b.1.1.hi) (fun d ↦ d.hi)

theorem Core.rest (cx : Core G x) : Rest G x := .inr (.inr cx)

theorem count_or (d : ∀ x, P x → ¬Q x) :
    num (fun x ↦ P x ∨ Q x) = num P + num Q :=
  have k : verts (fun x ↦ P x ∨ Q x) = verts P ∪ verts Q := by ext; simp
  have dj : Disjoint (verts P) (verts Q) :=
    disjoint_left.mpr fun _ a b ↦ d _ (mem_verts.mp a) (mem_verts.mp b)
  (congrArg Finset.card k).trans (card_union_of_disjoint dj)

theorem numCore (G : SimpleGraph V) : num (Core G) = num (Bare G) + num (UpperV G) :=
  count_or fun _ b u ↦ Nat.not_lt_of_le b.1.1.lo u

theorem numRest (G : SimpleGraph V) :
    num (Rest G) = num (Lf G) + (num (Solo G) + num (Core G)) :=
  have k : num (fun x ↦ Solo G x ∨ Core G x) = num (Solo G) + num (Core G) :=
    count_or fun _ s c ↦ have := c.hi; have := s.1; by omega
  (count_or (P := Lf G) (Q := fun x ↦ Solo G x ∨ Core G x) fun _ l a ↦
    a.elim (fun s ↦ by grind only [Lf,Solo]) (fun c ↦
      have := c.hi; by grind only [Lf])).trans (by rw [k])

theorem Rest.low (r : Rest G x) (n : ¬Core G x) : deg G x ≤ 2 ∧ ¬Paired G x :=
  have p : Paired G x → deg G x = 2 := fun a ↦ a.1
  by grind only [Rest,Lf,Solo]

theorem Frame.restSealed (h : Frame G) (j : num (Joined G) = 0) (z : num (Exposed G) = 0) :
    Sealed G (Rest G) :=
  fun {x y} rx xy ↦
    match rx with
    | .inl l => .inr (.inr (.inr (h.leaf_owner l xy).2))
    | .inr (.inl s) => .inr (.inr (s.to h xy))
    | .inr (.inr (.inl b)) => .inr (b.to h xy)
    | .inr (.inr (.inr u)) =>
      have n₁ : ¬ Paired G y := fun p ↦ nzero.mp z y ⟨p,x,xy.symm,u⟩
      have n₂ : ¬ Corner G y := fun c ↦
        have a := (h.corner_adj c xy.symm u.hi).1.lo
        Nat.not_lt_of_le a u
      have n₃ := nzero.mp j y
      have k := h.classes y
      by grind only [Rest,Core,flag]

theorem Frame.afterCore (h : Frame G) (cx : Core G x) (cy : Core G y)
    (ra : Rest G a) (rb : Rest G b) (ab : Lift G x y a b) : Core G b :=
  Classical.byContradiction fun nb ↦
    have lo := rb.low nb
    have dx := cx.hi
    have dy := cy.hi
    have da : deg G a ≤ 2 := by grind only [Lift,raised]
    have na : ¬Core G a := fun c ↦ have := c.hi; by omega
    have edge := ab.oldEnd (by grind only) (by grind only)
    have degrees := h.pair_of_lows edge da lo.1
    (ra.low na).2 ⟨degrees.1,b,edge,degrees.2⟩

theorem Frame.coreComplete (h : Frame G) (j : num (Joined G) = 0) (z : num (Exposed G) = 0)
    (small : num (Core G) ≤ 4) : CompleteOn G (Core G) :=
  fun {_ _} cx cy n ↦ Classical.byContradiction fun no ↦
    match h.sat.fiveInside (Q := Core G) (h.restSealed j z) cx.rest cy.rest ⟨n,no⟩
      (fun {_ _} a b e ↦ h.afterCore cx cy a b e) with
    | ⟨_,_,_,_,_,i,_⟩ => have := i.bound; by omega

theorem Frame.noPure (h : Frame G) (up : num (UpperV G) = 0)
    (s : Competes (Fintype.card V) (size G)) : False :=
  have r := h.onlyCubic up s
  have k := h.lowOnly up
  have n := numCore G
  have cnt := numRest G
  match nTwo r.2 with
  | ⟨x,y,sx,sy,ne,_⟩ =>
    have m : Missing G x y := ⟨ne,fun e ↦ sx.2 ⟨sx.1,y,e,sy.1⟩⟩
    have lim := h.sat.big (h.restSealed k.2.2.1 k.2.1) (.inr (.inl sx)) (.inr (.inl sy)) m
    by omega

end Sat54
