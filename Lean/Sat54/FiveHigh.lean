import Sat54.Small
import Sat54.Matching

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem FiveIn.lowPair (p : FiveIn P a b c d e) (lim : num P ≤ 5)
    (pu : P u) (pv : P v) (uv : u ≠ v) {D : V → ℕ}
    (ab : D a ≤ D b) (bc : D b ≤ D c) (cd : D c ≤ D d) (de : D d ≤ D e)
    (du : D u ≤ 3) (dv : D v ≤ 3)
    (thin : ∀ w, P w → D w ≤ 3 → w=u ∨ w=v) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) :=
  have i := p.covers lim pu
  have j := p.covers lim pv
  have ne := p.distinct
  have db : D b ≤ 3 := by grind only
  have x := thin a p.ha (ab.trans db)
  have y := thin b p.hb db
  by grind only

theorem Frame.noFive (h : Frame G) (j : num (Joined G) = 0) (z : num (Exposed G) = 0)
    (up : num (UpperV G) = 1) (y₀ : num (Bare G) = 4)
    (g : size (part G (Bare G)) ≤ 2) : False :=
  match fourMatch y₀ g with
  | ⟨x,y,u,v,bx,by',bu,bv,m,n,xu,xv,yu,yv⟩ =>
    have cx : Core G x := .inl bx
    have cy : Core G y := .inl by'
    have k := numCore G
    have small : num (Core G) ≤ 5 := by omega
    have du : raised G x y u ≤ 3 := by simpa [raised,xu.symm,yu.symm] using bu.1.1.lo
    have dv : raised G x y v ≤ 3 := by simpa [raised,xv.symm,yv.symm] using bv.1.1.lo
    have thin : ∀ w, Core G w → raised G x y w ≤ 3 → w=u ∨ w=v :=
      fun w cw low ↦
        have hi := cw.hi
        have raw : deg G w ≤ 3 ∧ w ≠ x ∧ w ≠ y := by grind only [raised]
        have bw : Bare G w := cw.elim id (fun b ↦ False.elim (Nat.not_lt_of_le raw.1 b))
        have ne := m.1
        have nn := n.1
        have set : verts (Bare G) = {x,y,u,v} :=
          (eq_of_subset_of_card_le (show ({x,y,u,v} : Finset V) ⊆ verts (Bare G) by
            simp [insert_subset_iff,bx,by',bu,bv])
            (show #(verts (Bare G)) ≤ _ by rw [show #(verts (Bare G)) = 4 from y₀]
                                         ; simp [ne,xu,xv,yu,yv,nn])).symm
        have ww := mem_verts.mpr bw
        by simpa [set,raw.2.1,raw.2.2] using ww
    match h.sat.fiveInside (Q := Core G) (h.restSealed j z) cx.rest cy.rest m
      (fun {_ _} a b e ↦ h.afterCore cx cy a b e) with
    | ⟨_,_,_,_,_,p,ab,bc,cd,de⟩ =>
      have t := p.lowPair small (.inl bu) (.inl bv) n.1 ab.2 bc.2 cd.2 de.2 du dv thin
      have no := n.2
      have no' := n.symm.2
      have edge := ab.1
      by grind only

theorem Frame.noClosed (h : Frame G) (s : Competes (Fintype.card V) (size G))
    (up : 0 < num (UpperV G)) (j : num (Joined G) = 0) (z : num (Exposed G) = 0) : False :=
  match h.triangles with
  | ⟨_,tr⟩ =>
    have dj := h.doubles
    match (h.census up tr).closed s (by omega) z with
    | ⟨n,r,.inl sm⟩ =>
      have k := numCore G
      h.noSmall tr j z n r (by omega)
    | ⟨_,_,.inr ⟨u,b,g⟩⟩ => h.noFive j z u b g

end Sat54
