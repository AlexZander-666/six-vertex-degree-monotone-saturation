import Sat54.PeakEnd

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Frame.twoLarge (h : Frame G) (up : num (UpperV G) = 2)
    (joined : num (Joined G) = 0) (bare : num (Bare G) = 1)
    (corn : num (Corner G) = 0) (pairs : num (Paired G) = 2)
    (p : Exposed G x) : False :=
  match nOne bare with
  | ⟨v,bv,_⟩ =>
    have m := p.missing bv.1.1
    have dx := p.1.1
    have dv : deg G v = 3 := bv.1.1
    let q := fun w ↦ Core G w ∨ w=x
    have eq : num q = num (Core G) + num (fun w ↦ w=x) :=
      count_or fun _ c e ↦ have k := c.hi; by grind only
    have one : num (fun w ↦ w=x) = 1 := card_eq_one.mpr ⟨x,Finset.ext fun a ↦ mem_verts.trans mem_singleton.symm⟩
    have bound := numCore G
    have low : ∀ w, ¬q w → raised G x v w ≤ 2 :=
      fun w nw ↦
        have a : ¬Core G w ∧ w ≠ x ∧ w ≠ v :=
          ⟨fun c ↦ nw (.inl c),fun e ↦ nw (.inr e),fun e ↦ nw (.inl (.inl (e.symm ▸ bv)))⟩
        have nc := nzero.mp corn w
        have nj := nzero.mp joined w
        have d : deg G w ≤ 2 := by grind only [Core,Bare,UpperV,Joined,Outer,Cub]
        by simp [raised,a.2.1,a.2.2,d]
    have after : ∀ {a b}, Lift G x v a b → q b :=
      fun {a b} ab ↦ Classical.byContradiction fun nb ↦
        have ra := ab.2.trans (low b nb)
        have rb := low b nb
        have src : deg G a ≤ 2 ∧ a ≠ x ∧ a ≠ v := by grind only [raised]
        have tgt : deg G b ≤ 2 ∧ b ≠ x ∧ b ≠ v := by grind only [raised]
        have e := ab.oldAdj src.2.1 src.2.2
        have l := h.pair_of_lows e src.1 tgt.1
        have pa : Paired G a := ⟨l.1,b,e,l.2⟩
        have pb : Paired G b := ⟨l.2,a,e.symm,l.1⟩
        have sub : ({a,b,x} : Finset V) ⊆ verts (Paired G) := by
          simp [insert_subset_iff,pa,pb,p.1]
        have k : #({a,b,x} : Finset V) = 3 :=
          card_eq_three.mpr ⟨a,b,x,e.ne,src.2.1,tgt.2.1,rfl⟩
        have t : #({a,b,x} : Finset V) ≤ num (Paired G) := card_le_card sub
        by omega
    match h.sat.gain m with
    | ⟨_,b,c,d,e,f,ds,ab,bc,cd,de,ef⟩ =>
      have i : FiveIn q b c d e f :=
        ⟨after ab,after bc,after cd,after de,after ef,by grind only [Dist]⟩
      have l := i.bound
      by omega

theorem Frame.noExposed (h : Frame G) (s : Competes (Fintype.card V) (size G))
    (up : 0 < num (UpperV G)) (z : 0 < num (Exposed G)) : False :=
  match h.triangles,npos.mp z with
  | ⟨q,tr⟩,⟨x,px⟩ =>
    have dbl := h.doubles
    match (h.census up tr).at_peak s z with
    | ⟨_,_,_,_,.inl ⟨k,d,c⟩⟩ =>
      if e : 0 < num (Joined G) then
        match npos.mp e with
        | ⟨_,j⟩ => Spike.impossible ⟨h,k,d,px,j.1.1⟩
      else
        match npos.mp (show 0 < num (Bare G) by omega) with
        | ⟨_,b⟩ => Spike.impossible ⟨h,k,d,px,b.1.1⟩
    | ⟨_,_,_,_,.inr ⟨k,_,y⟩⟩ =>
      have pc := h.pairCount
      h.twoLarge k (by omega) y (by omega) (by omega) px

end Sat54
