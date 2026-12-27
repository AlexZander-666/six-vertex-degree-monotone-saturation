import Sat54.Rest

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Exposed.missing (p : Exposed G x) (cv : Cub G v) : Missing G x v :=
  match p.2 with
  | ⟨z,xz,dz⟩ =>
    have a := p.1.1
    have b := cv.hi
    have c := cv.lo
    have d : 4 ≤ deg G z := dz
    ⟨by grind only,fun e ↦ have eq := p.1.only e xz b dz.hi; by grind only⟩

structure Spike (G : SimpleGraph V) (x v : V) : Prop where
  h : Frame G
  up : num (UpperV G) = 1
  large : 1 ≤ extra G
  px : Exposed G x
  cv : Cub G v

namespace Spike
variable (t : Spike G x v)
include t

theorem big (u : UpperV G a) : 5 ≤ deg G a :=
  have e : extra G = deg G a - 4 := one_block (f := fun y ↦ deg G y - 4) t.up u
  have k := t.large
  by omega

theorem small (n : ¬UpperV G a) (av : a ≠ v) : raised G x v a ≤ 3 :=
  have lo := t.px.1.1
  by grind only [raised,UpperV]

theorem noOut (va : Lift G x v v a) (ab : Lift G x v a b) : False :=
  have av := (va.ne (t.px.missing t.cv)).symm
  have dv : deg G v = 3 := t.cv
  have va' := va.2
  have u : UpperV G a := Classical.byContradiction fun n ↦
    have k := t.small n av
    by grind only [raised]
  have bound := t.big u
  have n : ¬UpperV G b := fun d ↦ ab.ne (t.px.missing t.cv) (nu u d t.up.le)
  have ab' := ab.2
  have dx := t.px.1.1
  by grind only [raised,UpperV]

theorem before (ax : Lift G x v a x) : G.Adj a x ∧ deg G a = 2 :=
  have ax' := ax.ne (t.px.missing t.cv)
  have dx := t.px.1.1
  have dv : deg G v = 3 := t.cv
  have av : a ≠ v := by grind only [Lift,raised]
  have e := ax.oldAdj ax' av
  have low : deg G a ≤ 2 :=
    Nat.le_of_not_lt fun d ↦
      match t.px.2 with
      | ⟨_,xz,dz⟩ =>
        have eq := t.px.1.only e.symm xz d dz.hi
        have hi := t.big dz
        by grind only [Lift,raised]
  ⟨e,(t.h.pair_of_lows e low dx.le).1⟩

theorem original (ab : Lift G x v a b) : Step G a b ∨ a=x ∧ b=v :=
  if bx : b=x then
    have k := t.before (a := a) (bx ▸ ab)
    .inl ⟨bx.symm ▸ k.1,by rw [bx,k.2,t.px.1.1]⟩
  else if bv : b=v then
    if ax : a=x then .inr ⟨ax,bv⟩ else
      have av := ne_of_ne_of_eq (ab.ne (t.px.missing t.cv)) bv
      have dv : deg G v = 3 := t.cv
      have no : ¬UpperV G a := fun u ↦
        have hi := t.big u
        by grind only [Lift,raised]
      .inl ⟨ab.oldAdj ax av,by grind only [UpperV]⟩
  else .inl (ab.toRight bx bv)

theorem left (ab : Lift G x v a b) (bc : Lift G x v b c)
    (cd : Lift G x v c d) : Step G a b :=
  (t.original ab).resolve_right fun eq ↦ t.noOut (eq.2 ▸ bc) cd

theorem right (ab : Lift G x v a b) (bc : Lift G x v b c)
    (cd : Lift G x v c d) : Step G c d :=
  (t.original cd).resolve_right fun eq ↦
    have k := t.before (a := b) (eq.1 ▸ bc)
    t.h.pairSource (t.px.missing t.cv) k.1 t.px.1.1 k.2 ab

theorem impossible : False :=
  match t.h.sat.gain (t.px.missing t.cv) with
  | ⟨_,_,_,_,_,_,ds,ab,bc,cd,de,ef⟩ =>
    t.h.sat.ban ds (t.left ab bc cd) (t.left bc cd de) (t.right ab bc cd)
      (t.right bc cd de) (t.right cd de ef)

end Spike

end Sat54
