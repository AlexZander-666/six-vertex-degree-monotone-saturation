import Sat54.Rest

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

def Pocket (G : SimpleGraph V) (a : V) : Prop := Solo G a ∨ Bare G a

theorem numPocket (G : SimpleGraph V) :
    num (Pocket G) = num (Solo G) + num (Bare G) :=
  count_or fun _ s b ↦ have h := s.1; have k := b.1.1.hi; by omega

theorem Pocket.neighbors (p : Pocket G a) (h : Frame G) (e : G.Adj a b) :
    Pocket G b ∨ UpperV G b :=
  match p with
  | .inl s => (s.to h e).elim (fun t ↦ .inl (.inr t)) Or.inr
  | .inr w => (w.to h e).elim (fun t ↦ .inl (.inl t)) (fun k ↦ k.imp_left Or.inr)

theorem Pocket.small (p : Pocket G a) : deg G a ≤ 3 :=
  p.elim (fun s ↦ s.1.le.trans (by decide)) (fun b ↦ b.1.1.lo)

/-- Either two singletons or a singleton and the unique vertex of degree at least four. -/
structure Plug (G : SimpleGraph V) (x y : V) : Prop where
  h : Frame G
  up : num (UpperV G) = 1
  left : Solo G x
  right : Solo G y ∨ UpperV G y
  missing : Missing G x y

namespace Plug
variable (k : Plug G x y)
include k

theorem greatest (d : UpperV G u) : Highest G u :=
  fun v ↦ if w : UpperV G v then (nu w d k.up.le) ▸ le_rfl
    else (Nat.le_of_not_ge (show ¬ 4 ≤ deg G v from w)).trans d

theorem short (low : ¬UpperV G v) : raised G x y v ≤ 3 :=
  have l := k.left.1
  have r := k.right
  by grind only [raised,UpperV,Solo]

theorem before (s : Lift G x y a b) : ¬ UpperV G a :=
  fun d ↦
    have no : ¬UpperV G b := fun t ↦ s.ne k.missing (nu d t k.up.le)
    have sm := k.short no
    have cmp := s.2
    have lower : 4 ≤ deg G a := d
    by grind only [raised]

theorem backward (s : Lift G x y a b) (pb : Pocket G b) : Pocket G a :=
  have n := k.before s
  have l := k.left
  have r := k.right
  match s.1 with
  | .inl e => (pb.neighbors k.h e.symm).resolve_right n
  | .inr _ => by grind only [Pocket]

theorem forward (s : Lift G x y a b) (t : Lift G x y b c) (pa : Pocket G a) :
    Pocket G b :=
  have n := k.before t
  have l := k.left
  have r := k.right
  match s.1 with
  | .inl e => (pa.neighbors k.h e).resolve_right n
  | .inr _ => by grind only [Pocket]

theorem old (s : Lift G x y a b) (n : ¬ Pocket G a) : Step G a b :=
  have before := k.before s
  have l := k.left
  have r := k.right
  have ax : a ≠ x := by grind only [Pocket]
  have ay : a ≠ y := by grind only [Pocket]
  if u : UpperV G b then ⟨s.oldAdj ax ay,k.greatest u a⟩ else
    have no : ¬ Pocket G b := fun pb ↦ n (k.backward s pb)
    s.toRight (by grind only [Pocket]) (by grind only [Pocket])

theorem large : 5 ≤ num (Pocket G) :=
  match k.h.sat.gain k.missing with
  | ⟨a,b,c,d,e,f,ds,ab,bc,cd,de,ef⟩ =>
    have pa : Pocket G a := Classical.byContradiction fun na ↦
      have nb : ¬Pocket G b := fun pb ↦ na (k.backward ab pb)
      have nc : ¬Pocket G c := fun pc ↦ nb (k.backward bc pc)
      have nd : ¬Pocket G d := fun pd ↦ nc (k.backward cd pd)
      have ne : ¬Pocket G e := fun pe ↦ nd (k.backward de pe)
      k.h.sat.ban ds (k.old ab na) (k.old bc nb) (k.old cd nc) (k.old de nd) (k.old ef ne)
    have pb := k.forward ab bc pa
    have pc := k.forward bc cd pb
    have pd := k.forward cd de pc
    have pe := k.forward de ef pd
    FiveIn.bound (a := a) (b := b) (c := c) (d := d) (e := e)
      ⟨pa,pb,pc,pd,pe,by grind only [Dist]⟩
end Plug

end Sat54
