import Sat54.Classes

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

/-- Five distinct points contained in a given class. -/
structure FiveIn (P : V → Prop) (a b c d e : V) : Prop where
  ha : P a
  hb : P b
  hc : P c
  hd : P d
  he : P e
  distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e

namespace FiveIn
variable (k : FiveIn P a b c d e)
include k

omit [Fintype V] in
theorem count : #({a,b,c,d,e} : Finset V) = 5 :=
  match k.distinct with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ =>
    by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]

theorem all : ({a,b,c,d,e} : Finset V) ⊆ verts P := by
  simp [insert_subset_iff,k.ha,k.hb,k.hc,k.hd,k.he]

theorem bound : 5 ≤ num P := k.count ▸ card_le_card k.all

theorem covers (n : num P ≤ 5) (p : P x) : x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e :=
  have eq := eq_of_subset_of_card_le k.all (show #(verts P) ≤ _ by rw [k.count]; exact n)
  by simpa only [← eq,mem_insert,mem_singleton] using mem_verts.mpr p

end FiveIn

def Sealed (G : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ ⦃a b⦄, P a → G.Adj a b → P b

theorem Sealed.lifted (k : Sealed G P) (px : P x) (py : P y) (t : Lift G x y a b) :
    P a ↔ P b :=
  match t.1 with
  | .inl e => ⟨fun p ↦ k p e,fun p ↦ k p e.symm⟩
  | .inr _ => by grind only

theorem Saturated.inside (s : Saturated G) (k : Sealed G P)
    (px : P x) (py : P y) (r : Route (Lift G x y) a b c d e f) :
    P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f :=
  have hit := s.hit r
  match r with
  | ⟨_,ab,bc,cd,de,ef⟩ =>
    have p := k.lifted px py ab
    have q := k.lifted px py bc
    have u := k.lifted px py cd
    have v := k.lifted px py de
    have w := k.lifted px py ef
    by grind (splits := 14) only

theorem Saturated.fiveInside (s : Saturated G) (k : Sealed G P)
    (px : P x) (py : P y) (m : Missing G x y)
    (cond : ∀ ⦃a b⦄, P a → P b → Lift G x y a b → Q b) :
    ∃ a b c d e, FiveIn Q a b c d e ∧ Lift G x y a b ∧ Lift G x y b c ∧
      Lift G x y c d ∧ Lift G x y d e :=
  match s.gain m with
  | ⟨a,b,c,d,e,f,r⟩ =>
    match s.inside k px py r,r with
    | ⟨pa,pb,pc,pd,pe,pf⟩,⟨ds,ab,bc,cd,de,ef⟩ =>
      ⟨b,c,d,e,f,⟨cond pa pb ab,cond pb pc bc,cond pc pd cd,cond pd pe de,cond pe pf ef,
        by grind only [Dist]⟩,bc,cd,de,ef⟩

theorem Saturated.big (s : Saturated G) (k : Sealed G P)
    (px : P x) (py : P y) (m : Missing G x y) : 5 ≤ num P :=
  match s.fiveInside k px py m (Q := P) (fun {_ _} _ pb _ ↦ pb) with
  | ⟨_,_,_,_,_,i,_⟩ => i.bound

/-- The old point sequence may already exist. Isolate the first comparison which fails. -/
theorem Saturated.deviation (s : Saturated G) (r : Route (Lift G x y) a b c d e f) :
    ¬ Step G a b ∨ ¬ Step G b c ∨ ¬ Step G c d ∨ ¬ Step G d e ∨ ¬ Step G e f :=
  Classical.byContradiction fun no ↦
    have k := r.1
    s.ban k (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)

end Sat54
