import Sat54.Triples

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Exposed.on_top (px : Exposed G x) (h : Frame G) (p : Peak G z) :
    G.Adj x z ∧ UpperV G z :=
  match px.2 with
  | ⟨_y,xy,dy⟩ =>
    have eq := h.port_unique ⟨x,xy.symm,px.1⟩ dy p
    ⟨eq.symm ▸ xy,eq.symm ▸ dy⟩

theorem Exposed.unique (px : Exposed G x) (h : Frame G) (p : Peak G a) (q : Peak G b) :
    a=b :=
  have r := px.on_top h q
  h.port_unique ⟨x,r.1.symm,px.1⟩ r.2 p

theorem Frame.exposedBound (h : Frame G) : num (Exposed G) ≤ 2 :=
  if ex : ∃ x, Exposed G x then
    match ex,h.high with
    | ⟨x,px⟩,⟨z,p,_⟩ =>
      have r := px.on_top h p.peak
      have s := p.strict (fun _ q ↦ px.unique h q p.peak)
      match px.1.2 with
      | ⟨a,xa,da⟩ =>
        have sub : verts (Exposed G) ⊆ ({x,a} : Finset V) := fun y m ↦
          have py : Exposed G y := mem_verts.mp m
          if eq : y=x then mem_insert.mpr (.inl eq) else
            have xy := h.ears ⟨r.1,.inr px.1⟩
              ⟨(py.on_top h p.peak).1,.inr py.1⟩ s r.2 (Ne.symm eq)
            have ya : y=a := Classical.byContradiction fun n ↦
              have i := h.pair_owner px.1.1 da xa xy (Ne.symm n)
              have j := py.1.1
              by omega
            mem_insert.mpr (.inr (mem_singleton.mpr ya))
        (card_le_card sub).trans (by simp [xa.ne])
  else (nzero.mpr fun x px ↦ ex ⟨x,px⟩).le.trans (Nat.zero_le _)

theorem Frame.exposedFlow : flow G (UpperV G) (Paired G) = num (Exposed G) :=
  calc
    _ = flow G (Paired G) (UpperV G) := flow_swap ..
    _ = ∑ x, if Paired G x then hits G (UpperV G) x else 0 := sum_filter _ _
    _ = ∑ x, flag (Exposed G) x :=
      sum_congr rfl fun x _ ↦
        if a : Paired G x then
          if b : Exposed G x then
            match b.2 with
            | ⟨y,xy,dy⟩ =>
              have one := ho xy dy fun _ xz dz ↦ a.only xz xy dz.hi dy.hi
              by simp [flag,a,b,one]
          else
            have zero : hits G (UpperV G) x = 0 := hz fun z xz dz ↦ b ⟨a,z,xz,dz⟩
            by simp [flag,a,b,zero]
        else
          have n : ¬Exposed G x := fun p ↦ a p.1
          by simp [flag,a,n]
    _ = _ := flag_sum _

theorem Frame.leaves (h : Frame G) : num (Lf G) ≤ 1 :=
  countOne fun _ a _ b ↦ h.one_leaf a b

theorem Frame.incompatible (h : Frame G) : num (Exposed G) = 0 ∨ num (Lf G) = 0 :=
  if le : num (Lf G) = 0 then .inr le else
    match npos.mp (Nat.pos_of_ne_zero le) with
    | ⟨_,l⟩ => .inl (nzero.mpr fun x p ↦
      match p.2 with
      | ⟨_,xy,dy⟩ => h.leaf_no_upperPort l dy ⟨x,xy.symm,p.1⟩)

theorem Frame.special (h : Frame G) (h₁ : 0 < num (Lf G) + num (Exposed G)) :
    ∃ z, Highest G z ∧ UpperV G z ∧ ∀ y, Peak G y → y=z :=
  match h.high with
  | ⟨z,p,_⟩ =>
    if le : num (Lf G) = 0 then
      match npos.mp (show 0 < num (Exposed G) by omega) with
      | ⟨_,e⟩ => ⟨z,p,(e.on_top h p.peak).2,fun _ q ↦ e.unique h q p.peak⟩
    else
      match npos.mp (Nat.pos_of_ne_zero le) with
      | ⟨_,l⟩ => ⟨z,p,h.leaf_four l p,fun _ q ↦ h.leaf_unique_peak l q p.peak⟩

theorem Frame.specialBounds (h : Frame G) (h₁ : 0 < num (Lf G) + num (Exposed G)) :
    num (Corner G) = 0 ∧ (num (UpperV G) = 1 ∨
      (1 ≤ size (part G (UpperV G)) ∧ 1 ≤ extra G)) :=
  match h.special h₁ with
  | ⟨z,_,dz,sole⟩ =>
    have r : 4 ≤ deg G z := dz
    have no : num (Corner G) = 0 := nzero.mpr fun x cx ↦
      have e := sole x cx.2.1
      have d := cx.1.lo
      by grind only
    if eq : num (UpperV G) = 1 then ⟨no,.inl eq⟩ else
      have pos : 0 < num (UpperV G) := npos.mpr ⟨z,dz⟩
      have ex : ∃ x, UpperV G x ∧ x ≠ z :=
        Classical.byContradiction fun lack ↦
          have tot : ∀ x, UpperV G x → x=z := fun x dx ↦
            Classical.byContradiction fun n ↦ lack ⟨x,dx,n⟩
          have lim : num (UpperV G) ≤ 1 := countOne fun _ a _ b ↦ (tot _ a).trans (tot _ b).symm
          by omega
      match ex with
      | ⟨x,dx,ne⟩ =>
        match uphill (show ¬Peak G x from fun p ↦ ne (sole x p)) with
        | ⟨y,xy,gt⟩ =>
          have u : 4 ≤ deg G x := dx
          have dy : UpperV G y := u.trans gt.le
          have m := flowPos dx xy dy
          have k := flow_even G (UpperV G)
          have n := dy.bound
          ⟨no,.inr ⟨by omega,by omega⟩⟩

end Sat54
