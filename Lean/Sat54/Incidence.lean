import Sat54.Exposure

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Solo.high (s : Solo G x) (h : Frame G) (xy : G.Adj x y) : 3 ≤ deg G y :=
  Nat.le_of_not_lt fun low ↦ s.2 ⟨s.1,y,xy,(h.pair_of_lows xy s.1.le (by omega)).2⟩

theorem Solo.to (s : Solo G x) (h : Frame G) (xy : G.Adj x y) : Bare G y ∨ UpperV G y :=
  if up : UpperV G y then .inr up else
    have cy : Cub G y := Nat.le_antisymm (Nat.le_of_not_lt up) (s.high h xy)
    have oy : Outer G y := ⟨cy,fun a ↦ s.2 (h.corner_low a xy.symm s.1.le)⟩
    .inl ⟨oy,fun p ↦
      match Joined.fan ⟨oy,p⟩ h with
      | ⟨_,_,_,t⟩ =>
        have e := t.bottom xy.symm s.1.le
        s.2 (e.symm ▸ t.low)⟩

theorem Bare.to (b : Bare G x) (h : Frame G) (xy : G.Adj x y) :
    Solo G y ∨ Bare G y ∨ UpperV G y :=
  if up : UpperV G y then .inr (.inr up) else
    if d : Cub G y then
      have o := b.1.far h xy d
      .inr (.inl ⟨o,fun p ↦
        match Joined.fan ⟨o,p⟩ h with
        | ⟨_,_,_,t⟩ =>
          have e := t.cubic xy.symm b.1.1
          b.2 (e.symm ▸ t.uj.2)⟩)
    else
      have n : deg G y ≠ 1 := fun l ↦
        have hi := (h.leaf_owner l xy.symm).2
        have lo := b.1.1.lo
        by omega
      have p := h.positive y
      .inl ⟨by grind only [UpperV,Cub],fun a ↦ b.2 ⟨y,xy,a⟩⟩

theorem Frame.leafFlow (h : Frame G) : flow G (UpperV G) (Lf G) = num (Lf G) :=
  (flow_swap ..).trans (flowOne fun x l ↦
    match h.lowUp (show deg G x ≤ 2 from (show deg G x = 1 from l).le.trans (by decide)) with
    | ⟨y,xy,_⟩ => ho xy (show UpperV G y from (h.leaf_owner l xy).2)
        fun _ xz _ ↦ single (show deg G x = 1 from l).le xz xy)

theorem Frame.joinedFlow (h : Frame G) : flow G (UpperV G) (Joined G) = num (Joined G) :=
  (flow_swap ..).trans (flowOne fun _ j ↦
    match j.fan h with
    | ⟨_,_,_,t⟩ => ho t.vz t.high fun _ vw dw ↦ t.top vw dw)

theorem Frame.upperCount (h : Frame G) :
    4*num (UpperV G) + extra G = num (Lf G) + flow G (UpperV G) (Solo G) +
      num (Exposed G) + num (Joined G) + flow G (Bare G) (UpperV G) +
      2*size (part G (UpperV G)) :=
  have nc : flow G (UpperV G) (Corner G) = 0 := flowZero fun _ up _ xy cy ↦
    have no := (h.corner_adj cy xy.symm up.hi).1.lo
    have g : 4 ≤ deg G _ := up
    by omega
  have eq := h.split (UpperV G)
  by simpa only [upper_block,h.leafFlow,Frame.exposedFlow,nc,Nat.add_zero,h.joinedFlow,
    flow_swap G (UpperV G) (Bare G),flow_even] using eq

theorem Frame.soloCount (h : Frame G) :
    2*num (Solo G) = flow G (UpperV G) (Solo G) + flow G (Bare G) (Solo G) :=
  have block' : block (Solo G) (deg G) = num (Solo G)*2 := blockConst fun _ s ↦ s.1
  have nl : flow G (Solo G) (Lf G) = 0 := flowZero fun _ s _ e l ↦
    have t := s.high h e
    by grind only [Lf]
  have ns : flow G (Solo G) (Solo G) = 0 := flowZero fun _ s _ e a ↦
    have t := s.high h e
    have u := a.1
    by omega
  have np : flow G (Solo G) (Paired G) = 0 := flowZero fun _ s _ e a ↦
    have t := s.high h e
    have u := a.1
    by omega
  have nc : flow G (Solo G) (Corner G) = 0 := flowZero fun _ s _ e a ↦
    s.2 (h.corner_low a e.symm s.1.le)
  have nj : flow G (Solo G) (Joined G) = 0 := flowZero fun _ s _ e j ↦
    have k := s.to h e
    have c := j.1.1.lo
    have p := j.2
    by grind only [Bare,UpperV]
  have k := h.split (Solo G)
  have t := flow_swap G (UpperV G) (Solo G)
  have u := flow_swap G (Bare G) (Solo G)
  by omega

theorem Frame.bareCount (h : Frame G) :
    3*num (Bare G) = flow G (Bare G) (UpperV G) + 2*size (part G (Bare G)) +
      flow G (Bare G) (Solo G) :=
  have block' : block (Bare G) (deg G) = num (Bare G)*3 := blockConst fun _ s ↦ s.1.1
  have nl : flow G (Bare G) (Lf G) = 0 := flowZero fun _ b _ e l ↦
    have hi := (h.leaf_owner l e.symm).2
    have lo := b.1.1.lo
    by omega
  have np : flow G (Bare G) (Paired G) = 0 := flowZero fun _ b _ e p ↦ b.2 ⟨_,e,p⟩
  have nc : flow G (Bare G) (Corner G) = 0 := flowZero fun _ b _ e a ↦
    b.1.2 (h.corner_adj a e.symm b.1.1.hi)
  have nj : flow G (Bare G) (Joined G) = 0 := flowZero fun _ b _ e j ↦
    match j.fan h with
    | ⟨_,_,_,t⟩ =>
      have eq := t.cubic e.symm b.1.1
      b.2 (eq.symm ▸ t.uj.2)
  have k := h.split (Bare G)
  have u := flow_even G (Bare G)
  by omega

theorem Frame.pairCount (h : Frame G) :
    num (Paired G) = num (Corner G) + num (Joined G) + num (Exposed G) :=
  have block' : block (Paired G) (deg G) = num (Paired G)*2 := blockConst fun _ s ↦ s.1
  have nl : flow G (Paired G) (Lf G) = 0 := flowZero fun _ b _ e l ↦
    have hi := (h.leaf_owner l e.symm).2
    have lo := b.1
    by omega
  have ns : flow G (Paired G) (Solo G) = 0 := flowZero fun _ p _ e s ↦
    have hi := s.high h e.symm
    have lo := p.1
    by omega
  have np : flow G (Paired G) (Paired G) = num (Paired G) := flowOne fun _ s ↦ h.pairRow s
  have nc : flow G (Paired G) (Corner G) = num (Corner G) :=
    (flow_swap ..).trans (flowOne fun _ cx ↦ h.cornerRow cx)
  have nj : flow G (Paired G) (Joined G) = num (Joined G) :=
    (flow_swap ..).trans (flowOne fun _ j ↦
      match j.fan h with
      | ⟨_,_,_,t⟩ => ho t.vx t.low fun _ e p ↦ t.bottom e p.1.le)
  have nb' : flow G (Paired G) (Bare G) = 0 := flowZero fun _ p _ e b ↦ b.2 ⟨_,e.symm,p⟩
  have nu' : flow G (Paired G) (UpperV G) = num (Exposed G) :=
    (flow_swap ..).trans Frame.exposedFlow
  have k := h.split (Paired G)
  by omega

theorem Frame.oneUpper (h : Frame G) (u : num (UpperV G) = 1) :
    flow G (Bare G) (UpperV G) = num (Bare G) :=
  match nOne u with
  | ⟨z,t,uniq⟩ =>
    flowOne fun _ b ↦
      match b.1.up h z t with
      | ⟨_,e,d⟩ => ho e d fun _ _ a ↦ (uniq _ a).trans (uniq _ d).symm

theorem Frame.bareUp (h : Frame G) (u : 0 < num (UpperV G)) :
    num (Bare G) ≤ flow G (Bare G) (UpperV G) :=
  match npos.mp u with
  | ⟨z,t⟩ =>
    have k : num (Bare G)*1 ≤ flow G (Bare G) (UpperV G) :=
      blockLe fun _ b ↦ match b.1.up h z t with
        | ⟨_,e,d⟩ => hp e d
    by omega

end Sat54
