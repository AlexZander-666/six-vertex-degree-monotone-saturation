import Sat54.Four

open Finset SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v : V}

/-- A corner of an ordinary cubic triangle. -/
def Corner (G : SimpleGraph V) (v : V) : Prop := Cub G v ∧ Peak G v ∧ Port G v

structure Tri (G : SimpleGraph V) (a b c : V) : Prop where
  ab : Dedge G a b
  bc : Dedge G b c
  ca : Dedge G c a

theorem Tri.rot (t : Tri G a b c) : Tri G b c a := ⟨t.bc,t.ca,t.ab⟩
theorem Tri.rev (t : Tri G a b c) : Tri G a c b := ⟨t.ca.rev,t.bc.rev,t.ab.rev⟩

theorem Dedge.bound (p : Dedge G a b) (q : Dedge G b c) (ac : a ≠ c)
    (t : Frame G) (xa : G.Adj x a) (dx : deg G x ≤ 2) (cu : Dedge G c u) :
    u=a ∨ u=b :=
  Classical.byContradiction fun h ↦
    have ne := not_or.mp h
    (show Run G a b c u from ⟨p,q,cu,ac,(Ne.symm ne.1),(Ne.symm ne.2)⟩).noLow t xa dx

theorem Frame.five_cubic (h : Frame G) (p : Five (Step G) a b c d e) (he : Cub G e) :
    Paired G b ∧ Dedge G c d ∧ Dedge G d e :=
  have l := h.sat.first_low p he
  match p with
  | ⟨_,ac,_,_,_,bd,be,_,ce,_,ab,bc,cd,de⟩ =>
    have hi := h.third ab bc ac
    have hc : Cub G c := Nat.le_antisymm (cd.mono.trans (de.mono.trans he.lo)) hi
    have hd : Cub G d := Nat.le_antisymm (de.mono.trans he.lo) (hi.trans cd.mono)
    have p₁ : Dedge G c d := ⟨cd.edge,hc,hd⟩
    have p₂ : Dedge G d e := ⟨de.edge,hd,he⟩
    have lb : deg G b ≤ 2 :=
      Nat.le_of_not_gt fun k ↦
        have hb : Cub G b := Nat.le_antisymm (bc.mono.trans hc.lo) k
        (show Run G b c d e from ⟨⟨bc.edge,hb,hc⟩,p₁,p₂,bd,be,ce⟩).noLow h ab.edge l
    have pr := h.pair_of_lows ab.edge l lb
    ⟨⟨pr.2,a,ab.edge.symm,pr.1⟩,p₁,p₂⟩

theorem Frame.finish_cubic (h : Frame G) (he : Cub G e) (p : Finish G e f) :
    ∃ a b c d, Dist a b c d e f ∧ Paired G b ∧ G.Adj b c ∧ Dedge G c d ∧ Dedge G d e :=
  match p with
  | ⟨a,b,c,d,t,ab,bc,cd,de⟩ =>
    have g := h.five_cubic (show Five (Step G) a b c d e by grind only [Five,Dist]) he
    ⟨a,b,c,d,t,g.1,bc.edge,g.2⟩

theorem Tri.last (t : Tri G a b c) (h : Frame G) (ax : G.Adj a x) (px : Paired G x)
    (cu : G.Adj c u) (hi : 3 ≤ deg G u) : u=a ∨ u=b :=
  match px with
  | ⟨dx,y,xy,dy⟩ =>
    have ds : Dist y x a b c u → False := fun dis ↦
      h.sat.ban dis ⟨xy.symm,dy.le.trans dx.ge⟩ ⟨ax.symm,by have := t.ab.2.1.hi; omega⟩
        t.ab.inc t.bc.inc ⟨cu,t.ca.2.1.lo.trans hi⟩
    have n₁ := xy.ne
    have n₂ := t.ab.ne
    have n₃ := t.bc.ne
    have n₄ := t.ca.ne
    have n₅ := cu.ne
    have h₁ := t.ab.2.1.hi
    have h₂ := t.ab.2.2.hi
    have h₃ := t.ca.2.1.hi
    by grind only [Dist]

theorem Tri.last_peak (t : Tri G a b c) (h : Frame G) (ax : G.Adj a x) (px : Paired G x) :
    Peak G c :=
  fun u cu ↦
    have ha := t.ab.2.1.lo
    have hb := t.ab.2.2.lo
    have hc := t.ca.2.1.hi
    have m := t.last h ax px cu
    by grind only

theorem Tri.middle (t : Tri G a b c) (h : Frame G) (ax : G.Adj a x) (px : Paired G x) :
    Corner G b :=
  have pc := t.last_peak h ax px
  have pb := t.rev.last_peak h ax px
  match (h.force px ax t.ab.2.1.hi pc t.ca.ne.symm).2 with
  | ⟨i,j,k,ds,ij,jk,ka,dk⟩ =>
    have dx := px.1
    have hb := t.ab.2.2.hi
    have hc := t.ca.2.1.hi
    have tr := t.ab.2.1.cap t.ab.1 t.ca.1.symm ax t.bc.ne (by grind only)
      (by grind only) ka.symm
    have eq : k=b := by grind only [Dist]
    have bj : G.Adj b j := eq ▸ jk.edge.symm
    have lj : deg G j ≤ 2 := Nat.le_of_not_gt fun hi ↦
      have r := t.rev.last h ax px bj hi
      by grind only [Dist]
    have pair := h.pair_of_lows ij.edge (ij.mono.trans lj) lj
    ⟨t.ab.2.2,pb,j,bj,pair.2,i,ij.edge.symm,pair.1⟩

theorem Frame.middle_peak (h : Frame G) (ax : G.Adj a x) (p : Paired G x)
    (ab : Dedge G a b) (bc : Dedge G b c) (ac : a ≠ c) (pc : Peak G c) : Peak G b :=
  match (h.force p ax ab.2.1.hi pc ac).2 with
  | ⟨u,v,w,ds,uv,vw,wa,dw⟩ =>
    have r : Dist u v w a b c → False :=
      fun t ↦ h.sat.ban t uv vw ⟨wa,dw.le.trans ab.2.1.hi⟩ ab.inc bc.inc
    have ba := ab.ne
    have cb := bc.ne
    have t : b=u ∨ b=v ∨ b=w := by grind only [Dist]
    have hd := ab.2.1.lo
    have he := bc.2.2.lo
    have lv := vw.mono.trans dw.le
    have lu := uv.mono.trans lv
    have vu := uv.edge.symm
    have wv := vw.edge.symm
    have ub := uv.edge
    have third : ∃ z, G.Adj b z ∧ z ≠ a ∧ z ≠ c ∧ deg G z ≤ 3 :=
      if eq : b=v then ⟨u,eq.symm ▸ vu,by grind only [Dist],by grind only [Dist],lu⟩
      else
        have adj : G.Adj b v := by grind only
        ⟨v,adj,by grind only [Dist],by grind only [Dist],lv⟩
    match third with
    | ⟨z,bz,za,zc,dz⟩ =>
      ab.2.2.peak3 ab.1.symm bc.1 bz ac za.symm zc.symm hd he dz

theorem Frame.close_triangle (h : Frame G) (ax : G.Adj a x) (p : Paired G x)
    (ab : Dedge G a b) (bc : Dedge G b c) (ac : a ≠ c) (pc : Peak G c) : Tri G a b c :=
  have pb := h.middle_peak ax p ab bc ac pc
  match (h.force p ax ab.2.1.hi pb ab.ne).2 with
  | ⟨i,j,k,ds,_,_,ka,dk⟩ =>
    have kb : k ≠ b := by grind only [Dist]
    have dx := p.1
    have db := ab.2.2.hi
    have pa := ab.2.1.peak3 ab.1 ax ka.symm (by grind only) kb.symm
      (by grind only) ab.2.2.lo (by omega) dk.le
    have ak : Dedge G a k := ⟨ka.symm,ab.2.1,dk⟩
    have edge : G.Adj a c :=
      if eq : k=c then eq ▸ ka.symm else h.fork pa pc ab.rev bc ak ac kb eq
    ⟨ab,bc,⟨edge.symm,bc.2.2,ab.2.1⟩⟩

theorem Frame.can_corner (h : Frame G) (cx : Cub G x) (p : Peak G x)
    (endx : CanEnd G x) : ∃ a b, Tri G x a b ∧ Corner G x ∧ Corner G a ∧ Corner G b :=
  match endx with
  | ⟨i,j,a,b,t⟩ =>
    have z := h.five_cubic t cx
    have aj := t.2.2.2.2.2.2.2.2.2.2.2.1.edge.symm
    have ax := t.2.2.2.2.2.2.2.2.1
    have tri := h.close_triangle aj z.1 z.2.1 z.2.2 ax p
    have ca := z.2.1.2.1
    have cb := tri.middle h aj z.1
    have cc := tri.rev.middle h aj z.1
    have pa : Peak G a :=
      have db := z.2.1.2.2.hi
      have dx := cx.hi
      have dj := z.1.1
      ca.peak3 tri.ab.1 tri.ca.1.symm aj tri.bc.ne (by grind only) (by grind only)
        tri.ab.2.2.lo cx.lo (by omega)
    ⟨a,b,tri.rot.rot,cc,⟨ca,pa,j,aj,z.1⟩,cb⟩

theorem Frame.ports_triangle (h : Frame G) (ax : G.Adj a x) (p : Paired G x)
    (ab : Dedge G a b) (ac : Dedge G a c) (pb : Peak G b) (pc : Peak G c) (bc : b ≠ c) :
    Tri G a b c :=
  have block : Finish G b c → False := fun f ↦
    match h.sat.fork_tail f ab ac with
    | ⟨u,v,w,ds,uv,vw,wa⟩ =>
      have hi := h.third uv vw ds.2.1
      have dx := p.1
      have db := ab.2.2.hi
      have dc := ac.2.2.hi
      have t := ab.2.1.cap ab.1 ac.1 ax bc (by grind only) (by grind only) wa.edge.symm
      by grind only [Dist]
  have edge : G.Adj b c := Classical.byContradiction fun no ↦
    match h.sat.peaks ⟨bc,no⟩ pb pc with
    | .inl ⟨f,_⟩ => block f
    | .inr ⟨f,_⟩ =>
      match h.sat.fork_tail f ac ab with
      | ⟨u,v,w,ds,uv,vw,wa⟩ =>
        block ⟨u,v,w,a,by grind only [Dist],uv,vw,wa,ab.inc⟩
  ⟨ab,⟨edge,ab.2.2,ac.2.2⟩,ac.rev⟩

theorem Frame.higher_corner (h : Frame G) (c : Cub G x) (p : Peak G x)
    (y : V) (hi : 4 ≤ deg G y) (q : Peak G y) :
    ∃ a b, Tri G x a b ∧ Corner G x ∧ Corner G a ∧ Corner G b :=
  have lo := c.lo
  have miss : Missing G x y :=
    ⟨by grind only, fun xy ↦ have := p y xy; by omega⟩
  have endx := (h.sat.peaks miss p q).resolve_right (fun h' ↦ by have := h'.2; omega)
  h.can_corner c p endx.1.canEnd

theorem Frame.small_other (h : Frame G) (ca : Cub G a) (lim : ∀ v, deg G v ≤ 3) :
    ∃ v, Cub G v ∧ a ≠ v :=
  Classical.byContradiction fun no ↦
    have unique : ∀ v, 3 ≤ deg G v → a=v := fun v hi ↦
      Classical.byContradiction fun e ↦ no ⟨v,Nat.le_antisymm (lim v) hi,e⟩
    have peak : Peak G a := fun u _ ↦ (lim u).trans ca.hi
    have sub : (univ : Finset V) ⊆ insert a (nb G a) := fun v _ ↦
      if e : v=a then mem_insert.mpr (Or.inl e)
      else
        have lo : deg G v ≤ 2 := Nat.le_of_not_gt fun hi ↦ e (unique v hi).symm
        have high := h.positive v
        if l : deg G v = 1 then mem_insert_of_mem (mem_nb.mpr (h.leaf_meets l peak).symm)
        else match h.lowUp lo with
        | ⟨w,vw,up⟩ =>
          have aw := unique w (by omega)
          mem_insert_of_mem (mem_nb.mpr (aw.symm ▸ vw.symm))
    have k := (card_le_card sub).trans (card_insert_le _ _)
    have l : #(nb G a) = 3 := ca
    have hi := h.order
    have eq := card_univ (α := V)
    by omega

theorem Frame.ring (h : Frame G) (corner : Corner G a) :
    ∃ b c, Tri G a b c ∧ Corner G b ∧ Corner G c :=
  match h.high with
  | ⟨z,pz,_⟩ =>
    if big : 4 ≤ deg G z then
      match h.higher_corner corner.1 corner.2.1 z big pz.peak with
      | ⟨b,c,r,_,cb,cc⟩ => ⟨b,c,r,cb,cc⟩
    else
      have lim : ∀ v, deg G v ≤ 3 := fun v ↦ (pz v).trans (by omega)
      have peak : ∀ v, Cub G v → Peak G v := fun v dv t _ ↦ (lim t).trans dv.hi
      match h.small_other corner.1 lim, corner.2.2 with
      | ⟨v,dv,ne⟩, ⟨x,ax,px⟩ =>
        match (h.force px ax corner.1.hi (peak v dv) ne).2 with
        | ⟨_,_,b,_,_,_,ba,db⟩ =>
          match (h.force px ax corner.1.hi (peak b db) ba.ne.symm).2 with
          | ⟨_,_,c,ds,_,_,ca,dc⟩ =>
            have r := h.ports_triangle ax px ⟨ba.symm,corner.1,db⟩
              ⟨ca.symm,corner.1,dc⟩ (peak b db) (peak c dc) (by grind only [Dist])
            ⟨b,c,r,r.middle h ax px,r.rev.middle h ax px⟩

theorem Frame.corner_adj (h : Frame G) (cx : Corner G x) (adj : G.Adj x y)
    (hy : 3 ≤ deg G y) : Corner G y :=
  match h.ring cx,cx.2.2 with
  | ⟨a,b,t,ca,cb⟩,⟨v,xv,pv⟩ =>
    have dv := pv.1
    have da := ca.1.hi
    have db := cb.1.hi
    have k := cx.1.cap t.ab.1 t.ca.1.symm xv t.bc.ne (by grind only) (by grind only) adj
    by grind only

theorem Frame.corner_low (h : Frame G) (cx : Corner G x) (adj : G.Adj x y)
    (hy : deg G y ≤ 2) : Paired G y :=
  match h.ring cx,cx.2.2 with
  | ⟨a,b,t,ca,cb⟩,⟨v,xv,pv⟩ =>
    have dv := pv.1
    have da := ca.1.hi
    have db := cb.1.hi
    have k := cx.1.cap t.ab.1 t.ca.1.symm xv t.bc.ne (by grind only) (by grind only) adj
    by grind only

theorem Frame.peak_corner (h : Frame G) (cx : Cub G x) (px : Peak G x)
    (z : V) (hz : 4 ≤ deg G z) : Corner G x :=
  match h.high with
  | ⟨v,hv,_⟩ =>
    match h.higher_corner cx px v (hz.trans (hv z)) hv.peak with
    | ⟨_,_,_,c,_,_⟩ => c

theorem Frame.no_corner (h : Frame G) (cx : Cub G x) (nx : ¬ Corner G x) :
    ¬ CanEnd G x :=
  fun e ↦
    match e with
    | ⟨a,b,c,d,p⟩ =>
      have px : Peak G x := fun y xy ↦ Nat.le_of_not_lt fun t ↦
        have eq := h.sat.extend p ⟨xy,t.le⟩
        have lo : deg G a ≤ deg G x ∧ deg G b ≤ deg G x ∧ deg G c ≤ deg G x ∧
            deg G d ≤ deg G x := by grind only [Five,Step]
        by grind only
      match h.can_corner cx px e with
      | ⟨_,_,_,yes,_,_⟩ => nx yes

end Sat54
