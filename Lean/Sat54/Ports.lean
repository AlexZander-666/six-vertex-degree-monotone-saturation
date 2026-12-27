import Sat54.Triangle

open SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V}

def Outer (G : SimpleGraph V) (x : V) : Prop := Cub G x ∧ ¬ Corner G x
def Joined (G : SimpleGraph V) (x : V) : Prop := Outer G x ∧ Port G x
def Bare (G : SimpleGraph V) (x : V) : Prop := Outer G x ∧ ¬Port G x
def UpperV (G : SimpleGraph V) (x : V) : Prop := 4 ≤ deg G x

theorem Outer.far (o : Outer G v) (t : Frame G) (e : G.Adj v u) (c : Cub G u) :
    Outer G u :=
  ⟨c,fun k ↦ o.2 (t.corner_adj k e.symm o.1.hi)⟩

theorem Outer.up (o : Outer G v) (t : Frame G) (z : V) (hi : UpperV G z) :
    ∃ a, G.Adj v a ∧ UpperV G a :=
  match uphill (show ¬Peak G v from fun p ↦ o.2 (t.peak_corner o.1 p z hi)) with
  | ⟨a,e,d⟩ => ⟨a,e,Nat.lt_of_le_of_lt o.1.hi d⟩

theorem Joined.up (j : Joined G v) : ∃ a, G.Adj v a ∧ UpperV G a :=
  match uphill (show ¬Peak G v from fun p ↦ j.1.2 ⟨j.1.1,p,j.2⟩) with
  | ⟨a,e,d⟩ => ⟨a,e,Nat.lt_of_le_of_lt j.1.1.hi d⟩

theorem paired_path (p : Paired G x) (vx : G.Adj v x)
    (vu : Dedge G v u) (uz : G.Adj u z) (hi : 3 ≤ deg G z) (nz : v ≠ z) :
    ∃ y, Five (Step G) y x v u z :=
  match p with
  | ⟨dx,y,xy,dy⟩ =>
    have cu := vu.2.2.hi
    have cv := vu.2.1.hi
    ⟨y,xy.ne.symm,by grind only,by grind only,by grind only,vx.ne.symm,
      by grind only,by grind only,vu.ne,nz,uz.ne,⟨xy.symm,dy.le.trans dx.ge⟩,
      ⟨vx.symm,by omega⟩,vu.inc,⟨uz,vu.2.2.lo.trans hi⟩⟩

theorem Port.strict (p : Port G v) (t : Frame G) (vu : Dedge G v u)
    (uz : G.Adj u z) (hi : UpperV G z) : Strict G z :=
  have dv := vu.2.1.lo
  have du := vu.2.2.lo
  have dz : 4 ≤ deg G z := hi
  match p with
  | ⟨x,vx,px⟩ =>
    match paired_path px vx vu uz (by omega) (by grind only) with
    | ⟨y,five⟩ =>
      fun w zw ↦ Nat.lt_of_not_ge fun dw ↦
        have k := t.sat.extend five ⟨zw,dw⟩
        have dx := px.1
        have dy := five.2.2.2.2.2.2.2.2.2.2.1.mono
        by grind only

theorem Joined.mate (j : Joined G v) (t : Frame G) :
    ∃ u, G.Adj v u ∧ Joined G u :=
  match j.2,j.up,t.high with
  | ⟨x,vx,px⟩,⟨z,_,hz⟩,⟨w,pw,_⟩ =>
    have vz := j.1.1.lo
    have top : 4 ≤ deg G w := Nat.le_trans hz (pw z)
    match (t.force px vx j.1.1.hi pw.peak (by grind only)).2 with
    | ⟨a,b,u,dis,ab,bu,uv,du⟩ =>
      have ou := j.1.far t uv.symm du
      have vu : Dedge G v u := ⟨uv.symm,j.1.1,du⟩
      have low : deg G b ≤ 2 := Nat.le_of_not_gt fun db ↦
        have cb : Cub G b := Nat.le_antisymm (bu.mono.trans du.le) db
        have ob := ou.far t bu.edge.symm cb
        match ob.up t z hz with
        | ⟨d,bd,hb⟩ =>
          match paired_path px vx vu bu.edge.symm db (by grind only [Dist]) with
          | ⟨y,five⟩ =>
            have ext := t.sat.extend five ⟨bd,cb.lo.trans (Nat.le_of_lt hb)⟩
            have dx := px.1
            have dy := five.2.2.2.2.2.2.2.2.2.2.1.mono
            have lim : 4 ≤ deg G d := hb
            by grind only
      have q := t.pair_of_lows ab.edge (ab.mono.trans low) low
      ⟨u,uv.symm,ou,b,bu.edge.symm,q.2,a,ab.edge.symm,q.1⟩

structure Fan (G : SimpleGraph V) (v u x z : V) : Prop where
  vj : Joined G v
  uj : Joined G u
  low : Paired G x
  high : UpperV G z
  vu : G.Adj v u
  vx : G.Adj v x
  vz : G.Adj v z
  stop : Strict G z

theorem Joined.fan (j : Joined G v) (t : Frame G) : ∃ u x z, Fan G v u x z :=
  match j.mate t,j.2,j.up with
  | ⟨u,vu,ju⟩,⟨x,vx,px⟩,⟨z,vz,dz⟩ =>
    ⟨u,x,z,j,ju,px,dz,vu,vx,vz,ju.2.strict t ⟨vu.symm,ju.1.1,j.1.1⟩ vz dz⟩

theorem Fan.all (f : Fan G v u x z) (vw : G.Adj v w) : w=u ∨ w=x ∨ w=z :=
  have a := f.low.1
  have b : deg G u = 3 := f.uj.1.1
  have c : 4 ≤ deg G z := f.high
  f.vj.1.1.cap f.vu f.vx f.vz (by grind only) (by grind only) (by grind only) vw

theorem Fan.cubic (f : Fan G v u x z) (vw : G.Adj v w) (cw : Cub G w) : w=u :=
  have a := f.low.1
  have c : 4 ≤ deg G z := f.high
  have d : deg G w = 3 := cw
  have k := f.all vw
  by grind only

theorem Fan.top (f : Fan G v u x z) (vw : G.Adj v w) (cw : UpperV G w) : w=z :=
  have a := f.low.1
  have b : deg G u = 3 := f.uj.1.1
  have d : 4 ≤ deg G w := cw
  have k := f.all vw
  by grind only

theorem Fan.bottom (f : Fan G v u x z) (vw : G.Adj v w) (cw : deg G w ≤ 2) : w=x :=
  have b : deg G u = 3 := f.uj.1.1
  have c : 4 ≤ deg G z := f.high
  have k := f.all vw
  by grind only

theorem Fan.other (f : Fan G v u x z) (t : Frame G) : ∃ p q, Fan G u v p q :=
  match f.uj.fan t with
  | ⟨_w,p,q,g⟩ =>
    have eq := g.cubic f.vu.symm f.vj.1.1
    ⟨p,q,eq.symm ▸ g⟩

theorem Fan.with_low (f : Fan G v u x z) (t : Frame G) (a : V) (l : deg G a = 1) :
    ∃ p, Fan G u v p z :=
  match f.other t with
  | ⟨p,_q,g⟩ =>
    have eq := t.leaf_unique_peak l g.stop.peak f.stop.peak
    ⟨p,eq ▸ g⟩

theorem Fan.not_leaf (f : Fan G v u x z) (t : Frame G) (l : deg G y = 1) :
    Missing G x y :=
  have dx := f.low.1
  ⟨by grind only, fun h ↦ have hi := (t.leaf_owner l h.symm).2; by omega⟩

end Sat54
