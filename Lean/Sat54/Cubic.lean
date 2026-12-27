import Sat54.Trap

open Finset SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v : V}

def Cub (G : SimpleGraph V) (v : V) : Prop := deg G v = 3

def Dedge (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ Cub G a ∧ Cub G b

theorem Cub.hi (d : Cub G v) : 3 ≤ deg G v := Nat.le_of_eq (Eq.symm d)
theorem Cub.lo (d : Cub G v) : deg G v ≤ 3 := Nat.le_of_eq d
theorem Dedge.inc (h : Dedge G a b) : Step G a b := ⟨h.1,h.2.1.lo.trans h.2.2.hi⟩
theorem Dedge.rev (h : Dedge G a b) : Dedge G b a := ⟨h.1.symm,h.2.2,h.2.1⟩
theorem Dedge.ne (h : Dedge G a b) : a ≠ b := h.1.ne

theorem Cub.more (h : Cub G x) (a b : V) :
    ∃ c, G.Adj x c ∧ c ≠ a ∧ c ≠ b :=
  Classical.byContradiction fun bad ↦
    have sub : nb G x ⊆ ({a,b} : Finset V) := fun c hx ↦
      have hc := mem_nb.mp hx
      have no : ¬ (c ≠ a ∧ c ≠ b) := fun k ↦ bad ⟨c,hc,k⟩
      mem_insert.mpr (if e : c=a then .inl e else .inr
        (mem_singleton.mpr (Classical.byContradiction fun k ↦ no ⟨e,k⟩)))
    have u := (card_le_card sub).trans (card_insert_le a {b})
    have v := card_singleton b
    have w : #(nb G x) = 3 := h
    by omega

theorem Cub.cap (h : Cub G x) (ha : G.Adj x a) (hb : G.Adj x b)
    (hc : G.Adj x c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {d : V} (hd : G.Adj x d) : d=a ∨ d=b ∨ d=c :=
  three h.lo ha hb hc ab ac bc hd

theorem Saturated.fifth (s : Saturated G)
    (p : Five (Dedge G) a b c d e) (ex : G.Adj e x) : x=a ∨ x=b ∨ x=c ∨ x=d :=
  match p with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩ =>
    have ne := ex.ne
    have lim := hd.2.2
    have left : deg G x ≤ 3 → Dist x e d c b a → False := fun small t ↦
      s.ban t ⟨ex.symm,small.trans lim.hi⟩ hd.rev.inc hc.rev.inc hb.rev.inc ha.rev.inc
    have right : 3 ≤ deg G x → Dist a b c d e x → False := fun big t ↦
      s.ban t ha.inc hb.inc hc.inc hd.inc ⟨ex,lim.lo.trans big⟩
    by grind only [Dist]

omit [Fintype V] in
theorem Five.back {R : V → V → Prop} (p : Five R a b c d e)
    (r : ∀ {u v}, R u v → R v u) : Five R e d c b a :=
  match p with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,h,i,j,k⟩ =>
    ⟨de.symm,ce.symm,be.symm,ae.symm,cd.symm,bd.symm,ad.symm,bc.symm,ac.symm,ab.symm,
     r k,r j,r i,r h⟩

theorem Saturated.close5 (s : Saturated G)
    (p : Five (Dedge G) a b c d e) : G.Adj a e :=
  match p with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩ =>
    have first : Five (Dedge G) a b c d e :=
      ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩
    have last := first.back Dedge.rev
    Classical.byContradiction fun no ↦
      have front := ha.2.1
      have rear := hd.2.2
      have allA : ∀ u, G.Adj a u → u=b ∨ u=c ∨ u=d := fun u au ↦
        have choice := s.fifth last au
        by grind only
      have allE : ∀ u, G.Adj e u → u=b ∨ u=c ∨ u=d := fun u eu ↦
        have choice := s.fifth first eu
        have nope := fun eq : u=a ↦ no (eq ▸ eu.symm)
        by grind only
      match front.more b d, rear.more b d with
      | ⟨u,au,ub,ud⟩,⟨v,ev,vb,vd⟩ =>
        have eq : u=c := have t := allA u au; by grind only
        have eq' : v=c := have t := allE v ev; by grind only
        have t := hb.2.2.cap hb.1.symm hc.1 (show G.Adj c a from eq ▸ au.symm)
          bd ab.symm ad.symm (show G.Adj c e from eq' ▸ ev.symm)
        by grind only

theorem Saturated.chord5 (s : Saturated G)
    (p : Five (Dedge G) a b c d e) (ch : G.Adj a c) : False :=
  have ae' := s.close5 p
  match p with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩ =>
    have bd' := s.close5 (show Five (Dedge G) b c a e d from
      ⟨bc,ab.symm,be,bd,ac.symm,ce,cd,ae,ad,de.symm,hb,
       ⟨ch.symm,hb.2.2,ha.2.1⟩,⟨ae',ha.2.1,hd.2.2⟩,hd.rev⟩)
    have noB : ¬ G.Adj e b := fun eb ↦
      have t := hb.2.1.cap ha.1.symm hb.1 bd' ac ad cd eb.symm
      by grind only
    have noC : ¬ G.Adj e c := fun ec ↦
      have t := hc.2.1.cap ch.symm hb.1.symm hc.1 ab ad bd ec.symm
      by grind only
    match hd.2.2.more a d with
    | ⟨u,eu,ua,ud⟩ =>
      have t := s.fifth (show Five (Dedge G) a b c d e from
        ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩) eu
      by grind only

theorem Saturated.no5D (s : Saturated G) (p : Five (Dedge G) a b c d e) : False :=
  have q := p.back Dedge.rev
  have n₁ := s.chord5 p
  have h := p.2.2.2.2.2.2.2.2.2.2.1.2.1
  have he := s.close5 p
  match h.more b e with
  | ⟨u,au,ub,ue⟩ =>
    have t := s.fifth q au
    have ne : ¬ G.Adj a d := fun ad ↦
      match p with
      | ⟨ab,ac,adn,ae,bc,bd,be,cd,ce,de,ha,hb,hc,hd⟩ =>
        s.chord5 (show Five (Dedge G) a e d c b from
          ⟨ae,adn,ac,ab,de.symm,ce.symm,be.symm,cd.symm,bd.symm,bc.symm,
           ⟨he,ha.2.1,hd.2.2⟩,hd.rev,hc.rev,hb.rev⟩) ad
    by grind only

theorem Saturated.first_low (s : Saturated G) (p : Five (Step G) a b c d e)
    (he : Cub G e) : deg G a ≤ 2 :=
  Nat.le_of_not_gt fun hi ↦
    match p with
    | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,h,i,j,k⟩ =>
      have p₁ := h.mono
      have p₂ := i.mono
      have p₃ := j.mono
      have p₄ := k.mono
      have lo := he.lo
      have ka : Cub G a := show deg G a = 3 by omega
      have kb : Cub G b := show deg G b = 3 by omega
      have kc : Cub G c := show deg G c = 3 by omega
      have kd : Cub G d := show deg G d = 3 by omega
      s.no5D (show Five (Dedge G) a b c d e from
        ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,⟨h.edge,ka,kb⟩,⟨i.edge,kb,kc⟩,⟨j.edge,kc,kd⟩,
         ⟨k.edge,kd,he⟩⟩)

theorem Saturated.fork_tail (s : Saturated G) (p : Finish G x y)
    (zx : Dedge G z x) (zy : Dedge G z y) :
    ∃ a b c, Dist a b c z x y ∧ Step G a b ∧ Step G b c ∧ Step G c z :=
  match p with
  | ⟨a,b,c,d,ds,ab,bc,cd,dx⟩ =>
    have five : Five (Step G) a b c d x := by grind only [Dist,Five]
    have k := s.extend five zx.rev.inc
    have low := s.first_low five zx.2.2
    have hz := zx.2.1.hi
    have nx := zx.1
    have ny := zy.1
    have atB : z ≠ b := fun he ↦
      have za : G.Adj z a := he.symm ▸ ab.edge.symm
      have zc : G.Adj z c := he.symm ▸ bc.edge
      have bad := zx.2.1.cap za zc nx (by grind only [Dist]) (by grind only [Dist])
        (by grind only [Dist]) ny
      by grind only [Dist]
    have atC : z ≠ c := fun he ↦
      have zb : G.Adj z b := he.symm ▸ bc.edge.symm
      have zd : G.Adj z d := he.symm ▸ cd.edge
      have bad := zx.2.1.cap zb zd nx (by grind only [Dist]) (by grind only [Dist])
        (by grind only [Dist]) ny
      by grind only [Dist]
    have eq : d=z := by grind only
    ⟨a,b,c,eq ▸ ds,ab,bc,eq ▸ cd⟩

theorem Frame.fork_block (h : Frame G) (p : Finish G x y) (zx : Dedge G z x)
    (zy : Dedge G z y) (xu : Dedge G x u) (uz : u ≠ z) (uy : u ≠ y) : False :=
  match h.sat.fork_tail p zx zy with
  | ⟨a,b,c,ds,ab,bc,cz⟩ =>
    have px := zx.inc
    have five : Five (Step G) a b c z x := by grind only [Dist,Five]
    have la := h.sat.first_low five zx.2.2
    have hu := xu.2.2.hi
    have k := h.sat.extend five xu.inc
    have hc : Cub G c := Nat.le_antisymm (cz.mono.trans zx.2.1.lo) (h.third ab bc ds.2.1)
    have notc : u ≠ c := fun eq ↦
      have cx : Step G c x := eq ▸ xu.rev.inc
      h.sat.ban (show Dist a b c x z y by grind only [Dist]) ab bc cx zx.rev.inc zy.inc
    have eq : u=b := by grind only
    have hb : Cub G b := eq ▸ xu.2.2
    have bx : Dedge G b x := eq ▸ xu.rev
    have cb : Dedge G c b := ⟨bc.edge.symm,hc,hb⟩
    h.sat.no5D (show Five (Dedge G) c b x z y by grind only [Dist,Five,Dedge.rev])

theorem Frame.fork (h : Frame G) (px : Peak G x) (py : Peak G y)
    (zx : Dedge G z x) (zy : Dedge G z y) (xu : Dedge G x u)
    (xy : x ≠ y) (uz : u ≠ z) (uy : u ≠ y) : G.Adj x y :=
  Classical.byContradiction fun nh ↦
    match h.sat.peaks ⟨xy,nh⟩ px py with
    | Or.inl ⟨p,_⟩ => h.fork_block p zx zy xu uz uy
    | Or.inr ⟨p,_⟩ =>
      match h.sat.fork_tail p zy zx with
      | ⟨a,b,c,d,ab,bc,cz⟩ =>
        have p' : Finish G x y :=
          ⟨a,b,c,z,by grind only [Dist],ab,bc,cz,zx.inc⟩
        h.fork_block p' zx zy xu uz uy
end Sat54
