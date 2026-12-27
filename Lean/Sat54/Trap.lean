import Sat54.Low

open SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v : V}

theorem Lift.flip (h : Lift G x y a b) : Lift G y x a b :=
  (congrArg (fun R ↦ R a b) (lift_swap (G := G) x y)).mp h

theorem Lift.ne (h : Lift G x y a b) (m : Missing G x y) : a ≠ b :=
  have n := m.1
  have ns := fun g : G.Adj a b ↦ g.ne
  by grind only [Lift]

theorem Lift.oldAdj (h : Lift G x y a b) (ax : a ≠ x) (ay : a ≠ y) :
    G.Adj a b :=
  by grind only [Lift]

theorem Lift.oldEnd (h : Lift G x y a b) (bx : b ≠ x) (by' : b ≠ y) :
    G.Adj a b :=
  by grind only [Lift]

theorem Lift.toRight (h : Lift G x y a b) (bx : b ≠ x) (by' : b ≠ y) :
    Step G a b :=
  have t := h.oldEnd bx by'
  by grind only [Lift, Step, raised]

theorem Lift.start (h : Lift G x y x a) (ay : a ≠ y) (m : Missing G x y) :
    G.Adj x a ∧ deg G x < deg G a :=
  have ax := (h.ne m).symm
  have t := h.oldEnd ax ay
  by grind only [Lift, raised]

theorem Lift.strict_stop (h : Lift G x y z u) (s : Strict G z)
    (dx : deg G x + 1 < deg G z) (dy : deg G y + 1 < deg G z) : False :=
  have xz : z ≠ x := by grind only
  have yz : z ≠ y := by grind only
  have t := s u (h.oldAdj xz yz)
  by grind only [Lift,raised]

theorem Saturated.hit (s : Saturated G) (p : Route (Lift G x y) a b c d e f) :
    b=x ∨ b=y ∨ c=x ∨ c=y ∨ d=x ∨ d=y ∨ e=x ∨ e=y ∨ f=x ∨ f=y :=
  match p with
  | ⟨t,ab,bc,cd,de,ef⟩ =>
    Classical.byContradiction fun h ↦
      have n : b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y ∧
          e ≠ x ∧ e ≠ y ∧ f ≠ x ∧ f ≠ y := by grind only
      match n with
      | ⟨bx,by',cx,cy,dx,dy,ex,ey,fx,fy⟩ =>
        s.ban t (ab.toRight bx by') (bc.toRight cx cy) (cd.toRight dx dy)
          (de.toRight ex ey) (ef.toRight fx fy)

def Caged (R : V → V → Prop) (x y : V) : Prop :=
  (∀ {a b}, R a b → R b x → b=y) ∧ (∀ {a b}, R x a → R a b → a=y)

omit [Fintype V] in
theorem cage_mid {R : V → V → Prop} (hx : Caged R x y) (hy : Caged R y x)
    (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (bd : b ≠ d) :
    b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y :=
  have p : c=x → b=y := fun h ↦ hx.1 ab (h ▸ bc)
  have q : c=y → b=x := fun h ↦ hy.1 ab (h ▸ bc)
  have r : c=x → d=y := fun h ↦ hx.2 (h ▸ cd) de
  have t : c=y → d=x := fun h ↦ hy.2 (h ▸ cd) de
  have u : b=x → c=y := fun h ↦ hx.2 (h ▸ bc) cd
  have v : b=y → c=x := fun h ↦ hy.2 (h ▸ bc) cd
  have w : d=x → c=y := fun h ↦ hx.1 bc (h ▸ cd)
  have z : d=y → c=x := fun h ↦ hy.1 bc (h ▸ cd)
  by grind only

theorem Saturated.no_cage (s : Saturated G) (m : Missing G x y)
    (hx : Caged (Lift G x y) x y) (hy : Caged (Lift G y x) y x) : False :=
  have hy' : Caged (Lift G x y) y x :=
    Eq.mpr (congrArg (fun R ↦ Caged R y x) (lift_swap ..)) hy
  match s.gain m with
  | ⟨a,b,c,d,e,f,w⟩ =>
    have hit := s.hit w
    match w with
    | ⟨t,ab,bc,cd,de,ef⟩ =>
      have mid₁ := cage_mid hx hy' ab bc cd de t.2.2.2.2.2.2.1
      have mid₂ := cage_mid hx hy' bc cd de ef t.2.2.2.2.2.2.2.2.2.2.1
      have u : f=x → e=y := fun h ↦ hx.1 de (h ▸ ef)
      have v : f=y → e=x := fun h ↦ hy'.1 de (h ▸ ef)
      by grind only

def Ear (G : SimpleGraph V) (x z : V) : Prop :=
  G.Adj x z ∧ (deg G x = 1 ∨ deg G x = 2 ∧ ∃ a, G.Adj x a ∧ deg G a = 2)

theorem Ear.low (h : Ear G x z) : deg G x ≤ 2 :=
  h.2.elim (fun l ↦ l.le.trans (by decide)) fun t ↦ t.1.le

theorem Ear.next (h : Ear G x z) (dz : 4 ≤ deg G z) (xa : G.Adj x a) :
    a = z ∨ (deg G x = 2 ∧ deg G a = 2) :=
  match h with
  | ⟨xz,Or.inl l⟩ => .inl (single l.le xa xz)
  | ⟨xz,Or.inr ⟨l,b,xb,db⟩⟩ =>
    (two l.le xz xb (by grind only) xa).imp_right fun (eq : a=b) ↦ ⟨l,eq.symm ▸ db⟩

theorem Frame.pairSource (t : Frame G) (m : Missing G x y)
    (ba : G.Adj b x) (dx : deg G x = 2) (db : deg G b = 2)
    (ab : Lift G x y a b) : False :=
  have bx := ba.ne
  have by' : b ≠ y := fun eq ↦ m.2 (eq ▸ ba.symm)
  have ba' := (ab.oldEnd bx by').symm
  if ax : a=x then by grind only [Lift, raised]
  else
    have hi := t.pair_owner db dx ba ba' (Ne.symm ax)
    have le := (ab.toRight bx by').mono
    by omega

theorem Frame.ear_cage (t : Frame G) (m : Missing G x y)
    (hx : Ear G x z) (hy : Ear G y z) (s : Strict G z) (dz : 4 ≤ deg G z) :
    Caged (Lift G x y) x y :=
  have ax := hx.low
  have ay := hy.low
  ⟨fun {a b} ab bx ↦
    if e : b=y then e else
      have xb := (bx.oldAdj (bx.ne m) e).symm
      match hx.next dz xb with
      | Or.inl eq => by grind only [Lift, raised]
      | Or.inr ⟨dx,db⟩ => False.elim (t.pairSource m xb.symm dx db ab),
   fun {a b} xa ab ↦
    if e : a=y then e else
      have k := xa.start e m
      have eq := (hx.next dz k.1).resolve_right (by have := k.2; omega)
      have az : Lift G x y z b := eq ▸ ab
      False.elim (az.strict_stop s (by omega) (by omega))⟩

def Paired (G : SimpleGraph V) (x : V) : Prop :=
  deg G x = 2 ∧ ∃ y, G.Adj x y ∧ deg G y = 2

def Port (G : SimpleGraph V) (v : V) : Prop := ∃ x, G.Adj v x ∧ Paired G x

theorem Frame.ears (t : Frame G) (hx : Ear G x z) (hy : Ear G y z)
    (s : Strict G z) (dz : 4 ≤ deg G z) (ne : x ≠ y) : G.Adj x y :=
  Classical.byContradiction fun no ↦
    have m : Missing G x y := ⟨ne,no⟩
    t.sat.no_cage m (t.ear_cage m hx hy s dz) (t.ear_cage m.symm hy hx s dz)

theorem Frame.one_leaf (t : Frame G) (lx : deg G x = 1) (ly : deg G y = 1) : x=y :=
  match t.high with
  | ⟨z,p,_⟩ =>
    have a := t.leaf_meets lx p.peak
    have b := t.leaf_meets ly p.peak
    have r := t.leaf_strict lx a
    have d := t.leaf_four lx p
    Classical.byContradiction fun ne ↦
      have xy := t.ears ⟨a,.inl lx⟩ ⟨b,.inl ly⟩ r d ne
      have eq := single lx.le xy a
      by grind only

theorem Frame.leaf_no_port (t : Frame G) (lx : deg G x = 1) (pz : Highest G z) :
    ¬ Port G z :=
  fun h ↦ match h with
  | ⟨y,zy,py⟩ =>
    have a := t.leaf_meets lx pz.peak
    have r := t.leaf_strict lx a
    have d := t.leaf_four lx pz
    have dy := py.1
    have ne : x ≠ y := by grind only
    have xy := t.ears ⟨a,.inl lx⟩ ⟨zy.symm,.inr py⟩ r d ne
    have eq := single lx.le xy a
    by grind only

theorem Paired.thin (p : Paired G x) : Thin G x :=
  match p with
  | ⟨dx,a,xa,da⟩ => fun u v xu xv ne ↦
    have m := two dx.le xu xv ne xa
    by grind only

theorem Frame.paired_up (t : Frame G) (p : Paired G x) :
    ∃ v, G.Adj x v ∧ 3 ≤ deg G v :=
  match t.lowUp p.1.le with
  | ⟨v,xv,up⟩ => ⟨v,xv,by have := p.1; omega⟩

theorem Paired.only (p : Paired G x) (xu : G.Adj x u) (xv : G.Adj x v)
    (du : 3 ≤ deg G u) (dv : 3 ≤ deg G v) : u=v :=
  Classical.byContradiction fun ne ↦
    have hi := p.thin u v xu xv ne
    have hx := p.1
    by omega

theorem Frame.force (t : Frame G) (p : Paired G x) (vx : G.Adj v x) (dv : 3 ≤ deg G v)
    (peak : Peak G y) (ne : v ≠ y) :
    deg G v = 3 ∧ ∃ a b c, Dist a b c v x y ∧ Step G a b ∧ Step G b c ∧
      G.Adj c v ∧ deg G c = 3 :=
  have dx := p.1
  have dy := t.peak_high peak
  have m : Missing G x y :=
    ⟨by grind only, fun h ↦ ne (p.only vx.symm h dv dy)⟩
  match t.pre_high (t.sat.prefix m peak (by omega) p.thin) with
  | ⟨a,b,c,d,dis,ab,bc,cd,ed,dc,dd,le⟩ =>
    have eq := p.only ed.symm vx.symm dd dv
    have lim := cd.mono
    ⟨by grind only, a,b,c,eq ▸ dis,ab,bc,eq ▸ cd.edge,by omega⟩

theorem Frame.port_unique (t : Frame G) (port : Port G z) (dz : 4 ≤ deg G z)
    (peak : Peak G y) : y = z :=
  match port with
  | ⟨x,zx,p⟩ => Classical.byContradiction fun ne ↦
    have eq := (t.force p zx (by omega) peak (Ne.symm ne)).1
    by omega

end Sat54
