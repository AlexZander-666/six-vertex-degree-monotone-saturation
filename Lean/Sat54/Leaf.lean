import Sat54.Ports

open SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V}

theorem Frame.no_leaf_in (t : Frame G) (p : Paired G x) (l : deg G y = 1)
    (r : Lift G x y a b) : b ≠ y :=
  have dx := p.1
  have dy : ∀ b, G.Adj y b → 4 ≤ deg G b := fun _ h ↦ (t.leaf_owner l h).2
  have k : G.Adj a y → 4 ≤ deg G a := fun e ↦ dy a e.symm
  have ne : x ≠ y := by grind only
  by grind only [Lift,raised]

namespace Fan
variable (f₁ : Fan G v u x z) (t : Frame G) (l : deg G y = 1)
include f₁ t l

theorem in2 (ab : Lift G x y a b) (bx : Lift G x y b x) : b=v :=
  have m := f₁.not_leaf t l
  have by' := t.no_leaf_in f₁.low l ab
  have adj := bx.oldAdj (bx.ne m) by'
  have low := f₁.low.1
  have high := f₁.vj.1.1.hi
  if e : 3 ≤ deg G b then f₁.low.only adj.symm f₁.vx.symm e high
  else
    have db := (t.pair_of_lows adj (by omega) low.le).1
    False.elim (t.pairSource m adj low db ab)

theorem out1 (xa : Lift G x y x a) : a=v :=
  have hy := t.no_leaf_in f₁.low l xa
  have k := xa.start hy (f₁.not_leaf t l)
  have da := k.2
  have dx := f₁.low.1
  f₁.low.only k.1 f₁.vx.symm (by omega) f₁.vj.1.1.hi

omit t in
theorem stop' (za : Lift G x y z a) : False :=
  have dx := f₁.low.1
  have dz : 4 ≤ deg G z := f₁.high
  za.strict_stop f₁.stop (by omega) (by omega)

theorem out4 (xa : Lift G x y x a) (ab : Lift G x y a b)
    (bc : Lift G x y b c) (cd : Lift G x y c d)
    (xb : x ≠ b) (xc : x ≠ c) (ac : a ≠ c) : False :=
  have av := f₁.out1 t l xa
  have sb := ab.toRight xb.symm (t.no_leaf_in f₁.low l ab)
  have sc := bc.toRight xc.symm (t.no_leaf_in f₁.low l bc)
  have ns : b ≠ z := fun eq ↦ f₁.stop' l (eq ▸ bc)
  have vb : G.Adj v b := av ▸ sb.edge
  have bu : b=u := have k := f₁.all vb; by grind only
  match f₁.with_low t y l with
  | ⟨p,f₂⟩ =>
    have hv := f₁.vj.1.1.hi
    have va : 3 ≤ deg G a := av.symm ▸ hv
    have dc := (va.trans sb.mono).trans sc.mono
    have uc : G.Adj u c := bu ▸ sc.edge
    have lo := f₂.low.1
    have cz : c=z := have k := f₂.all uc; by grind only
    f₁.stop' l (cz ▸ cd)

theorem noMid (ab : Lift G x y a b) (bc : Lift G x y b c) (cd : Lift G x y c d)
    (bd : b ≠ d) : c ≠ x :=
  fun eq ↦ bd ((f₁.in2 t l ab (eq ▸ bc)).trans (f₁.out1 t l (eq ▸ cd)).symm)

theorem noEnd (ds : Dist a b c d e x)
    (ab : Lift G x y a b) (bc : Lift G x y b c) (cd : Lift G x y c d)
    (de : Lift G x y d e) (ex : Lift G x y e x) : False :=
  have ev := f₁.in2 t l de ex
  have p := ab.toRight (by grind only [Dist]) (t.no_leaf_in f₁.low l ab)
  have q := bc.toRight (by grind only [Dist]) (t.no_leaf_in f₁.low l bc)
  have r := cd.toRight (by grind only [Dist]) (t.no_leaf_in f₁.low l cd)
  have s := de.toRight (by grind only [Dist]) (t.no_leaf_in f₁.low l de)
  have hi := t.third p q ds.2.1
  have ce := r.mono.trans s.mono
  have lim := f₁.vj.1.1.lo
  have dv : G.Adj v d := ev ▸ s.edge.symm
  have du : d=u := f₁.cubic dv (show deg G d = 3 by
    have := r.mono; have := s.mono; grind only)
  match f₁.with_low t y l with
  | ⟨p',f₂⟩ =>
    have uc : G.Adj u c := du ▸ r.edge.symm
    have cv : c=v := f₂.cubic uc (show deg G c = 3 by grind only)
    by grind only [Dist]

theorem impossible : False :=
  match t.sat.gain (f₁.not_leaf t l) with
  | ⟨a,b,c,d,e,f,r⟩ =>
    have hit := t.sat.hit r
    match r with
    | ⟨ds,ab,bc,cd,de,ef⟩ =>
      have yb := t.no_leaf_in f₁.low l ab
      have yc := t.no_leaf_in f₁.low l bc
      have yd := t.no_leaf_in f₁.low l cd
      have ye := t.no_leaf_in f₁.low l de
      have yf := t.no_leaf_in f₁.low l ef
      have xb : b ≠ x := fun eq ↦ f₁.out4 t l (eq ▸ bc) cd de ef (by grind only [Dist])
        (by grind only [Dist]) (by grind only [Dist])
      have xc := f₁.noMid t l ab bc cd (by grind only [Dist])
      have xd := f₁.noMid t l bc cd de (by grind only [Dist])
      have xe := f₁.noMid t l cd de ef (by grind only [Dist])
      have eq : f=x := by grind only
      f₁.noEnd t l (eq ▸ ds) ab bc cd de (eq ▸ ef)

end Fan

theorem Frame.leaf_no_joined (t : Frame G) (l : deg G y = 1) (j : Joined G v) : False :=
  match j.fan t with
  | ⟨_,_,_,f⟩ => f.impossible t l

theorem Frame.leaf_no_upperPort (t : Frame G) (l : deg G y = 1)
    (big : UpperV G x) (p : Port G x) : False :=
  match t.high with
  | ⟨_z,hz,_⟩ =>
    have eq := t.port_unique p big hz.peak
    t.leaf_no_port l hz (eq.symm ▸ p)

theorem Frame.leaf_no_corner (t : Frame G) (l : deg G y = 1)
    (c : Corner G x) : False :=
  match t.high with
  | ⟨z,hz,_⟩ =>
    have eq := t.leaf_unique_peak l c.2.1 hz.peak
    have dz := t.leaf_four l hz
    have dx := c.1.lo
    by grind only

end Sat54
