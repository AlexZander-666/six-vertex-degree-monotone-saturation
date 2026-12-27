import Sat54.Cubic

open SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v : V}

structure Run (G : SimpleGraph V) (a b c d : V) : Prop where
  ab : Dedge G a b
  bc : Dedge G b c
  cd : Dedge G c d
  ac : a ≠ c
  ad : a ≠ d
  bd : b ≠ d

theorem Run.rev (r : Run G a b c d) : Run G d c b a :=
  ⟨r.cd.rev,r.bc.rev,r.ab.rev,r.bd.symm,r.ad.symm,r.ac.symm⟩

theorem Cub.peak3 (h : Cub G x) (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (da : deg G a ≤ 3)
    (db : deg G b ≤ 3) (dc : deg G c ≤ 3) : Peak G x :=
  fun v hv ↦
    have t := h.cap xa xb xc ab ac bc hv
    have hi := h.hi
    by grind only

theorem Run.endcap (r : Run G a b c d) (h : Saturated G)
    (xa : G.Adj x a) (dx : deg G x ≤ 2)
    (du : G.Adj d u) (hi : 3 ≤ deg G u) : u=a ∨ u=b ∨ u=c :=
  have k := r.ab.2.1.hi
  have l := r.ab.2.2.hi
  have m := r.bc.2.2.hi
  have n := r.cd.2.2.hi
  have f : Five (Step G) x a b c d :=
    ⟨by grind only,by grind only,by grind only,by grind only,r.ab.ne,r.ac,r.ad,
      r.bc.ne,r.bd,r.cd.ne,⟨xa,dx.trans (by omega)⟩,r.ab.inc,r.bc.inc,r.cd.inc⟩
  have t := h.extend f ⟨du,r.cd.2.2.lo.trans hi⟩
  by grind only

theorem Run.lastPeak (r : Run G a b c d) (h : Saturated G)
    (xa : G.Adj x a) (dx : deg G x ≤ 2) : Peak G d :=
  fun v dv ↦
    have da := r.ab.2.1.lo
    have db := r.ab.2.2.lo
    have dc := r.bc.2.2.lo
    have dd := r.cd.2.2.hi
    if hv : 3 ≤ deg G v then
      have o := r.endcap h xa dx dv hv
      by grind only
    else (Nat.le_of_not_ge hv).trans dd

theorem Run.firstPeak (r : Run G a b c d) (h : Saturated G)
    (xa : G.Adj x a) (dx : deg G x ≤ 2) : Peak G a :=
  match r.cd.2.2.more b c with
  | ⟨u,du,ub,uc⟩ =>
    if hu : 3 ≤ deg G u then
      have o := r.endcap h xa dx du hu
      have eq : u=a := by grind only
      have ad : G.Adj a d := eq ▸ du.symm
      have db := r.ab.2.2.hi
      have dd := r.cd.2.2.hi
      r.ab.2.1.peak3 r.ab.1 ad xa.symm r.bd (by grind only) (by grind only)
        r.ab.2.2.lo r.cd.2.2.lo (by omega)
    else r.rev.lastPeak h du.symm (by omega)

theorem Run.interior (r : Run G a b c d) (h : Frame G) (pd : Peak G d)
    (ub : Step G u b) : u=a ∨ u=c ∨ u=d :=
  if ua : u=a then Or.inl ua else
  if uc : u=c then Or.inr (.inl uc) else
    have pb := r.ab.2.2.peak3 r.ab.1.symm r.bc.1 ub.edge.symm r.ac (Ne.symm ua)
      (Ne.symm uc) r.ab.2.1.lo r.bc.2.2.lo (ub.mono.trans r.ab.2.2.lo)
    have bd := h.fork pb pd r.bc.rev r.cd r.ab.rev r.bd r.ac r.ad
    have t := r.ab.2.2.cap r.ab.1.symm r.bc.1 bd r.ac r.ad r.cd.ne ub.edge.symm
    t

theorem Run.noEnd (r : Run G a b c d) (h : Frame G)
    (pa : Peak G a) (pd : Peak G d) (avoid : ∀ u, G.Adj a u → 3 ≤ deg G u →
      u=d ∨ u=c ∨ u=b) (p : Finish G a d) : False :=
  match p with
  | ⟨i,j,k,l,ds,ij,jk,kl,la⟩ =>
    have hi := h.third ij jk ds.2.1
    have ll := avoid l la.edge.symm (hi.trans kl.mono)
    have kb : l=b → k=a ∨ k=c ∨ k=d := fun eq ↦ r.interior h pd (eq ▸ kl)
    have kc : l=c → k=d ∨ k=b ∨ k=a := fun eq ↦ r.rev.interior h pa (eq ▸ kl)
    have jb : k=b → j=a ∨ j=c ∨ j=d := fun eq ↦ r.interior h pd (eq ▸ jk)
    have jc : k=c → j=d ∨ j=b ∨ j=a := fun eq ↦ r.rev.interior h pa (eq ▸ jk)
    by grind only [Dist]

theorem Run.noLow (r : Run G a b c d) (h : Frame G)
    (xa : G.Adj x a) (dx : deg G x ≤ 2) : False :=
  have pa := r.firstPeak h.sat xa dx
  have pd := r.lastPeak h.sat xa dx
  have nad : ¬G.Adj a d := fun ad ↦
    have path : Run G a d c b :=
      ⟨⟨ad,r.ab.2.1,r.cd.2.2⟩,r.cd.rev,r.bc.rev,r.ac,r.ab.ne,r.bd.symm⟩
    have pb := path.lastPeak h.sat xa dx
    have bd := h.fork pb pd r.bc.rev r.cd r.ab.rev r.bd r.ac r.ad
    have q : Run G a b d c :=
      ⟨r.ab,⟨bd,r.ab.2.2,r.cd.2.2⟩,r.cd.rev,r.ad,r.ac,r.bc.ne⟩
    have pc := q.lastPeak h.sat xa dx
    have ca := h.fork pc pa r.bc r.ab.rev r.cd r.ac.symm r.bd.symm r.ad.symm
    have t := r.ab.2.1.cap r.ab.1 ad ca.symm r.bd r.bc.ne r.cd.ne.symm xa.symm
    have db := r.ab.2.2.hi
    have dc := r.bc.2.2.hi
    have dd := r.cd.2.2.hi
    by grind only
  match r.cd.2.2.more b c with
  | ⟨u,du,ub,uc⟩ =>
    have lu : deg G u ≤ 2 := Nat.le_of_not_gt fun high ↦
      have o := r.endcap h.sat xa dx du high
      have ua : u=a := by grind only
      nad (ua ▸ du.symm)
    match h.sat.peaks ⟨r.ad,nad⟩ pa pd with
    | .inl ⟨p,_⟩ => r.noEnd h pa pd (fun _ ↦ r.rev.endcap h.sat du.symm lu) p
    | .inr ⟨p,_⟩ => r.rev.noEnd h pd pa (fun _ ↦ r.endcap h.sat xa dx) p

end Sat54
