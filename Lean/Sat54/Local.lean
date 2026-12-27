import Sat54.Lifting

open Finset SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y u v a b c d e f : V}

def Peak (G : SimpleGraph V) (x : V) : Prop := ∀ y, G.Adj x y → deg G y ≤ deg G x
def Highest (G : SimpleGraph V) (x : V) : Prop := ∀ y, deg G y ≤ deg G x
def Finish (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ a b c d, Dist a b c d x y ∧ Step G a b ∧ Step G b c ∧ Step G c d ∧ Step G d x
def CanEnd (G : SimpleGraph V) (x : V) : Prop := ∃ a b c d, Five (Step G) a b c d x

theorem Highest.peak (h : Highest G x) : Peak G x := fun y _ ↦ h y

theorem Finish.canEnd (h : Finish G x y) : CanEnd G x :=
  match h with
  | ⟨a,b,c,d,⟨ab,ac,ad,ax,_,bc,bd,bx,_,cd,cx,_,dx,_,_⟩,ha,hb,hc,hd⟩ =>
    ⟨a,b,c,d,ab,ac,ad,ax,bc,bd,bx,cd,cx,dx,ha,hb,hc,hd⟩

theorem Step.mono (h : Step G x y) : deg G x ≤ deg G y := h.2

theorem Step.edge (h : Step G x y) : G.Adj x y := h.1

theorem Step.ne (h : Step G x y) : x ≠ y := h.1.ne

theorem Step.symm (h : Step G x y) (eq : deg G x = deg G y) : Step G y x :=
  ⟨h.1.symm, eq.ge⟩

theorem Lift.peaks (h : Lift G x y u v) (hx : Peak G x) (hy : Peak G y) :
    (u ≠ x ∧ u ≠ y ∧ Step G u v) ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x) :=
  have sx : G.Adj x v → deg G v ≤ deg G x := hx v
  have sy : G.Adj y v → deg G v ≤ deg G y := hy v
  have tx : G.Adj u x → deg G u ≤ deg G x := fun t ↦ hx u t.symm
  have ty : G.Adj u y → deg G u ≤ deg G y := fun t ↦ hy u t.symm
  have ne : G.Adj u v → u ≠ v := fun t ↦ t.ne
  by grind only [Lift, raised, Step]

theorem Lift.before (h : Lift G x y a b) (k : Lift G x y b c)
    (hx : Peak G x) (hy : Peak G y) (ac : a ≠ c) : Step G a b :=
  have h₁ := h.peaks hx hy
  have h₂ := k.peaks hx hy
  by grind only

theorem Saturated.peaks (s : Saturated G) (m : Missing G x y) (hx : Peak G x)
    (hy : Peak G y) :
    (Finish G x y ∧ deg G x ≤ deg G y) ∨ (Finish G y x ∧ deg G y ≤ deg G x) :=
  match s.gain m with
  | ⟨a,b,c,d,u,v,t,ab,bc,cd,du,uv⟩ =>
    have p := ab.before bc hx hy t.2.1
    have q := bc.before cd hx hy t.2.2.2.2.2.2.1
    have r := cd.before du hx hy t.2.2.2.2.2.2.2.2.2.2.1
    have o := du.before uv hx hy t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    match uv.peaks hx hy with
    | .inl ⟨_,_,last⟩ => False.elim (s.1 ⟨a,b,c,d,u,v,t,p,q,r,o,last⟩)
    | .inr (.inl ⟨he,hf⟩) =>
      have path : Finish G u v := ⟨a,b,c,d,t,p,q,r,o⟩
      Or.inl ⟨by simpa only [he,hf] using path, by simpa [raised,he,hf] using uv.2⟩
    | .inr (.inr ⟨he,hf⟩) =>
      have path : Finish G u v := ⟨a,b,c,d,t,p,q,r,o⟩
      Or.inr ⟨by simpa only [he,hf] using path, by simpa [raised,he,hf] using uv.2⟩

theorem Saturated.ban (s : Saturated G) (t : Dist a b c d e f)
    (ab : Step G a b) (bc : Step G b c) (cd : Step G c d) (de : Step G d e)
    (ef : Step G e f) : False := s.1 ⟨a,b,c,d,e,f,t,ab,bc,cd,de,ef⟩

theorem Saturated.extend (s : Saturated G) (t : Five (Step G) a b c d e)
    (h : Step G e f) : f = a ∨ f = b ∨ f = c ∨ f = d :=
  match t with
  | ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de,p,q,r,o⟩ =>
    have hf := h.ne
    have no := fun dt ↦ s.ban dt p q r o h
    by grind only [Dist]

theorem adj_pos (h : G.Adj x y) : 1 ≤ deg G x :=
  Finset.card_pos.mpr ⟨y,mem_nb.mpr h⟩

theorem single (h : deg G x ≤ 1) (ha : G.Adj x a) (hb : G.Adj x b) : a = b :=
  Finset.card_le_one.mp (show #(nb G x) ≤ 1 from h) a (mem_nb.mpr ha) b (mem_nb.mpr hb)

theorem two_le (ha : G.Adj x a) (hb : G.Adj x b) (ab : a ≠ b) : 2 ≤ deg G x :=
  Nat.le_of_not_lt fun h ↦ ab (single (Nat.le_of_lt_succ h) ha hb)

theorem two (h : deg G x ≤ 2) (ha : G.Adj x a) (hb : G.Adj x b) (ab : a ≠ b)
    (hc : G.Adj x c) : c = a ∨ c = b :=
  have he : #(nb G x) = 2 := Nat.le_antisymm h (two_le ha hb ab)
  match Finset.card_eq_two.mp he with
  | ⟨u,v,_,eq⟩ =>
    have inside : ∀ z, G.Adj x z → z = u ∨ z = v := fun z hz ↦ by
      simpa only [eq, mem_insert, mem_singleton] using (mem_nb.mpr hz)
    have hu := inside a ha
    have hv := inside b hb
    have hw := inside c hc
    by grind only

theorem three_le (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ deg G x :=
  Nat.le_of_not_lt fun h ↦ (two (Nat.le_of_lt_succ h) ha hb ab hc).elim
    (Ne.symm ac) (Ne.symm bc)

theorem three (h : deg G x ≤ 3) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hd : G.Adj x d) : d = a ∨ d = b ∨ d = c :=
  have he : #(nb G x) = 3 := Nat.le_antisymm h (three_le ha hb hc ab ac bc)
  match card_eq_three.mp he with
  | ⟨u,v,w,_,_,_,eq⟩ =>
    have inside : ∀ z, G.Adj x z → z = u ∨ z = v ∨ z = w := fun z hz ↦ by
      simpa only [eq, mem_insert, mem_singleton] using (mem_nb.mpr hz)
    have hu := inside a ha
    have hv := inside b hb
    have hw := inside c hc
    have ht := inside d hd
    by grind only

theorem other_two (h : deg G x = 2) (_ha : G.Adj x a) :
    ∃ b, G.Adj x b ∧ a ≠ b :=
  have he : #(nb G x) = 2 := h
  match card_eq_two.mp he with
  | ⟨u,v,uv,eq⟩ =>
    have mu : G.Adj x u := mem_nb.mp (by simp [eq])
    have mv : G.Adj x v := mem_nb.mp (by simp [eq])
    if hu : a = u then ⟨v,mv,hu.symm ▸ uv⟩ else ⟨u,mu,hu⟩

theorem peak_two (h : deg G x ≤ 2) (ha : G.Adj x a) (hb : G.Adj x b)
    (ab : a ≠ b) (da : deg G a ≤ 2) (db : deg G b ≤ 2) : Peak G x :=
  fun c hc ↦ have hx := two_le ha hb ab
             have hu := two h ha hb ab hc
             by grind only

theorem Finish.blocks (s : Saturated G) (h : Finish G x y) (low : deg G u ≤ 2)
    (hx : G.Adj u x) (hy : G.Adj u y) (xy : x ≠ y) (le : deg G x ≤ deg G u) : False :=
  match h with
  | ⟨a,b,c,d,dist,ab,bc,cd,dx⟩ =>
    have m : ∀ v, G.Adj u v → v=x ∨ v=y := fun _ ↦ two low hx hy xy
    have f₁ := m b
    have f₂ := m c
    have f₃ := ab.edge
    have f₄ := bc.edge
    have f₅ := bc.edge.symm
    have f₆ := cd.edge.symm
    have f₇ := hx.ne
    have no := fun t ↦ s.ban t ab bc cd dx ⟨hx.symm,le⟩
    by grind only [Dist]

theorem Saturated.no_low_five (s : Saturated G) (p : Five (Step G) a b c d e)
    (lo : deg G e ≤ 2) : False :=
  match p with
  | ⟨_,ac,ad,_,_,bd,_,cd,ce,_,h₁,h₂,h₃,h₄⟩ =>
    have ld := h₄.mono.trans lo
    have lc := h₃.mono.trans ld
    have lb := h₂.mono.trans lc
    have la := h₁.mono.trans lb
    have pb := peak_two lb h₁.edge.symm h₂.edge ac la lc
    have pd := peak_two ld h₃.edge.symm h₄.edge ce lc lo
    have m : Missing G b d :=
      ⟨bd,fun h ↦ (two lb h₁.edge.symm h₂.edge ac h).elim ad.symm cd.symm⟩
    have ec := two_le h₂.edge.symm h₃.edge bd
    (s.peaks m pb pd).elim
      (fun h ↦ h.1.blocks s lc h₂.edge.symm h₃.edge bd (lb.trans ec))
      (fun h ↦ h.1.blocks s lc h₃.edge h₂.edge.symm bd.symm (ld.trans ec))

theorem Saturated.low_meets (s : Saturated G) (l : deg G x ≤ 2) (p : Peak G x)
    (hy : Peak G y) (ne : x ≠ y) : G.Adj x y :=
  have bad : ∀ u v, Finish G u v → deg G u ≤ 2 → False :=
    fun _ _ h l' ↦ match h.canEnd with
      | ⟨_,_,_,_,f'⟩ => s.no_low_five f' l'
  Classical.byContradiction fun h ↦
    (s.peaks ⟨ne,h⟩ p hy).elim (fun a ↦ bad _ _ a.1 l) (fun a ↦ bad _ _ a.1 (a.2.trans l))

end Sat54
