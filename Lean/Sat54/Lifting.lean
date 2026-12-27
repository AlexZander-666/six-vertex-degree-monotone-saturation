import Sat54.Update

open Finset SimpleGraph
open scoped Classical
namespace Sat54

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def Boost (G : SimpleGraph V) (x u v : V) : Prop :=
  G.Adj u v ∧ raised G x x u ≤ raised G x x v

def Five (R : V → V → Prop) (a b c d e : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
  R a b ∧ R b c ∧ R c d ∧ R d e

def Tip (G : SimpleGraph V) (x : V) : Prop := ∃ a b c d, Five (Boost G x) a b c d x

def Ready (G : SimpleGraph V) : Prop :=
  Saturated G ∧ ∀ x, HasSix (Boost G x) ∨ 3 ≤ deg G x

def Brick (G : SimpleGraph V) : Prop :=
  Saturated G ∧ ∀ x, HasSix (Boost G x) ∨ (deg G x = 3 ∧ Tip G x)

theorem Brick.ready (b : Brick G) : Ready G :=
  ⟨b.1, fun x ↦ (b.2 x).imp_right fun h ↦ Nat.le_of_eq h.1.symm⟩

structure Copy (G : SimpleGraph V) (H : SimpleGraph W) (i : V → W) : Prop where
  inj : Function.Injective i
  adj : ∀ a b, H.Adj (i a) (i b) ↔ G.Adj a b
  degree : ∀ a, deg H (i a) = deg G a

omit [Fintype V] [Fintype W] in
theorem Dist.map {i : V → W} (hi : Function.Injective i) {a b c d e f : V}
    (h : Dist a b c d e f) : Dist (i a) (i b) (i c) (i d) (i e) (i f) := by
  simpa only [Dist, hi.ne_iff] using h

omit [Fintype V] [Fintype W] in
theorem HasSix.map {R : V → V → Prop} {S : W → W → Prop} {i : V → W}
    (h : HasSix R) (hi : Function.Injective i) (hs : ∀ u v, R u v → S (i u) (i v)) :
    HasSix S :=
  match h with
  | ⟨a,b,c,d,e,f,t,ab,bc,cd,de,ef⟩ =>
    ⟨i a, i b, i c, i d, i e, i f, t.map hi, hs _ _ ab, hs _ _ bc, hs _ _ cd,
      hs _ _ de, hs _ _ ef⟩

namespace Copy
variable {i : V → W} (p : Copy G H i)
include p

theorem boost (x : V) (s : HasSix (Boost G x)) : HasSix (Boost H (i x)) :=
  s.map p.inj (fun u v h ↦ by simpa only [Boost, raised, p.adj, p.degree, p.inj.eq_iff] using h)

theorem internal (x y : V) (s : Saturated G) (m : Missing H (i x) (i y)) :
    HasSix (Lift H (i x) (i y)) :=
  have h : Missing G x y :=
    ⟨fun he ↦ m.1 (congrArg i he), fun ha ↦ m.2 ((p.adj _ _).mpr ha)⟩
  (s.gain h).map p.inj (fun u v t ↦ by
    simpa only [Lift, raised, p.adj, p.degree, p.inj.eq_iff] using t)

theorem crossStep {y : W} (out : ∀ u, i u ≠ y) (x u v : V) (h : Boost G x u v) :
    Lift H (i x) y (i u) (i v) :=
  ⟨Or.inl ((p.adj _ _).mpr h.1), by
    simpa only [raised, out, p.degree, p.inj.eq_iff, or_false, or_self] using h.2⟩

theorem crossOld {y : W} (out : ∀ u, i u ≠ y) (x : V) (h : HasSix (Boost G x)) :
    HasSix (Lift H (i x) y) :=
  h.map p.inj (p.crossStep out x)

theorem crossTip {y : W} (out : ∀ u, i u ≠ y) (x : V)
    (h : Tip G x) (le : deg G x ≤ deg H y) : HasSix (Lift H (i x) y) :=
  match h with
  | ⟨a,b,c,d,ab,ac,ad,ax,bc,bd,bx,cd,cx,dx,s₁,s₂,s₃,s₄⟩ =>
    have ds : Dist (i a) (i b) (i c) (i d) (i x) y :=
      ⟨p.inj.ne ab, p.inj.ne ac, p.inj.ne ad, p.inj.ne ax, out a,
       p.inj.ne bc, p.inj.ne bd, p.inj.ne bx, out b, p.inj.ne cd, p.inj.ne cx,
       out c, p.inj.ne dx, out d, out x⟩
    have last : Lift H (i x) y (i x) y :=
      ⟨Or.inr (Or.inl ⟨rfl,rfl⟩), by simpa [raised,p.degree] using le⟩
    ⟨i a,i b,i c,i d,i x,y,ds,
      p.crossStep out x _ _ s₁, p.crossStep out x _ _ s₂,
      p.crossStep out x _ _ s₃, p.crossStep out x _ _ s₄, last⟩

end Copy

theorem lift_swap (x y : V) : Lift G x y = Lift G y x :=
  funext fun u ↦ funext fun v ↦ propext (by simp [Lift, raised, or_comm])

end Sat54
