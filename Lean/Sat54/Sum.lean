import Sat54.Lifting
import Mathlib.Combinatorics.SimpleGraph.Sum

open Finset SimpleGraph
open scoped Classical
namespace Sat54
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem deg_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    deg (G ⊕g H) (.inl v) = deg G v :=
  (card_bij (s := nb G v) (t := nb (G ⊕g H) (.inl v)) (fun u _ ↦ .inl u)
    (fun a ha ↦ mem_nb.mpr ((sum_adj_inl).mpr (mem_nb.mp ha)))
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun u hu ↦ match u with
      | .inl a => ⟨a, mem_nb.mpr (sum_adj_inl.mp (mem_nb.mp hu)), rfl⟩
      | .inr _ => by simp at hu)).symm

theorem deg_inr (G : SimpleGraph V) (H : SimpleGraph W) (v : W) :
    deg (G ⊕g H) (.inr v) = deg H v :=
  (card_bij (s := nb H v) (t := nb (G ⊕g H) (.inr v)) (fun u _ ↦ .inr u)
    (fun a ha ↦ mem_nb.mpr (sum_adj_inr.mpr (mem_nb.mp ha)))
    (fun _ _ _ _ h ↦ Sum.inr.inj h)
    (fun u hu ↦ match u with
      | .inr a => ⟨a, mem_nb.mpr (sum_adj_inr.mp (mem_nb.mp hu)), rfl⟩
      | .inl _ => by simp at hu)).symm

theorem left_copy (G : SimpleGraph V) (H : SimpleGraph W) :
    Copy G (G ⊕g H) Sum.inl :=
  ⟨Sum.inl_injective, fun _ _ ↦ sum_adj_inl, deg_inl G H⟩

theorem right_copy (G : SimpleGraph V) (H : SimpleGraph W) :
    Copy H (G ⊕g H) Sum.inr :=
  ⟨Sum.inr_injective, fun _ _ ↦ sum_adj_inr, deg_inr G H⟩

theorem size_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    size (G ⊕g H) = size G + size H :=
  have h := hand (G ⊕g H)
  have hh : 2 * size G + 2 * size H = 2 * size (G ⊕g H) := by
    simpa only [Fintype.sum_sum_type, deg_inl, deg_inr, hand G, hand H] using h
  by omega

theorem free_sum (g : ¬ HasSix (Step G)) (h : ¬ HasSix (Step H)) :
    ¬ HasSix (Step (G ⊕g H)) := by
  rintro ⟨a|a, b|b, c|c, d|d, e|e, f|f, route⟩ <;>
    simp only [Route, Step, SimpleGraph.sum_adj, false_and,
      and_false, deg_inl, deg_inr] at route
  · exact g ⟨a,b,c,d,e,f,by simpa [Route,Dist,Step] using route⟩
  · exact h ⟨a,b,c,d,e,f,by simpa [Route,Dist,Step] using route⟩

theorem cross_sum (g : Brick G) (h : Ready H) (x : V) (y : W) :
    HasSix (Lift (G ⊕g H) (.inl x) (.inr y)) :=
  match g.2 x, h.2 y with
  | Or.inl p, _ => (left_copy G H).crossOld (fun _ ↦ Sum.inl_ne_inr) x p
  | _, Or.inl p => Eq.mpr (congrArg HasSix (lift_swap ..))
      ((right_copy G H).crossOld (fun _ ↦ Sum.inr_ne_inl) y p)
  | Or.inr ⟨dx,tx⟩, Or.inr dy =>
    (left_copy G H).crossTip (fun _ ↦ Sum.inl_ne_inr) x tx
      (by simpa only [deg_inr, dx] using dy)

theorem sum_ready (g : Brick G) (h : Ready H) : Ready (G ⊕g H) :=
  have sat : Saturated (G ⊕g H) :=
    sat_of_lift (free_sum g.1.1 h.1.1) (fun x y ↦
      match x, y with
      | .inl a, .inl b => (left_copy G H).internal a b g.1
      | .inr a, .inr b => (right_copy G H).internal a b h.1
      | .inl a, .inr b => fun _ ↦ cross_sum g h a b
      | .inr a, .inl b => fun _ ↦ Eq.mpr (congrArg HasSix (lift_swap ..)) (cross_sum g h b a))
  ⟨sat, fun x ↦ match x with
    | .inl a => (g.ready.2 a).imp ((left_copy G H).boost a)
        (fun le ↦ le.trans_eq (deg_inl G H a).symm)
    | .inr b => (h.2 b).imp ((right_copy G H).boost b)
        (fun le ↦ le.trans_eq (deg_inr G H b).symm)⟩

def Buildable (n e : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Fintype.card W = n ∧ Ready G ∧ size G = e

theorem Buildable.upper {n e : ℕ} (h : Buildable n e) : Upper n e :=
  match h with
  | ⟨W,i,g,o,r,s⟩ => ⟨W,i,g,o,r.1,s⟩

theorem attach {n e : ℕ} {F : SimpleGraph (Fin 12)} (ok : Brick F) (es : size F = 15)
    (base : Buildable n e) : Buildable (12+n) (15+e) :=
  match base with
  | ⟨W,_i,g,o,r,s⟩ =>
    ⟨Fin 12 ⊕ W, inferInstance, F ⊕g g,
      Fintype.card_sum.trans (congrArg₂ (· + ·) (Fintype.card_fin 12) o),
      sum_ready ok r, (size_sum F g).trans (congrArg₂ (· + ·) es s)⟩

theorem repeat_attach {n e : ℕ} {F : SimpleGraph (Fin 12)} (ok : Brick F) (es : size F = 15)
    (base : Buildable n e) (m : ℕ) : Buildable (12*m+n) (15*m+e) :=
  Nat.rec (motive := fun a ↦ Buildable (12*a+n) (15*a+e)) (by simpa using base)
    (fun a ih ↦ Eq.mp (congrArg₂ Buildable
      (show 12+(12*a+n) = 12*(a+1)+n by omega)
      (show 15+(15*a+e) = 15*(a+1)+e by omega)) (attach ok es ih)) m
end Sat54
