import Sat54.Definitions

open Finset SimpleGraph
open scoped Classical
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y u v : V}

theorem hand (G : SimpleGraph V) : ∑ x, deg G x = 2 * size G :=
  G.sum_degrees_eq_twice_card_edges

theorem deg_eq (G : SimpleGraph V) (v : V) : deg G v = #(nb G v) := rfl

@[simp] theorem mem_nb : u ∈ nb G v ↔ G.Adj v u := SimpleGraph.mem_neighborFinset ..

omit [Fintype V] in
theorem Missing.symm (h : Missing G x y) : Missing G y x :=
  ⟨Ne.symm h.1, fun h' ↦ h.2 h'.symm⟩

omit [Fintype V] in
theorem put_comm (G : SimpleGraph V) (x y : V) : put G x y = put G y x :=
  congrArg (G ⊔ ·) (edge_comm x y)

omit [Fintype V] in
theorem put_adj (h : Missing G x y) (u v : V) :
    (put G x y).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  simp only [put, sup_adj, edge_adj]
  grind [Missing]

theorem nb_put_left (h : Missing G x y) :
    nb (put G x y) x = insert y (nb G x) := by
  ext w
  simp [put_adj h, h.1, or_comm]

theorem deg_put_left (h : Missing G x y) : deg (put G x y) x = deg G x + 1 :=
  congrArg Finset.card (nb_put_left h) |>.trans
    (card_insert_of_notMem (fun hy ↦ h.2 (mem_nb.mp hy)))

theorem deg_put_right (h : Missing G x y) : deg (put G x y) y = deg G y + 1 :=
  (congrArg (fun J ↦ deg J y) (put_comm G x y)).trans (deg_put_left h.symm)

theorem nb_put_other (h : Missing G x y) (ux : u ≠ x) (uy : u ≠ y) :
    nb (put G x y) u = nb G u :=
  Finset.ext (fun w ↦ by simp [put_adj h, ux, uy])

theorem deg_put_other (h : Missing G x y) (ux : u ≠ x) (uy : u ≠ y) :
    deg (put G x y) u = deg G u := congrArg Finset.card (nb_put_other h ux uy)

noncomputable def raised (G : SimpleGraph V) (x y v : V) : ℕ :=
  if v = x ∨ v = y then deg G v + 1 else deg G v

def Lift (G : SimpleGraph V) (x y u v : V) : Prop :=
  (G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ raised G x y u ≤ raised G x y v

theorem deg_put (h : Missing G x y) (u : V) : deg (put G x y) u = raised G x y u :=
  if hu : u = x then Eq.mpr (congrArg (fun v ↦ deg (put G x y) v = raised G x y v) hu) (show deg (put G x y) x = raised G x y x from
    (deg_put_left h).trans (if_pos (Or.inl rfl)).symm)
  else if hv : u = y then Eq.mpr (congrArg (fun v ↦ deg (put G x y) v = raised G x y v) hv) (show deg (put G x y) y = raised G x y y from
    (deg_put_right h).trans (if_pos (Or.inr rfl)).symm)
  else (deg_put_other h hu hv).trans (if_neg (not_or.mpr ⟨hu, hv⟩)).symm

theorem step_put (h : Missing G x y) : Step (put G x y) = Lift G x y :=
  funext fun u ↦ funext fun v ↦ propext
    (and_congr (put_adj h u v) (by rw [deg_put h, deg_put h]))

theorem Saturated.gain (s : Saturated G) (h : Missing G x y) : HasSix (Lift G x y) :=
  Eq.mp (congrArg HasSix (step_put h)) (s.2 x y h)

theorem sat_of_lift (free : ¬ HasSix (Step G))
    (gain : ∀ x y, Missing G x y → HasSix (Lift G x y)) : Saturated G :=
  ⟨free, fun x y h ↦ Eq.mpr (congrArg HasSix (step_put h)) (gain x y h)⟩

end Sat54
