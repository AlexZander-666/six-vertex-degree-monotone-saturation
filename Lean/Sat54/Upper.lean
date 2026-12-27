import Sat54.Bricks

namespace Sat54
open Finset

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem K_ready : Ready K.graph :=
  ⟨K_sat, fun x ↦ Or.inr (Nat.le_of_eq (K.degree K_sound x).symm)⟩

theorem J_ready : Ready J.graph :=
  have check : ∀ x, 3 ≤ J.label x ∨ Seek (J.one x) := by decide +kernel
  ⟨J_sat, fun x ↦ ((check x).elim
    (fun le ↦ Or.inr (le.trans_eq (J.degree J_sound x).symm))
    (fun s ↦ Or.inl (J.old J_sound x s)))⟩

theorem F_brick : Brick F.graph :=
  have check : ∀ x, F.label x = 3 ∧ F.TipTest x ∨ Seek (F.one x) := by decide +kernel
  ⟨F_sat, fun x ↦ ((check x).elim
    (fun t ↦ Or.inr ⟨(F.degree F_sound x).trans t.1, F.tip F_sound x t.2⟩)
    (fun s ↦ Or.inl (F.old F_sound x s)))⟩

theorem upper4 (m : ℕ) : Upper (12*m+4) (15*m+6) :=
  (repeat_attach F_brick F_size
    (show Buildable 4 6 from ⟨Fin 4, inferInstance, K.graph, Fintype.card_fin _, K_ready, K_size⟩)
    m).upper

theorem upper8 (m : ℕ) : Upper (12*m+8) (15*m+12) :=
  (repeat_attach F_brick F_size
    (show Buildable 8 12 from ⟨Fin 8, inferInstance, J.graph, Fintype.card_fin _, J_ready, J_size⟩)
    m).upper

end Sat54
