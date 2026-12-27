import Sat54.PortEnd
import Sat54.Last
import Sat54.FiveHigh

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

/-- No graph below the two proposed thresholds satisfies the original saturation predicate. -/
theorem no_competes (s : Saturated G) (p : Competes (Fintype.card V) (size G)) : False :=
  have h : Frame G := ⟨s,small_order p⟩
  if k : num (UpperV G) = 0 then h.noPure k p else
    have up := Nat.pos_of_ne_zero k
    if z : num (Exposed G) = 0 then
      if j : num (Joined G) = 0 then h.noClosed p up j z
      else h.noJoined p up (Nat.pos_of_ne_zero j) z
    else h.noExposed p up (Nat.pos_of_ne_zero z)

theorem lower4 (m : ℕ) (hm : 1 ≤ m) : Lower (12*m+4) (15*m+6) :=
  fun _ n s ↦ Nat.le_of_not_lt fun p ↦ no_competes s (.inl ⟨m,hm,n,p⟩)

theorem lower8 (m : ℕ) : Lower (12*m+8) (15*m+12) :=
  fun _ n s ↦ Nat.le_of_not_lt fun p ↦ no_competes s (.inr ⟨m,n,p⟩)

end Sat54
