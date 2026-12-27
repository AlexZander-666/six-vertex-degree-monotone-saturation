import Sat54.Lower
import Sat54.Upper
import Sat54.Equivalence

namespace Sat54

theorem exact4 (m : ℕ) (hm : 1 ≤ m) : Exact (12*m+4) (15*m+6) :=
  ⟨lower4 m hm,upper4 m⟩

theorem exact8 (m : ℕ) : Exact (12*m+8) (15*m+12) :=
  ⟨lower8 m,upper8 m⟩

/-- Problem 54, with the first family starting at 16 and the second at 8. -/
theorem main : Target := ⟨exact4,exact8⟩

end Sat54

theorem Original54.solution : Original54.question := Original54.equivalent.mpr Sat54.main
