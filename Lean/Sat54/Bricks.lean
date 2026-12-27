import Sat54.Finite
import Sat54.Sum

namespace Sat54
open Finset

def K : Block 4 := ⟨(fun v ↦ [14,13,11,7][v.val]!), fun _ ↦ 3⟩
def J : Block 8 := ⟨(fun v ↦ [30,101,11,133,97,146,18,40][v.val]!), (fun v ↦ [4,4,3,3,3,3,2,2][v.val]!)⟩
def F : Block 12 :=
  ⟨(fun v ↦ [70,261,1027,176,552,2072,129,72,514,272,2052,1056][v.val]!),
    fun v ↦ if v.val < 6 then 3 else 2⟩

set_option maxHeartbeats 1000000 in
theorem K_sound : K.Sound := by decide +kernel

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem J_sound : J.Sound := by decide +kernel
theorem F_sound : F.Sound := by decide +kernel
theorem K_size : size K.graph = 6 := K.size_ok K_sound _ (by decide +kernel)
theorem J_size : size J.graph = 12 := J.size_ok J_sound _ (by decide +kernel)
theorem F_size : size F.graph = 15 := F.size_ok F_sound _ (by decide +kernel)
theorem K_sat : Saturated K.graph := K.saturated K_sound (by decide +kernel)

theorem J_sat : Saturated J.graph := J.saturated J_sound (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem F_sat : Saturated F.graph := F.saturated F_sound (by decide +kernel)

end Sat54
