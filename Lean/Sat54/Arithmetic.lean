/-! Arithmetic reduction with no cutoff on the number of triangular components. -/
namespace Sat54

def Competes (n e : Nat) : Prop :=
  (∃ m : Nat, 1 ≤ m ∧ n = 12*m+4 ∧ e < 15*m+6) ∨
  (∃ m : Nat, n = 12*m+8 ∧ e < 15*m+12)

theorem competes_cases {n e : Nat} (small : Competes n e) (bound : 5*n ≤ 4*e+3) :
    (4*e = 5*n ∧ (n % 12 = 4 ∨ n % 12 = 8)) ∨
      (4*e = 5*n+4 ∧ n % 12 = 8) := by
  rcases small with ⟨m, _, _, _⟩ | ⟨m, _, _⟩ <;> omega

theorem small_order {n e : Nat} (small : Competes n e) : 8 ≤ n := by
  rcases small with ⟨m, _, _, _⟩ | ⟨m, _, _⟩ <;> omega

/-- With no upward vertices, the nonstandard cubic vertices form a clique.
Every ordinary corner has one paired low, every other low is a singleton. -/
theorem pure_count {n e q r a : Nat} (small : Competes n e)
    (order : n = 6*q + r + a) (degree : 2*e = 2*n + 3*q + r)
    (pairs : 3*q % 2 = 0) (clique : (r=0 ∧ a=0) ∨ (r=1 ∧ 2*a=3) ∨
      (r=2 ∧ 2*a=4) ∨ (r=3 ∧ 2*a=3) ∨ (r=4 ∧ a=0)) :
    r = 2 ∧ a = 2 := by
  rcases small with ⟨m, _, _, _⟩ | ⟨m, _, _⟩ <;> omega

/-- All terms except the two exceptional counts are nonnegative. -/
structure Census (n e q k X j y g f L z l : Nat) : Prop where
  nonempty : 1 ≤ k
  leaf : l ≤ 1
  exposed : z ≤ 2
  incompatible : z = 0 ∨ l = 0
  singlePeak : l + z > 0 → q = 0 ∧ (k = 1 ∨ (1 ≤ f ∧ 1 ≤ X))
  hand : 2*e + l = 2*n + 3*q + 2*j + y + 2*k + X
  star : 8*e + z + 5*l = 10*n + 2*k + 3*X + 2*f + 2*j + y + 2*L + 2*g
  slots : 2*j + y + L + 2*f + z + l ≤ 4*k + X
  oneU : k = 1 → f = 0 ∧ L = 0
  noY : y = 0 → L = 0
  yEdge : g > 0 → 2 ≤ y
  paired : (3*q + 2*j + z) % 2 = 0

namespace Census
variable {n e q k X j y g f L z l : Nat}
variable (h : Census n e q k X j y g f L z l) (s : Competes n e)
include h s

theorem range :
    (4*e = 5*n ∧ (n % 12 = 4 ∨ n % 12 = 8)) ∨
      (4*e = 5*n+4 ∧ n % 12 = 8) :=
  competes_cases s (by have := h.star; have := h.incompatible; have := h.nonempty;
                       have := h.exposed; have := h.leaf; omega)

omit s in
theorem balance :
    16*n + 4*(X + f + g + L) = 6*q + 12*e + 2*z + 8*l :=
  let hb := h.hand
  let hd := h.star
  by omega

theorem exceptional (he : 0 < l + z) : n = 8 ∧ q = 0 :=
  have hr := h.range s
  have hn := small_order s
  have hp := h.singlePeak he
  have ha := h.balance
  have hz := h.exposed
  have hl := h.leaf
  have hi := h.incompatible
  have hs := h.slots
  have hh := h.hand
  by omega

theorem ordinary (hl : l = 0) (hz : z = 0) :
    n = 6*q+8 ∧ 4*e=5*n+4 ∧ 2*j+y+2*k+X = 6 ∧ X+f+g+L=1 :=
  have hr := h.range s
  have ha := h.balance
  have hh := h.hand
  have hk := h.nonempty
  by omega

theorem ports (hl : l = 0) (hz : z = 0) (hj : 1 ≤ j) :
    (k = 2 ∧ X = 0 ∧ j = 1 ∧ y = 0 ∧ f = 1) ∨
    (k = 1 ∧ X = 0 ∧ j = 1 ∧ y = 2 ∧ g = 1 ∧ L = 0) ∨
    (k = 1 ∧ X = 1 ∧ j = 1 ∧ y = 1 ∧ g = 0 ∧ L = 0) :=
  have ho := h.ordinary s hl hz
  have hk := h.nonempty
  have hu := h.oneU
  have hy := h.noY
  have hg := h.yEdge
  by omega

theorem at_peak (hp : 0 < z) :
    n = 8 ∧ q = 0 ∧ z = 2 ∧ l = 0 ∧
    ((k = 1 ∧ X ≥ 1 ∧ 2 ≤ 2*j+y) ∨ (k = 2 ∧ j = 0 ∧ y = 1)) :=
  have he : 0 < l + z := Nat.add_pos_right _ hp
  have hn := h.exceptional s he
  have ht := h.singlePeak he
  have hr := h.range s
  have ha := h.balance
  have hh := h.hand
  have hk := h.nonempty
  have hi := h.incompatible
  have hz := h.exposed
  have hs := h.slots
  have hm := h.paired
  by omega

theorem closed (hj : j = 0) (hz : z = 0) :
    n = 6*q+8 ∧ 2*e ≤ 15*q+22 ∧
      (k+y ≤ 4 ∨ (k = 1 ∧ y = 4 ∧ g ≤ 2)) :=
  have hc : n = 6*q+8 :=
    if hl : l = 0 then (h.ordinary s hl hz).1
    else have hx := h.exceptional s (by omega); by omega
  have he : 2*e ≤ 15*q+22 := have hr := h.range s; by omega
  have hk := h.nonempty
  have hh : 2*k+y+X ≤ 6+l := have hh := h.hand; by omega
  have hl := h.leaf
  have hs := h.slots
  have ht := h.singlePeak
  have hd : 2*k+3*X+2*g+y ≤ 8+5*l := have hd := h.star; by omega
  ⟨hc, he, by omega⟩

end Census
end Sat54
