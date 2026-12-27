import Sat54.Tally

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

def edgeFlag (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

omit [Fintype V] in
theorem flipFlag (G : SimpleGraph V) (x y : V) : edgeFlag G x y = edgeFlag G y x :=
  if_congr (G.adj_comm (u := x) (v := y)) rfl rfl

theorem fourEdges (s : verts P = {a,b,c,d}) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (G : SimpleGraph V) :
    size (part G P) = edgeFlag G a b + edgeFlag G c d +
      (edgeFlag G a c + edgeFlag G b d) + (edgeFlag G a d + edgeFlag G b c) :=
  have zero : ∀ x, edgeFlag G x x = 0 := fun _ ↦ if_neg (fun e ↦ e.ne rfl)
  have eq : 2*size (part G P) = ∑ x ∈ verts P, ∑ y ∈ verts P, edgeFlag G x y :=
    (flow_even G P).symm.trans (sum_congr rfl fun x _ ↦ hit_count' G P x)
  by
    simp [s,ab,ac,ad,bc,bd,cd,zero,flipFlag G b a,flipFlag G c a,flipFlag G d a,
      flipFlag G c b,flipFlag G d b,flipFlag G d c] at eq
    omega

omit [Fintype V] in
theorem missingFlag (ab : a ≠ b) (cd : c ≠ d)
    (k : edgeFlag G a b + edgeFlag G c d = 0) : Missing G a b ∧ Missing G c d :=
  by grind only [edgeFlag,Missing]

theorem fourMatch (p : num P = 4) (g : size (part G P) ≤ 2) :
    ∃ a b c d, P a ∧ P b ∧ P c ∧ P d ∧ Missing G a b ∧ Missing G c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
  match card_eq_four.mp p with
  | ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,s⟩ =>
    have pa : P a := mem_verts.mp (by simp [s])
    have pb : P b := mem_verts.mp (by simp [s])
    have pc : P c := mem_verts.mp (by simp [s])
    have pd : P d := mem_verts.mp (by simp [s])
    have n := fourEdges s ab ac ad bc bd cd G
    if t : edgeFlag G a b + edgeFlag G c d = 0 then
      have m := missingFlag ab cd t
      ⟨a,b,c,d,pa,pb,pc,pd,m.1,m.2,ac,ad,bc,bd⟩
    else if u : edgeFlag G a c + edgeFlag G b d = 0 then
      have m := missingFlag ac bd u
      ⟨a,c,b,d,pa,pc,pb,pd,m.1,m.2,ab,ad,bc.symm,cd⟩
    else
      have m := missingFlag ad bc (G := G) (by omega)
      ⟨a,d,b,c,pa,pd,pb,pc,m.1,m.2,ab,ac,bd.symm,cd.symm⟩

end Sat54
