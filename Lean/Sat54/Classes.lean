import Sat54.Tally

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

def Lf (G : SimpleGraph V) (x : V) : Prop := deg G x = 1
def Solo (G : SimpleGraph V) (x : V) : Prop := deg G x = 2 ∧ ¬Paired G x
def extra (G : SimpleGraph V) := block (UpperV G) (fun v ↦ deg G v - 4)
def Exposed (G : SimpleGraph V) (x : V) : Prop :=
  Paired G x ∧ ∃ y, G.Adj x y ∧ UpperV G y

theorem UpperV.hi (b : UpperV G x) : 3 ≤ deg G x := Nat.le_trans (by decide : 3 ≤ 4) b

theorem UpperV.bound (b : UpperV G x) : deg G x ≤ 4 + extra G :=
  have k : deg G x - 4 ≤ extra G := valLe (f := fun v ↦ deg G v - 4) b
  by omega

theorem Frame.classes (h : Frame G) (x : V) :
    1 = flag (Lf G) x + flag (Solo G) x + flag (Paired G) x + flag (Corner G) x +
      flag (Joined G) x + flag (Bare G) x + flag (UpperV G) x :=
  have p := h.positive x
  have q : Paired G x → deg G x = 2 := fun a ↦ a.1
  have c : Corner G x → deg G x = 3 := fun a ↦ a.1
  by grind only [flag,Lf,Solo,Joined,Bare,Outer,Cub,UpperV]

theorem Frame.contribution (h : Frame G) (x : V) :
    deg G x + flag (Lf G) x = 2 + flag (Corner G) x + flag (Joined G) x +
       flag (Bare G) x + 2*flag (UpperV G) x +
       (if UpperV G x then deg G x - 4 else 0) :=
  have p := h.positive x
  have c : Corner G x → deg G x = 3 := fun a ↦ a.1
  by grind only [flag,Lf,Joined,Bare,Outer,Cub,UpperV]

theorem Frame.headcount (h : Frame G) :
    Fintype.card V = num (Lf G) + num (Solo G) + num (Paired G) + num (Corner G) +
      num (Joined G) + num (Bare G) + num (UpperV G) :=
  have eq := sum_congr (s₁ := univ) rfl fun x _ ↦ h.classes x
  by simpa only [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,flag_sum] using eq

theorem Frame.degree (h : Frame G) :
    2*size G + num (Lf G) = 2*Fintype.card V + num (Corner G) + num (Joined G) +
      num (Bare G) + 2*num (UpperV G) + extra G :=
  have eq := sum_congr (s₁ := univ) rfl fun x _ ↦ h.contribution x
  have s : (∑ x, if UpperV G x then deg G x - 4 else 0) = extra G :=
    mask_sum (UpperV G) (fun x ↦ deg G x - 4)
  by
    simp only [sum_add_distrib, ← mul_sum,flag_sum,sum_const,card_univ,smul_eq_mul,hand,s] at eq
    omega

theorem Frame.nb_split (h : Frame G) (x : V) :
    deg G x = hits G (Lf G) x + hits G (Solo G) x + hits G (Paired G) x +
      hits G (Corner G) x + hits G (Joined G) x + hits G (Bare G) x + hits G (UpperV G) x :=
  have eq := sum_congr (s₁ := nb G x) rfl fun y _ ↦ h.classes y
  by simpa only [sum_const,smul_eq_mul,mul_one,sum_add_distrib,flag_nb,deg_eq] using eq

theorem Frame.split (h : Frame G) (P : V → Prop) :
    block P (deg G) = flow G P (Lf G) + flow G P (Solo G) + flow G P (Paired G) +
      flow G P (Corner G) + flow G P (Joined G) + flow G P (Bare G) + flow G P (UpperV G) :=
  have eq := sum_congr (s₁ := verts P) rfl fun x _ ↦ h.nb_split x
  by simpa only [sum_add_distrib,flow,block] using eq

theorem upper_block (G : SimpleGraph V) :
    block (UpperV G) (deg G) = 4*num (UpperV G) + extra G :=
  have eq := sum_congr (s₁ := verts (UpperV G)) rfl fun x px ↦
    (Nat.add_sub_of_le (show UpperV G x from mem_verts.mp px)).symm
  by simpa only [sum_add_distrib,block,extra,sum_const,smul_eq_mul,num,
    mul_comm 4] using eq

end Sat54
