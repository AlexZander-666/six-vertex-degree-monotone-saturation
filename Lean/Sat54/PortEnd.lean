import Sat54.Pocket

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Frame.twinUpper (h : Frame G) (up : num (UpperV G) = 2) (x₀ : extra G = 0)
    (f₀ : size (part G (UpperV G)) = 1) (j : 0 < num (Joined G)) : False :=
  have k := flow_even G (UpperV G)
  match flowWitness (show 0 < flow G (UpperV G) (UpperV G) by omega),npos.mp j with
  | ⟨a,b,da,db,ab⟩,⟨_,vj⟩ =>
    match vj.fan h with
    | ⟨_,_,z,t⟩ =>
      have tot : verts (UpperV G) = {a,b} :=
        (eq_of_subset_of_card_le (show ({a,b} : Finset V) ⊆ verts (UpperV G) by
          simp [insert_subset_iff,da,db])
          (show #(verts (UpperV G)) ≤ _ by
            rw [show #(verts (UpperV G)) = 2 from up]
            simp [ab.ne])).symm
      have eq : z=a ∨ z=b := by
        simpa only [tot,mem_insert,mem_singleton] using mem_verts.mpr t.high
      have dz := t.high.bound
      have ax : 4 ≤ deg G a := da
      have bx : 4 ≤ deg G b := db
      eq.elim
        (fun e ↦ have l := t.stop b (e.symm ▸ ab); by omega)
        (fun e ↦ have l := t.stop a (e.symm ▸ ab.symm); by omega)

theorem Frame.twoBare (h : Frame G) (up : num (UpperV G) = 1) (x₀ : extra G = 0)
    (j : num (Joined G) = 2) (y₀ : num (Bare G) = 2)
    (g : size (part G (Bare G)) = 1) : False :=
  have u := h.upperCount
  have k := h.oneUpper up
  have b := h.bareCount
  have s := h.soloCount
  have a : num (Solo G) = 1 := by omega
  have n := numPocket G
  match nOne up,nOne a with
  | ⟨z,dz,_⟩,⟨x,sx,_⟩ =>
    have ne : x ≠ z := have p := sx.1; have q := dz.hi; by grind only
    have no : ¬G.Adj x z := fun xz ↦
      have c := flowPos dz xz.symm sx
      by omega
    have t : Plug G x z := ⟨h,up,sx,.inr dz,ne,no⟩
    have l := t.large
    by omega

theorem Frame.oneBare (h : Frame G) (up : num (UpperV G) = 1) (x₀ : extra G = 1)
    (j : num (Joined G) = 2) (y₀ : num (Bare G) = 1)
    (g : size (part G (Bare G)) = 0) (le : num (Lf G) = 0)
    (z : num (Exposed G) = 0) : False :=
  have u := h.upperCount
  have k := h.oneUpper up
  have b := h.bareCount
  have s := h.soloCount
  have p := noLoop G up.le
  have q := flow_even G (UpperV G)
  have a : num (Solo G) = 2 := by omega
  have n := numPocket G
  match nTwo a with
  | ⟨x,y,sx,sy,ne,_⟩ =>
    have m : Missing G x y := ⟨ne,fun e ↦ sx.2 ⟨sx.1,y,e,sy.1⟩⟩
    have t : Plug G x y := ⟨h,up,sx,.inl sy,m⟩
    have l := t.large
    by omega

theorem Frame.noJoined (h : Frame G) (s : Competes (Fintype.card V) (size G))
    (up : 0 < num (UpperV G)) (j : 0 < num (Joined G)) (z : num (Exposed G) = 0) :
    False :=
  match npos.mp j,h.triangles with
  | ⟨_,vj⟩,⟨_,tr⟩ =>
    have le : num (Lf G) = 0 := nzero.mpr fun _ l ↦ h.leaf_no_joined l vj
    have dj := h.doubles
    match (h.census up tr).ports s le z (by omega) with
    | .inl ⟨u,x,_,_,f⟩ => h.twinUpper u x f j
    | .inr (.inl ⟨u,x,_,y,g,_⟩) => h.twoBare u x (by omega) y g
    | .inr (.inr ⟨u,x,_,y,g,_⟩) => h.oneBare u x (by omega) y g le z

end Sat54
