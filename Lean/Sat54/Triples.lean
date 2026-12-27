import Sat54.Classes

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z a b c d e f u v w : V} {P Q : V → Prop}

theorem Tri.lock (t : Tri G a b c) (ca : Corner G a) (aw : G.Adj a w)
    (high : 3 ≤ deg G w) : w=b ∨ w=c :=
  match ca.2.2 with
  | ⟨x,ax,px⟩ =>
    have dx := px.1
    have db := t.ab.2.2.hi
    have dc := t.bc.2.2.hi
    have k := ca.1.cap t.ab.1 t.ca.1.symm ax t.bc.ne (by grind only) (by grind only) aw
    by grind only

theorem Frame.cornerRow (h : Frame G) (ca : Corner G a) :
    hits G (Paired G) a = 1 :=
  match h.ring ca,ca.2.2 with
  | ⟨b,c,t,_,_⟩,⟨x,ax,px⟩ =>
    have dx := px.1
    have db := t.ab.2.2.hi
    have dc := t.bc.2.2.hi
    ho ax px fun w aw pw ↦
      have dw := pw.1
      have k := ca.1.cap t.ab.1 t.ca.1.symm ax t.bc.ne (by grind only) (by grind only) aw
      by grind only

theorem Frame.triples (h : Frame G) (s : Finset V) :
    (∀ x ∈ s, Corner G x) →
    (∀ x ∈ s, ∀ y, G.Adj x y → Corner G y → y ∈ s) →
    ∃ q, #s = 3*q :=
  Finset.strongInductionOn (p := fun s ↦
    (∀ x ∈ s, Corner G x) →
    (∀ x ∈ s, ∀ y, G.Adj x y → Corner G y → y ∈ s) →
    ∃ q, #s = 3*q) s fun s ih all closed ↦
    if e : s.Nonempty then
      match e with
      | ⟨a,as'⟩ =>
        have ca := all a as'
        match h.ring ca with
        | ⟨b,c,t,cb,cc⟩ =>
          have bs := closed _ as' _ t.ab.1 cb
          have cs := closed _ as' _ t.ca.1.symm cc
          let cell : Finset V := {a,b,c}
          have sub : cell ⊆ s := by simp [cell,insert_subset_iff,as',bs,cs]
          have cnt : #cell = 3 := card_eq_three.mpr ⟨a,b,c,t.ab.ne,t.ca.ne.symm,t.bc.ne,rfl⟩
          have dec : s \ cell ⊂ s := sdiff_ssubset sub ⟨a,mem_insert_self ..⟩
          have next : ∀ x ∈ s \ cell, ∀ y, G.Adj x y → Corner G y → y ∈ s \ cell :=
            fun x hx y xy cy ↦
              have hx' := mem_sdiff.mp hx
              have dx := (all _ hx'.1).1.hi
              have no : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [cell] using hx'.2
              have nya : y ≠ a := fun eq ↦
                (t.lock ca (eq ▸ xy.symm) dx).elim no.2.1 no.2.2
              have nyb : y ≠ b := fun eq ↦
                (t.rot.lock cb (eq ▸ xy.symm) dx).elim no.2.2 no.1
              have nyc : y ≠ c := fun eq ↦
                (t.rot.rot.lock cc (eq ▸ xy.symm) dx).elim no.1 no.2.1
              mem_sdiff.mpr ⟨closed _ hx'.1 _ xy cy,by simp [cell,nya,nyb,nyc]⟩
          match ih _ dec (fun x hx ↦ all x (mem_sdiff.mp hx).1) next with
          | ⟨q,eq⟩ =>
            have k := card_sdiff_add_card_eq_card sub
            ⟨q+1,by omega⟩
    else ⟨0,by simp [not_nonempty_iff_eq_empty.mp e]⟩

theorem Frame.triangles (h : Frame G) : ∃ q, num (Corner G) = 3*q :=
  h.triples (verts (Corner G)) (fun _ h ↦ mem_verts.mp h)
    (fun _ _ _ _ cy ↦ mem_verts.mpr cy)

theorem Frame.pairRow (h : Frame G) (px : Paired G x) :
    hits G (Paired G) x = 1 :=
  match px with
  | ⟨dx,y,xy,dy⟩ =>
    ho xy (show Paired G y from ⟨dy,x,xy.symm,dx⟩) fun _ xw pw ↦
      Classical.byContradiction fun wy ↦
        have d := h.pair_owner dx dy xy xw (Ne.symm wy)
        have dw := pw.1
        by omega

theorem Frame.pairEven (h : Frame G) : num (Paired G) % 2 = 0 :=
  have k := flowOne (fun _ p ↦ h.pairRow p)
  have e := flow_even G (Paired G)
  by omega

theorem Frame.doubles (h : Frame G) :
    num (Joined G) = 2 * size (part G (Joined G)) :=
  have k : flow G (Joined G) (Joined G) = num (Joined G) :=
    flowOne fun _ j ↦
      match j.fan h with
      | ⟨_,_,_,t⟩ => ho t.vu t.uj fun _ vw jw ↦ t.cubic vw jw.1.1
  k.symm.trans (flow_even G _)

end Sat54
