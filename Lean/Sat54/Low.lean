import Sat54.Prefix

open Finset SimpleGraph
open scoped Classical
namespace Sat54

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y u v a b c d e f : V}

theorem maximum (G : SimpleGraph V) (hn : 8 ≤ Fintype.card V) : ∃ x, Highest G x :=
  have hv : 0 < #(univ : Finset V) := by rw [card_univ]; omega
  match univ.exists_max_image (deg G) (card_pos.mp hv) with
  | ⟨x,_,h⟩ => ⟨x, fun v ↦ h v (mem_univ _)⟩

theorem uphill (h : ¬Peak G x) : ∃ v, G.Adj x v ∧ deg G x < deg G v :=
  match Classical.not_forall.mp h with
  | ⟨v,k⟩ => ⟨v,(Classical.not_imp.mp k).1,lt_of_not_ge (Classical.not_imp.mp k).2⟩

/-- The radius-two ball is too small if the maximum degree is at most two. -/
theorem Saturated.max_three (s : Saturated G) (hn : 8 ≤ Fintype.card V)
    (hx : Highest G x) : 3 ≤ deg G x :=
  Classical.byContradiction fun h ↦
    have dl : ∀ y, deg G y ≤ 2 := fun y ↦ (hx y).trans (Nat.le_of_not_lt h)
    have close : ∀ y, Peak G y → y = x ∨ y ∈ nb G x := fun y p ↦
      if e : y=x then .inl e else .inr (mem_nb.mpr (s.low_meets (dl x) hx.peak p (Ne.symm e)))
    let B := nb G x
    have sub : (univ : Finset V) ⊆ insert x (B ∪ B.biUnion (nb G)) := fun y _ ↦
      if hy : Peak G y then
        (close y hy).elim (fun e ↦ mem_insert.mpr (.inl e))
          (fun t ↦ mem_insert_of_mem (mem_union_left _ t))
      else match uphill hy with
        | ⟨z,yz,up⟩ =>
          have lo := adj_pos yz
          have hi : Peak G z := fun w _ ↦ have h' := dl w; by omega
          (close z hi).elim
            (fun eq ↦ mem_insert_of_mem (mem_union_left _ (mem_nb.mpr (eq ▸ yz.symm))))
            (fun t ↦ mem_insert_of_mem (mem_union_right _
              (mem_biUnion.mpr ⟨z,t,mem_nb.mpr yz.symm⟩)))
    have h₁ := (card_le_card sub).trans (card_insert_le _ _)
    have h₂ := card_union_le B (B.biUnion (nb G))
    have h₃ := card_biUnion_le_card_mul B (nb G) 2 (fun y _ ↦ dl y)
    have h₄ : #B ≤ 2 := dl x
    have h₆ := card_univ (α := V)
    by omega

structure Frame (G : SimpleGraph V) : Prop where
  sat : Saturated G
  order : 8 ≤ Fintype.card V

namespace Frame
variable (h : Frame G)
include h

theorem high : ∃ z, Highest G z ∧ 3 ≤ deg G z :=
  match maximum G h.order with
  | ⟨z,hz⟩ => ⟨z,hz,h.sat.max_three h.order hz⟩

theorem peak_high (p : Peak G x) : 3 ≤ deg G x :=
  match h.high with
  | ⟨z,hz,hi⟩ =>
    if e : x=z then e.symm ▸ hi
    else Nat.le_of_not_lt fun t ↦
      Nat.not_lt.mpr (hi.trans (p z (h.sat.low_meets (Nat.le_of_lt_succ t) p hz.peak e))) t

theorem lowUp (l : deg G x ≤ 2) : ∃ y, G.Adj x y ∧ deg G x < deg G y :=
  uphill (fun p ↦ Nat.not_succ_le_self 2 ((h.peak_high p).trans l))

theorem positive (x : V) : 1 ≤ deg G x :=
  if e : deg G x ≤ 2 then match h.lowUp e with
  | ⟨_,ha,_⟩ => adj_pos ha
  else Nat.le_trans (by decide : 1 ≤ 3) (Nat.lt_of_not_le e)

theorem third (ab : Step G a b) (bc : Step G b c) (ac : a ≠ c) : 3 ≤ deg G c :=
  Nat.le_of_not_lt fun low ↦
    have lc : deg G c ≤ 2 := Nat.le_of_lt_succ low
    have lb := bc.mono.trans lc
    have p := peak_two lb ab.edge.symm bc.edge ac (ab.mono.trans lb) lc
    Nat.not_succ_le_self 2 ((h.peak_high p).trans lb)

theorem pre_high (t : Prefix G x y) :
    ∃ a b c d, Dist a b c d x y ∧ Step G a b ∧ Step G b c ∧ Step G c d ∧
      G.Adj d x ∧ 3 ≤ deg G c ∧ 3 ≤ deg G d ∧ deg G d ≤ deg G x + 1 :=
  match t with
  | ⟨a,b,c,d,dis,ab,bc,cd,dx,le⟩ =>
    have hc := h.third ab bc dis.2.1
    ⟨a,b,c,d,dis,ab,bc,cd,dx,hc,hc.trans cd.mono,le⟩

theorem leaf_meets (l : deg G x = 1) (p : Peak G y) : G.Adj x y :=
  have hd := h.peak_high p
  have ne : x ≠ y := by grind only
  have thin : Thin G x := fun _ _ a b t ↦ False.elim (t (single l.le a b))
  Classical.byContradiction fun no ↦
    match h.pre_high (h.sat.prefix ⟨ne,no⟩ p (by omega) thin) with
    | ⟨_,_,_,_,_,_,_,_,_,_,lo,hi⟩ => by omega

theorem leaf_unique_peak (l : deg G x = 1) (pa : Peak G a) (pb : Peak G b) : a = b :=
  single l.le (h.leaf_meets l pa) (h.leaf_meets l pb)

theorem leaf_four (l : deg G x = 1) (hz : Highest G y) : 4 ≤ deg G y :=
  Nat.le_of_not_lt fun no ↦
    have lim : ∀ v, deg G v ≤ 3 := fun v ↦ (hz v).trans (Nat.le_of_lt_succ no)
    have is : ∀ v, 3 ≤ deg G v → v = y := fun v hv ↦
      h.leaf_unique_peak l (fun w _ ↦ (lim w).trans hv) hz.peak
    have sub : (univ : Finset V) ⊆ insert y (nb G y) := fun v _ ↦
      if hv : 3 ≤ deg G v then mem_insert.mpr (.inl (is v hv))
      else
        have vpos := h.positive v
        if lo : deg G v = 1 then mem_insert_of_mem (mem_nb.mpr (h.leaf_meets lo hz.peak).symm)
        else match h.lowUp (x := v) (by omega) with
        | ⟨w,vw,up⟩ =>
          have ww : w = y := is w (by omega)
          mem_insert_of_mem (mem_nb.mpr (ww ▸ vw.symm))
    have b := (card_le_card sub).trans (card_insert_le _ _)
    have c : #(nb G y) ≤ 3 := lim y
    have f := h.order
    have eq := card_univ (α := V)
    by omega

theorem leaf_owner (l : deg G x = 1) (e : G.Adj x y) : Highest G y ∧ 4 ≤ deg G y :=
  match h.high with
  | ⟨z,hz,_⟩ =>
    have eq : z = y := single l.le (h.leaf_meets l hz.peak) e
    ⟨eq ▸ hz,eq ▸ h.leaf_four l hz⟩

theorem pair_of_lows (e : G.Adj x y) (a : deg G x ≤ 2) (b : deg G y ≤ 2) :
    deg G x = 2 ∧ deg G y = 2 :=
  have p := h.positive x
  have q := h.positive y
  have k := fun hx ↦ (h.leaf_owner hx e).2
  have t := fun hy ↦ (h.leaf_owner hy e.symm).2
  by omega

theorem pair_owner (hx : deg G x = 2) (hp : deg G a = 2) (e : G.Adj x a)
    (eb : G.Adj x b) (ne : a ≠ b) : 3 ≤ deg G b :=
  match h.lowUp hx.le with
  | ⟨u,eu,lt⟩ =>
    have d := two hx.le e eb ne eu
    by grind only

end Frame

def Strict (G : SimpleGraph V) (v : V) : Prop := ∀ u, G.Adj v u → deg G u < deg G v

theorem Strict.peak (p : Strict G x) : Peak G x := fun u a ↦ (p u a).le

theorem Highest.strict (h : Highest G x) (uniq : ∀ y, Peak G y → y = x) : Strict G x :=
  fun u xu ↦ lt_of_le_of_ne (h u) fun he ↦
    xu.ne.symm (uniq u (fun v _ ↦ (h v).trans_eq he.symm))

theorem Frame.leaf_strict (h : Frame G) (l : deg G x = 1) (e : G.Adj x y) : Strict G y :=
  have t := (h.leaf_owner l e).1
  t.strict (fun _ hv ↦ h.leaf_unique_peak l hv t.peak)

end Sat54
