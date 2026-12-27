import Sat54.Leaf

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Sat54

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y z u v w a b c : V} {P Q R : V → Prop}

def verts (P : V → Prop) : Finset V := univ.filter P
def num (P : V → Prop) : ℕ := #(verts P)
def targets (G : SimpleGraph V) (P : V → Prop) (x : V) : Finset V :=
  (nb G x).filter P
def hits (G : SimpleGraph V) (P : V → Prop) (x : V) := #(targets G P x)
def block (P : V → Prop) (f : V → ℕ) := ∑ x ∈ verts P, f x
def flow (G : SimpleGraph V) (P Q : V → Prop) := block P (hits G Q)

@[simp] theorem mem_verts : x ∈ verts P ↔ P x := by simp [verts]

@[simp] theorem mem_targets : y ∈ targets G P x ↔ G.Adj x y ∧ P y :=
  mem_filter.trans (and_congr mem_nb Iff.rfl)

theorem nzero : num P = 0 ↔ ∀ x, ¬ P x := by
  simp [num,card_eq_zero,eq_empty_iff_forall_notMem]

theorem npos : 0 < num P ↔ ∃ x, P x :=
  card_pos.trans ⟨fun ⟨x,h⟩ ↦ ⟨x,mem_verts.mp h⟩, fun ⟨x,h⟩ ↦ ⟨x,mem_verts.mpr h⟩⟩

theorem nu (hx : P x) (hy : P y) (n : num P ≤ 1) : x=y :=
  card_le_one.mp n x (mem_verts.mpr hx) y (mem_verts.mpr hy)

theorem nOne (h : num P = 1) : ∃ x, P x ∧ ∀ y, P y → y=x :=
  match npos.mp (show 0 < num P by omega) with
  | ⟨x,hx⟩ => ⟨x,hx,fun _ hy ↦ nu hy hx h.le⟩

theorem nTwo (h : num P = 2) :
    ∃ x y, P x ∧ P y ∧ x ≠ y ∧ ∀ w, P w → w=x ∨ w=y :=
  match card_eq_two.mp (show #(verts P)=2 from h) with
  | ⟨x,y,xy,eq⟩ =>
    ⟨x,y,mem_verts.mp (by simp [eq]),mem_verts.mp (by simp [eq]),xy,
      fun _ hw ↦ by simpa only [eq,mem_insert,mem_singleton] using mem_verts.mpr hw⟩

theorem hits_eq {f : Finset V} (h : ∀ y, (G.Adj x y ∧ P y) ↔ y ∈ f) :
    hits G P x = #f :=
  congrArg Finset.card (Finset.ext fun y ↦ mem_targets.trans (h y))

theorem hz (h : ∀ y, G.Adj x y → ¬ P y) : hits G P x = 0 :=
  card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    (fun y t ↦ h y (mem_targets.mp t).1 (mem_targets.mp t).2))

theorem hp (xy : G.Adj x y) (py : P y) : 1 ≤ hits G P x :=
  card_pos.mpr ⟨y,mem_targets.mpr ⟨xy,py⟩⟩

theorem ho (xy : G.Adj x y) (py : P y) (h : ∀ z, G.Adj x z → P z → z=y) :
    hits G P x = 1 :=
  card_eq_one.mpr ⟨y,Finset.ext fun z ↦ mem_targets.trans
    ((show (G.Adj x z ∧ P z) ↔ z=y from
      ⟨fun a ↦ h z a.1 a.2,fun e ↦ ⟨e.symm ▸ xy,e.symm ▸ py⟩⟩).trans
      Finset.mem_singleton.symm)⟩

theorem hit_count (G : SimpleGraph V) (P : V → Prop) (x : V) :
    hits G P x = ∑ y ∈ nb G x, if P y then 1 else 0 :=
  (sum_boole (R := ℕ) P (nb G x)).symm

theorem hit_count' (G : SimpleGraph V) (P : V → Prop) (x : V) :
    hits G P x = ∑ y ∈ verts P, if G.Adj x y then 1 else 0 :=
  (hits_eq (f := (verts P).filter (G.Adj x)) (fun y ↦ by simp [and_comm])).trans
    (sum_boole (R := ℕ) (G.Adj x) (verts P)).symm

theorem flow_swap (G : SimpleGraph V) (P Q : V → Prop) :
    flow G P Q = flow G Q P :=
  calc
    flow G P Q = ∑ x ∈ verts P, ∑ y ∈ verts Q, if G.Adj x y then 1 else 0 :=
      sum_congr rfl (fun x _ ↦ hit_count' G Q x)
    _ = ∑ y ∈ verts Q, ∑ x ∈ verts P, if G.Adj x y then 1 else 0 := sum_comm
    _ = flow G Q P := sum_congr rfl (fun y _ ↦
      (sum_congr rfl fun x _ ↦ if_congr (G.adj_comm (u := x) (v := y)) rfl rfl).trans
        (hit_count' G P y).symm)

def part (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ P x ∧ P y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem part_nb (G : SimpleGraph V) (P : V → Prop) (x : V) :
    nb (part G P) x = if P x then targets G P x else ∅ := by
  by_cases h : P x <;> ext y <;> simp [h,part]

theorem flow_even (G : SimpleGraph V) (P : V → Prop) :
    flow G P P = 2 * size (part G P) :=
  calc
    _ = ∑ x, if P x then hits G P x else 0 := sum_filter P _
    _ = ∑ x, deg (part G P) x :=
      sum_congr rfl fun x _ ↦ by simp only [deg_eq, part_nb, apply_ite Finset.card,
        card_empty,hits]
    _ = _ := hand _

theorem blockConst {f : V → ℕ} {c : ℕ} (h : ∀ x, P x → f x = c) :
    block P f = num P * c :=
  (sum_congr (s₁ := verts P) rfl fun x a ↦ h x (mem_verts.mp a)).trans (by
    simp only [sum_const,smul_eq_mul,num])

theorem blockLe {f : V → ℕ} {c : ℕ} (h : ∀ x, P x → c ≤ f x) :
    num P * c ≤ block P f :=
  calc
    _ = block P (fun _ ↦ c) := (blockConst fun _ _ ↦ rfl).symm
    _ ≤ _ := sum_le_sum fun x a ↦ h x (mem_verts.mp a)

theorem valLe {f : V → ℕ} (px : P x) : f x ≤ block P f :=
  single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_verts.mpr px)

theorem empty_block {f : V → ℕ} (h : num P = 0) : block P f = 0 :=
  (blockConst (f := f) (c := 0) fun x px ↦ False.elim (nzero.mp h x px)).trans
    (Nat.mul_zero _)

theorem one_block {f : V → ℕ} (h : num P = 1) (px : P x) : block P f = f x :=
  (blockConst (f := f) (c := f x) fun _ py ↦ congrArg f (nu py px h.le)).trans
    (by rw [h,Nat.one_mul])

theorem flowOne (h : ∀ x, P x → hits G Q x = 1) : flow G P Q = num P :=
  (blockConst h).trans (Nat.mul_one _)

theorem flowZero (h : ∀ x, P x → ∀ y, G.Adj x y → ¬Q y) : flow G P Q = 0 :=
  (blockConst fun x px ↦ hz (h x px)).trans (Nat.mul_zero _)

theorem flowPos (px : P x) (xy : G.Adj x y) (qy : Q y) : 1 ≤ flow G P Q :=
  (hp xy qy).trans (valLe px)

theorem noLoop (G : SimpleGraph V) (h : num P ≤ 1) : flow G P P = 0 :=
  flowZero fun _ px _ xy py ↦ xy.ne (nu px py h)

theorem flowWitness (h : 0 < flow G P Q) : ∃ x y, P x ∧ Q y ∧ G.Adj x y :=
  Classical.byContradiction fun no ↦
    have t : flow G P Q = 0 := flowZero fun x px y xy qy ↦ no ⟨x,y,px,qy,xy⟩
    Nat.ne_of_gt h t

def flag (P : V → Prop) (x : V) := if P x then 1 else 0

theorem flag_sum (P : V → Prop) : ∑ x, flag P x = num P :=
  sum_boole (R := ℕ) P univ

theorem flag_nb (G : SimpleGraph V) (P : V → Prop) (x : V) :
    ∑ y ∈ nb G x, flag P y = hits G P x :=
  (hit_count G P x).symm

theorem mask_sum (P : V → Prop) (f : V → ℕ) :
    (∑ x, if P x then f x else 0) = block P f := (sum_filter P f).symm

theorem countOne (h : ∀ x, P x → ∀ y, P y → x=y) : num P ≤ 1 :=
  card_le_one.mpr fun _ a _ b ↦ h _ (mem_verts.mp a) _ (mem_verts.mp b)

theorem hits_le_deg (G : SimpleGraph V) (P : V → Prop) (x : V) :
    hits G P x ≤ deg G x := card_le_card (filter_subset _ _)

theorem hits_le (G : SimpleGraph V) (P : V → Prop) (x : V) :
    hits G P x ≤ num P :=
  card_le_card fun _ h ↦ mem_verts.mpr (mem_targets.mp h).2

def CompleteOn (G : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ ⦃x y⦄, P x → P y → x ≠ y → G.Adj x y

theorem CompleteOn.row (h : CompleteOn G P) (px : P x) :
    hits G P x = num P - 1 :=
  (hits_eq (f := (verts P).erase x) fun y ↦ by
    simp only [mem_erase,mem_verts]
    exact ⟨fun ⟨e,t⟩ ↦ ⟨e.ne.symm,t⟩,fun ⟨n,t⟩ ↦ ⟨h px t n.symm,t⟩⟩).trans
      (card_erase_of_mem (mem_verts.mpr px))

theorem CompleteOn.total (h : CompleteOn G P) :
    flow G P P = num P * (num P - 1) := blockConst fun _ p ↦ h.row p

end Sat54
