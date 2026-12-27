import Sat54.Lifting

/-! The adjacency test and vertex labels are kept computational. Each label is
compared to the actual number of adjacent vertices before using a certificate. -/
open Finset SimpleGraph
namespace Sat54
variable {V : Type} {n : ℕ}

/-- Search an injective path, putting each adjacency test before the next choice. -/
abbrev Seek (R : V → V → Prop) : Prop :=
  ∃ a b, R a b ∧ a ≠ b ∧
    ∃ c, R b c ∧ a ≠ c ∧ b ≠ c ∧
      ∃ d, R c d ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
        ∃ e, R d e ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧
          ∃ f, R e f ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ e ≠ f

theorem seek_iff (R : V → V → Prop) : Seek R ↔ HasSix R :=
  ⟨fun p ↦ match p with
   | ⟨a,b,p₁,ab,c,p₂,ac,bc,d,p₃,ad,bd,cd,e,p₄,ae,be,ce,de,f,p₅,af,bf,cf,df,ef⟩ =>
     ⟨a,b,c,d,e,f,⟨ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef⟩,p₁,p₂,p₃,p₄,p₅⟩,
   fun p ↦ match p with
   | ⟨a,b,c,d,e,f,⟨ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef⟩,p₁,p₂,p₃,p₄,p₅⟩ =>
     ⟨a,b,p₁,ab,c,p₂,ac,bc,d,p₃,ad,bd,cd,e,p₄,ae,be,ce,de,f,p₅,af,bf,cf,df,ef⟩⟩

structure Block (n : ℕ) where
  row : Fin n → ℕ
  label : Fin n → ℕ

namespace Block
variable (B : Block n)

abbrev A (x y : Fin n) := (B.row x).testBit y.val = true
def graph (B : Block n) : SimpleGraph (Fin n) := SimpleGraph.fromRel B.A

abbrev Sound (B : Block n) : Prop :=
  ∀ x, ¬ B.A x x ∧ (∀ y, B.A x y → B.A y x) ∧
      #{y | B.A x y} = B.label x

theorem adj (ok : B.Sound) (x y : Fin n) : B.graph.Adj x y ↔ B.A x y := by
  simp only [graph, fromRel_adj]
  exact ⟨fun h ↦ h.2.elim id ((ok y).2.1 x),
    fun h ↦ ⟨fun he ↦ (ok x).1 (he.symm ▸ h), Or.inl h⟩⟩

theorem degree (ok : B.Sound) (x : Fin n) : deg B.graph x = B.label x :=
  have e : nb B.graph x = univ.filter (B.A x) :=
    Finset.ext fun y ↦ by simp [B.adj ok]
  (congrArg Finset.card e).trans (ok x).2.2

theorem size_ok (ok : B.Sound) (m : ℕ) (s : ∑ v, B.label v = 2*m) :
    size B.graph = m :=
  have he : ∑ v, B.label v = 2*size B.graph := by
    simpa only [B.degree ok] using hand B.graph
  by omega

abbrev up (x y a : Fin n) := if a = x ∨ a = y then B.label a + 1 else B.label a

abbrev base (a b : Fin n) := B.A a b ∧ B.label a ≤ B.label b
abbrev both (x y a b : Fin n) :=
  (B.A a b ∨ a = x ∧ b = y ∨ a = y ∧ b = x) ∧ B.up x y a ≤ B.up x y b
abbrev one (x a b : Fin n) := B.A a b ∧ B.up x x a ≤ B.up x x b

theorem base_eq (ok : B.Sound) : Step B.graph = B.base :=
  funext fun a ↦ funext fun b ↦ propext (by simp only [Step, B.adj ok, B.degree ok, base])

theorem both_eq (ok : B.Sound) (x y : Fin n) : Lift B.graph x y = B.both x y :=
  funext fun a ↦ funext fun b ↦ propext
    (by simp only [Lift, raised, B.adj ok, B.degree ok, both, up])

theorem one_eq (ok : B.Sound) (x : Fin n) : Boost B.graph x = B.one x :=
  funext fun a ↦ funext fun b ↦ propext
    (by simp only [Boost, raised, B.adj ok, B.degree ok, one, up])

abbrev SatTest : Prop :=
  ¬ Seek B.base ∧ ∀ x y, x < y → ¬ B.A x y → Seek (B.both x y)

theorem saturated (ok : B.Sound) (sat : B.SatTest) : Saturated B.graph :=
  have inc : ∀ x y, x < y → Missing B.graph x y → HasSix (Lift B.graph x y) :=
    fun x y h m ↦ Eq.mpr (congrArg HasSix (B.both_eq ok x y))
      ((seek_iff _).mp (sat.2 x y h (fun a ↦ m.2 ((B.adj ok _ _).mpr a))))
  sat_of_lift
    (fun p ↦ sat.1 ((seek_iff _).mpr (Eq.mp (congrArg HasSix (B.base_eq ok)) p)))
    (fun _x _y m ↦ (lt_or_gt_of_ne m.1).elim
      (fun h ↦ inc _ _ h m)
      (fun h ↦ Eq.mpr (congrArg HasSix (lift_swap ..)) (inc _ _ h m.symm)))

abbrev TipTest (x : Fin n) :=
  ∃ a b c d, B.one x a b ∧ B.one x b c ∧ B.one x c d ∧ B.one x d x ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧ c ≠ d ∧ c ≠ x ∧ d ≠ x

theorem tip (ok : B.Sound) (x : Fin n) (t : B.TipTest x) : Tip B.graph x :=
  match t with
  | ⟨a,b,c,d,p,q,r,s,ab,ac,ad,ax,bc,bd,bx,cd,cx,dx⟩ =>
    have f : Five (B.one x) a b c d x :=
      ⟨ab,ac,ad,ax,bc,bd,bx,cd,cx,dx,p,q,r,s⟩
    ⟨a,b,c,d,Eq.mpr (congrArg (fun R ↦ Five R a b c d x) (B.one_eq ok x)) f⟩

theorem old (ok : B.Sound) (x : Fin n) (t : Seek (B.one x)) : HasSix (Boost B.graph x) :=
  Eq.mpr (congrArg HasSix (B.one_eq ok x)) ((seek_iff _).mp t)

end Block
end Sat54
