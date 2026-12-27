import Sat54.Local

open scoped Classical
namespace Sat54

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {x y u v a b c d e f : V}

/-- At most one neighbor has higher degree. -/
def Thin (G : SimpleGraph V) (x : V) : Prop :=
  ∀ u v, G.Adj x u → G.Adj x v → u ≠ v → deg G u ≤ deg G x ∨ deg G v ≤ deg G x

def Prefix (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ a b c d, Dist a b c d x y ∧ Step G a b ∧ Step G b c ∧ Step G c d ∧
    G.Adj d x ∧ deg G d ≤ deg G x + 1

theorem Lift.notLast (h : Lift G x y u v) (m : Missing G x y) (p : Peak G y)
    (lt : deg G x < deg G y) : u ≠ y :=
  have hm := m.1
  have hv := p v
  have ns := G.loopless.irrefl y
  by grind only [Lift,raised]

theorem Lift.older (h : Lift G x y u v) (m : Missing G x y) (p : Peak G y)
    (lt : deg G x < deg G y) (vx : v ≠ x) (avoid : u ≠ x ∨ v ≠ y) : Step G u v :=
  have hy := h.notLast m p lt
  have hp : G.Adj u y → deg G u ≤ deg G y := fun a ↦ p u a.symm
  by grind only [Step,Lift,raised]

theorem Lift.into (h : Lift G x y u x) (m : Missing G x y) (p : Peak G y)
    (lt : deg G x < deg G y) : G.Adj u x ∧ deg G u ≤ deg G x + 1 :=
  have hy := h.notLast m p lt
  have hm := m.1
  by grind only [Lift,raised]

theorem Lift.early (h : Lift G x y a b) (k : Lift G x y b c)
    (t : Lift G x y c d) (m : Missing G x y) (p : Peak G y)
    (lt : deg G x < deg G y) (thin : Thin G x) (ac : a ≠ c) : Step G a b :=
  have byn := k.notLast m p lt
  have cyn := t.notLast m p lt
  if eq : b = x then
    have h' : Lift G x y a x := eq ▸ h
    have k' : Lift G x y x c := eq ▸ k
    have aa := (h'.into m p lt).1
    have cc : G.Adj x c ∧ deg G x < deg G c :=
      have ne := m.1
      have ns := G.loopless.irrefl x
      by grind only [Lift,raised]
    have le := (thin a c aa.symm cc.1 ac).resolve_right (Nat.not_le.mpr cc.2)
    show Step G a b from eq.symm ▸ (show Step G a x from ⟨aa,le⟩)
  else h.older m p lt eq (.inr byn)

theorem Saturated.prefix (s : Saturated G) (m : Missing G x y) (p : Peak G y)
    (lt : deg G x < deg G y) (thin : Thin G x) : Prefix G x y :=
  match s.gain m with
  | ⟨a,b,c,d,e,f,dist,ab,bc,cd,de,ef⟩ =>
    have na := ab.notLast m p lt
    have nb' := bc.notLast m p lt
    have nc := cd.notLast m p lt
    have nd := de.notLast m p lt
    have ne := ef.notLast m p lt
    have p₁ := ab.early bc cd m p lt thin dist.2.1
    have p₂ := bc.early cd de m p lt thin dist.2.2.2.2.2.2.1
    have p₃ := cd.early de ef m p lt thin dist.2.2.2.2.2.2.2.2.2.2.1
    if eq : e = x then
      have k : Lift G x y d x := eq ▸ de
      ⟨a,b,c,d,by grind only [Dist,Missing],p₁,p₂,p₃,k.into m p lt⟩
    else
      have p₄ := de.older m p lt eq (.inr ne)
      if last : f = x then
        have k : Lift G x y e x := last ▸ ef
        ⟨b,c,d,e,by grind only [Dist,Missing],p₂,p₃,p₄,k.into m p lt⟩
      else False.elim (s.ban dist p₁ p₂ p₃ p₄ (ef.older m p lt last (.inl eq)))

end Sat54
