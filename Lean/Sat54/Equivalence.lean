import Sat54.Original
import Sat54.Definitions

open Sat54 SimpleGraph
open scoped Classical
namespace Original54

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem six {p : List V} (h : p.length = 6) : ∃ a b c d e f, p = [a,b,c,d,e,f] := by
  obtain ⟨a,t1,rfl,h1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,t2,rfl,h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨c,t3,rfl,h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨d,t4,rfl,h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨e,t5,rfl,h5⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨f,t6,rfl,h6⟩ := List.length_eq_succ_iff.mp h5
  exact ⟨a,b,c,d,e,f,by rw [List.length_eq_zero_iff.mp h6]⟩

theorem row (a b c d e f : V) :
    ([a,b,c,d,e,f].Nodup ∧ [a,b,c,d,e,f].IsChain G.Adj ∧
      [a,b,c,d,e,f].IsChain (fun x y ↦ G.degree x ≤ G.degree y)) ↔
    Route (Step G) a b c d e f := by
  simp [List.isChain_cons_cons,Route,Dist,Step,deg]
  grind only

theorem same_path : Increasing G ↔ HasSix (Step G) :=
  ⟨fun ⟨_,n,k⟩ ↦
    match six n with
    | ⟨a,b,c,d,e,f,t⟩ => ⟨a,b,c,d,e,f,(row G a b c d e f).mp (t ▸ k)⟩,
   fun ⟨a,b,c,d,e,f,p⟩ ↦ ⟨[a,b,c,d,e,f],rfl,(row G a b c d e f).mpr p⟩⟩

theorem same_graph : admissible G ↔ Saturated G :=
  ⟨fun ⟨free,add⟩ ↦ ⟨fun p ↦ free ((same_path G).mpr p),
    fun x y m ↦ (same_path (put G x y)).mp (add x y m.1 m.2)⟩,
   fun ⟨free,add⟩ ↦ ⟨fun p ↦ free ((same_path G).mp p),
    fun x y ne no ↦ (same_path (put G x y)).mpr (add x y ⟨ne,no⟩)⟩⟩

theorem same_minimum (n m : ℕ) : IsLeast (counts n) m ↔ Exact n m :=
  ⟨fun h ↦
    ⟨fun {W} inst H n' s ↦ h.2 ⟨W,inst,H,n',(same_graph H).mpr s,rfl⟩,
     match h.1 with
     | ⟨W,inst,H,n',s,e⟩ => ⟨W,inst,H,n',(same_graph H).mp s,e⟩⟩,
   fun h ↦
    ⟨(match h.2 with
      | ⟨W,inst,H,n',s,e⟩ => ⟨W,inst,H,n',(same_graph H).mpr s,e⟩),
     fun _ p ↦ match p with
      | ⟨_,_,H,n',s,e⟩ => (h.1 H n' ((same_graph H).mp s)).trans_eq e⟩⟩

theorem equivalent : question ↔ Sat54.Target := by
  simp only [question,Target,same_minimum]

end Original54
