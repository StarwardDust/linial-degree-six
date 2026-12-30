import Linial6
import Specification

/- Downstream type checks: these are not premises for the proof. -/
namespace Linial

#check Construction.adjacency_agrees
#check family_six
#check exact_cds_six
#check threshold_six
#check unbounded_deficit
#check not_linial_six

example (m : Nat) (hm : 3 ≤ m) :
    GraphData (verts blockSix m) (Adj blockSix) ∧
    (verts blockSix m).length = 37*m ∧
    (∀ x, degree (verts blockSix m) (Adj blockSix) x = 6) ∧
    (∀ T, SpanningTree (Adj blockSix (k:=m)) T →
        leafCount (verts blockSix m) T ≤ 21*m+2) ∧
    ∃ T, SpanningTree (Adj blockSix (k:=m)) T ∧
        leafCount (verts blockSix m) T = 21*m+2 :=
  family_six m hm

example (m : Nat) (hm : 3 ≤ m) :
    (∀ C, CDS (Adj blockSix (k:=m)) C → 16*m-2 ≤ cnt (verts blockSix m) C) ∧
    ∃ C, CDS (Adj blockSix (k:=m)) C ∧ cnt (verts blockSix m) C = 16*m-2 :=
  exact_cds_six m hm

example (D N : Nat) :
    ∃ (V : Type) (L : List V) (E : V → V → Prop),
    (L.Nodup ∧ (∀ x, x ∈ L) ∧ (∀ x y, E x y → E y x) ∧
    (∀ x, ¬ E x x) ∧ Conn E (fun _ => true)) ∧
    N ≤ L.length ∧ 7 ≤ L.length ∧
    (∀ x, degree L E x = 6) ∧
    (∃ T, SpanningTree E T) ∧
    ∀ T, SpanningTree E T → 7 * leafCount L T + D < 4 * L.length :=
  unbounded_deficit D N

example : ¬ (∃ D : Nat, ∀ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E → 7 ≤ L.length → (∀ x, 6 ≤ degree L E x) →
    ∃ T, SpanningTree E T ∧ 4 * L.length ≤ 7 * leafCount L T + D) :=
  not_linial_six

example (m D : Nat) (h : 3 ≤ m) :
    (∀ T, SpanningTree (Adj blockSix (k:=m)) T →
       7 * leafCount (verts blockSix m) T + D < 4 * (verts blockSix m).length) ↔
      D + 15 ≤ m :=
  threshold_six m D h

example : (verts blockSix 3).length = 111 ∧ ExactLeaves (verts blockSix 3) (Adj blockSix) 65 :=
  ⟨(family_six 3 (by decide)).2.1, (family_six 3 (by decide)).2.2.2⟩

example : (verts blockSix 14).length = 518 ∧ ExactLeaves (verts blockSix 14) (Adj blockSix) 296 :=
  ⟨(family_six 14 (by decide)).2.1, (family_six 14 (by decide)).2.2.2⟩

example : (verts blockSix 15).length = 555 ∧ ExactLeaves (verts blockSix 15) (Adj blockSix) 317 :=
  ⟨(family_six 15 (by decide)).2.1, (family_six 15 (by decide)).2.2.2⟩

example : (verts blockSix 21).length = 777 ∧ ExactLeaves (verts blockSix 21) (Adj blockSix) 443 :=
  ⟨(family_six 21 (by decide)).2.1, (family_six 21 (by decide)).2.2.2⟩

example {V : Type} (L : List V) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (T : V → V → Prop) (x : V) : IsLeaf T x ↔ degree L T x = 1 :=
  isLeaf_iff_neighborCount L nd full T x

#print GraphData
#print Conn
#print CDS
#print enumV
#print verts
#print Adj
#print nxt
#print degree
#print SpanningTree
#print IsLeaf
#print leafCount
#print ExactLeaves
#print LinialSix

end Linial
