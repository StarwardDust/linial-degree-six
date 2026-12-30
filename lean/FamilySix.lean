import Cert

/-!
One 37-vertex block of the six-regular family.
0,1 are the two portals. 2..5 are s1..s4, 6 is x, 7,8 are z1,z2, and
9,10 are c1,c2. Each of the arms (11..23 and 24..36) is ordered as
g1,g2,p,q,U1,U2,U3,V1,V2,V3,W1,W2,W3.
All finite certificates below are reduced by the Lean kernel.
-/
namespace Linial
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rowsSix : List (List Nat) := [
    [1,2,3,4,5],
    [0,2,3,4,5],
    [0,1,3,4,5,6],
    [0,1,2,4,5,6],
    [0,1,2,3,5,6],
    [0,1,2,3,4,6],
    [2,3,4,5,7,8],
    [6,8,9,10,11,12],
    [6,7,9,10,24,25],
    [7,8,11,12,24,25],
    [7,8,11,12,24,25],
    [7,9,10,12,13,14],
    [7,9,10,11,13,14],
    [11,12,14,15,16,17],
    [11,12,13,18,19,20],
    [13,16,17,18,22,23],
    [13,15,17,19,21,23],
    [13,15,16,20,21,22],
    [14,15,19,20,22,23],
    [14,16,18,20,21,23],
    [14,17,18,19,21,22],
    [16,17,19,20,22,23],
    [15,17,18,20,21,23],
    [15,16,18,19,21,22],
    [8,9,10,25,26,27],
    [8,9,10,24,26,27],
    [24,25,27,28,29,30],
    [24,25,26,31,32,33],
    [26,29,30,31,35,36],
    [26,28,30,32,34,36],
    [26,28,29,33,34,35],
    [27,28,32,33,35,36],
    [27,29,31,33,34,36],
    [27,30,31,32,34,35],
    [29,30,32,33,35,36],
    [28,30,31,33,34,36],
    [28,29,31,32,34,35]]

def blockSix : Block where
  m := 37
  u := 0
  v := 1
  diff := by decide
  edge := fun x y => (rowsSix[x.val]?.getD []).contains y.val

namespace FamilySix

theorem sym : ∀ x y : Fin 37, blockSix.edge x y = true → blockSix.edge y x = true := by
  decide +kernel

theorem irr : ∀ x : Fin 37, blockSix.edge x x = false := by decide +kernel

theorem degrees : ∀ x : Fin 37, localDeg blockSix x = 6 := by
  decide +kernel

def center : Zone blockSix := [2,3,4,5,6,7,8,9,10]
def centerCuts : Table blockSix := [
    ([6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36], [2,3,4,5]),
    ([7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36], [6]),
    ([9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36], [7,8]),
    ([11,12,13,14,15,16,17,18,19,20,21,22,23], [7,9,10]),
    ([24,25,26,27,28,29,30,31,32,33,34,35,36], [8,9,10])]

theorem centerCost (C : Fin 37 → Bool) (h : Here blockSix C) :
    4 ≤ cnt center C :=
  cost blockSix C h center centerCuts 4 (by decide +kernel) (by decide +kernel)

def left : Zone blockSix := [11,12,13,14,15,16,17,18,19,20,21,22,23]
def leftCuts : Table blockSix := [
    ([13,14,15,16,17,18,19,20,21,22,23], [11,12]),
    ([15,16,17,18,19,20,21,22,23], [13,14]),
    ([15,16,17,21,22,23], [13,18,19,20]),
    ([18,19,20,21,22,23], [14,15,16,17]),
    ([21], [16,17,19,20,22,23]),
    ([22], [15,17,18,20,21,23]),
    ([23], [15,16,18,19,21,22]),
    ([15], [13,16,17,18,22,23]),
    ([16], [13,15,17,19,21,23]),
    ([17], [13,15,16,20,21,22]),
    ([18], [14,15,19,20,22,23]),
    ([19], [14,16,18,20,21,23]),
    ([20], [14,17,18,19,21,22])]

theorem leftCost (C : Fin 37 → Bool) (h : Here blockSix C) :
    5 ≤ cnt left C :=
  cost blockSix C h left leftCuts 5 (by decide +kernel) (by decide +kernel)

def right : Zone blockSix := [24,25,26,27,28,29,30,31,32,33,34,35,36]
def rightCuts : Table blockSix := [
    ([26,27,28,29,30,31,32,33,34,35,36], [24,25]),
    ([28,29,30,31,32,33,34,35,36], [26,27]),
    ([28,29,30,34,35,36], [26,31,32,33]),
    ([31,32,33,34,35,36], [27,28,29,30]),
    ([34], [29,30,32,33,35,36]),
    ([35], [28,30,31,33,34,36]),
    ([36], [28,29,31,32,34,35]),
    ([28], [26,29,30,31,35,36]),
    ([29], [26,28,30,32,34,36]),
    ([30], [26,28,29,33,34,35]),
    ([31], [27,28,32,33,35,36]),
    ([32], [27,29,31,33,34,36]),
    ([33], [27,30,31,32,34,35])]

theorem rightCost (C : Fin 37 → Bool) (h : Here blockSix C) :
    5 ≤ cnt right C :=
  cost blockSix C h right rightCuts 5 (by decide +kernel) (by decide +kernel)

theorem low : LocalCost blockSix 14 :=
  from_tables blockSix center left right 4 5 5
    (by decide +kernel) centerCost leftCost rightCost

def oneSet (x : Fin 37) : Bool := [0,2,6,7,8,11,13,14,15,16,24,26,27,28,29].contains x.val
theorem one : Choice blockSix 14 true false oneSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 37) index_mem blockSix.edge oneSet 6 4 sym
    (by decide +kernel) (by decide +kernel)

def twoSet (x : Fin 37) : Bool := [1,2,6,7,8,11,13,14,15,16,24,26,27,28,29].contains x.val
theorem two : Choice blockSix 14 false true twoSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 37) index_mem blockSix.edge twoSet 6 4 sym
    (by decide +kernel) (by decide +kernel)

def bothSet (x : Fin 37) : Bool := [0,1,2,6,7,8,11,13,14,15,16,24,26,27,28,29].contains x.val
theorem both : Choice blockSix 14 true true bothSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 37) index_mem blockSix.edge bothSet 6 4 sym
    (by decide +kernel) (by decide +kernel)

theorem cert : Certified blockSix 14 := by
  refine ⟨sym,irr,by decide,⟨2,by decide,by decide⟩,low,?_⟩
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact ⟨_,two⟩
  · exact ⟨_,one⟩
  · exact ⟨_,both⟩

end FamilySix
end Linial
