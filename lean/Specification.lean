import FamilySix

/-!
A second description of the graph, written directly from the manuscript.
The vertices are numbered as in the two archived examples. This file does
not use the Python generator or its cut search to define the edge rules.
-/
namespace Linial.Construction
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Internal edges of one arm in increasing order, with gate offsets
0,1, inner vertices p,q at 2,3, and three triangles U,V,W at 4,7,10. -/
def insideArm (a b : Nat) : Bool :=
  decide (a < b ∧ b < 13 ∧ (
    b ≤ 3 ∨
    (a = 2 ∧ 4 ≤ b ∧ b ≤ 6) ∨
    (a = 3 ∧ 7 ≤ b ∧ b ≤ 9) ∨
    (4 ≤ a ∧ b ≤ 6) ∨
    (7 ≤ a ∧ b ≤ 9) ∨
    10 ≤ a ∨
    (4 ≤ a ∧ a ≤ 6 ∧ b = a + 3) ∨
    (4 ≤ a ∧ a ≤ 6 ∧ 10 ≤ b ∧ b ≠ a + 6) ∨
    (7 ≤ a ∧ a ≤ 9 ∧ 10 ≤ b ∧ b ≠ a + 3)))

/-- The two gates at r,r+1 both see z,c1,c2. -/
def arm (r z x y : Nat) : Bool :=
  decide ((x = z ∨ x = 9 ∨ x = 10) ∧ (y = r ∨ y = r + 1)) ||
  (decide (r ≤ x ∧ r ≤ y) && insideArm (x-r) (y-r))

/-- K6, four edges into x, triangle x,z1,z2 and K2,2 on z's and c's. -/
def forward (x y : Nat) : Bool :=
  decide (x < y ∧ (y ≤ 5 ∨ (2 ≤ x ∧ y = 6) ∨ (6 ≤ x ∧ y ≤ 8) ∨
    ((x = 7 ∨ x = 8) ∧ (y = 9 ∨ y = 10)))) ||
  arm 11 7 x y || arm 24 8 x y

def inside (x y : Nat) : Bool := forward x y || forward y x

theorem rows_agree : ∀ x y : Fin 37, blockSix.edge x y = inside x.val y.val := by
  decide +kernel

/-- The only external edge in the forward direction goes from b to
the next a, with the last block connected to the first one. -/
theorem adjacency_agrees {m : Nat} (i j : Fin m) (x y : Fin 37) :
    Adj blockSix (i,x) (j,y) ↔
    (i = j ∧ inside x.val y.val = true) ∨
    (x = 1 ∧ y = 0 ∧ nxt i = j) ∨
    (x = 0 ∧ y = 1 ∧ nxt j = i) := by
  change ((i = j ∧ blockSix.edge x y = true) ∨
    (x = 1 ∧ y = 0 ∧ nxt i = j) ∨ (x = 0 ∧ y = 1 ∧ nxt j = i)) ↔ _
  rw [rows_agree]

#print axioms adjacency_agrees
end Linial.Construction
