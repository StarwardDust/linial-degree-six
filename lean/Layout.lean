import Ring
import Enum
namespace Linial

structure Block where
  m : Nat
  u : Fin m
  v : Fin m
  diff : u ≠ v
  edge : Fin m → Fin m → Bool

/-- The portal witnesses nonemptiness, so vertex numerals work for a projected size. -/
instance (B : Block) : NeZero B.m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt B.u.isLt)⟩

def Adj (B : Block) {k : Nat} (x y : Fin k × Fin B.m) : Prop :=
  (x.1 = y.1 ∧ B.edge x.2 y.2 = true) ∨
  (x.2 = B.v ∧ y.2 = B.u ∧ nxt x.1 = y.1) ∨
  (x.2 = B.u ∧ y.2 = B.v ∧ nxt y.1 = x.1)

def localDeg (B : Block) (x : Fin B.m) :=
  cnt (List.finRange B.m) (B.edge x) + (decide (x = B.u ∨ x = B.v)).toNat

end Linial
