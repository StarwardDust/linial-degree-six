import Assembly
import FamilySix

/- Export the actual relation used in the theorem. This downstream test is
   deliberately separate from the logical declarations and kernel replay. -/
namespace Linial.Samples

def isEdge {m : Nat} (x y : Fin m × Fin blockSix.m) : Bool :=
  @decide (Adj blockSix x y) (by unfold Adj; infer_instance)

def emit (m : Nat) : IO Unit := do
  let vs := verts blockSix m
  for x in vs do
    let u := 37 * x.1.val + x.2.val
    for y in vs do
      let v := 37 * y.1.val + y.2.val
      if u < v && isEdge x y then
        IO.println s!"{m} {u} {v}"

end Linial.Samples

def main : IO Unit := do
  Linial.Samples.emit 15
  Linial.Samples.emit 21
