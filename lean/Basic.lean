import Std
namespace Linial
variable {V : Type}

/-- Connectivity expressed by cuts of the selected vertex set. -/
def Conn (E : V → V → Prop) (C : V → Bool) : Prop :=
  ∀ S : V → Prop, (∃ x, C x = true ∧ S x) → (∃ x, C x = true ∧ ¬ S x) →
    ∃ x y, C x = true ∧ C y = true ∧ E x y ∧ S x ∧ ¬ S y

def CDS (E : V → V → Prop) (C : V → Bool) : Prop :=
  Conn E C ∧ ∀ x, C x = true ∨ ∃ y, C y = true ∧ E x y

def cnt (L : List V) (C : V → Bool) : Nat := (L.map (fun x => (C x).toNat)).sum
end Linial
