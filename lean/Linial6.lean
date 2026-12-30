import Assembly
import FamilySix

/-!
# A six-regular counterexample family for the maximum-leaf conjecture

The graph is an undirected loopless relation on a type with a complete
duplicate-free vertex list. GraphData requires connectivity. The uniform
additive error D is in units of 1/7 of a leaf, rounded up if needed.
-/
namespace Linial

def GraphData {V : Type} (L : List V) (E : V → V → Prop) : Prop :=
  L.Nodup ∧ (∀ x, x ∈ L) ∧ (∀ x y, E x y → E y x) ∧
  (∀ x, ¬ E x x) ∧ Conn E (fun _ => true)

theorem data_of_exact {k : Nat} (B : Block) (n : Nat) (h : Certified B n)
    (hk : 2 ≤ k) (l : Nat) (ex : ExactLeaves (verts B k) (Adj B) l) :
    GraphData (verts B k) (Adj B) := by
  obtain ⟨T,⟨sub,_,tc,_⟩,_⟩ := ex.2
  refine ⟨enumV_nodup _ (index_nodup _),enumV_mem _ index_mem,
    ring_sym B n h hk,ring_noLoops B n h hk,?_⟩
  intro S a b
  obtain ⟨x,y,u,v,t,p,q⟩ := tc S a b
  exact ⟨x,y,u,v,sub x y t,p,q⟩

/-- Lower bound on all connected dominating sets and an attaining set. -/
theorem exact_cds_six (m : Nat) (hm : 3 ≤ m) :
    (∀ C, CDS (Adj blockSix (k:=m)) C → 16*m-2 ≤ cnt (verts blockSix m) C) ∧
    ∃ C, CDS (Adj blockSix (k:=m)) C ∧ cnt (verts blockSix m) C = 16*m-2 := by
  have h : 2 ≤ m := by omega
  have eq : 16*m-2 = m*(14+2)-2 := by omega
  rw [eq]
  exact ⟨lower_ring blockSix 14 FamilySix.cert h, upper_ring blockSix 14 FamilySix.cert h⟩

/-- Exact maximum leaf count, including existence of an optimum. -/
theorem family_six (m : Nat) (hm : 3 ≤ m) :
    GraphData (verts blockSix m) (Adj blockSix) ∧
    (verts blockSix m).length = 37*m ∧
    (∀ x, degree (verts blockSix m) (Adj blockSix) x = 6) ∧
    ExactLeaves (verts blockSix m) (Adj blockSix) (21*m+2) := by
  have h : 2 ≤ m := by omega
  have ex := exact_ring blockSix 14 FamilySix.cert h (21*m+2)
    (by change 3 ≤ m * 37; omega)
    (by change 21*m+2 + (m*16-2) = m*37; omega)
  refine ⟨data_of_exact blockSix 14 FamilySix.cert h _ ex,
    (order_ring _ _).trans (Nat.mul_comm _ _), ?_, ex⟩
  intro x
  rw [deg_ring blockSix h]
  exact FamilySix.degrees x.2

/-- The strict counterexample threshold is exactly m = D + 15.
This includes the equality case at D + 14. -/
theorem threshold_six (m D : Nat) (hm : 3 ≤ m) :
    (∀ T, SpanningTree (Adj blockSix (k:=m)) T →
      7 * leafCount (verts blockSix m) T + D < 4 * (verts blockSix m).length) ↔
      D + 15 ≤ m := by
  obtain ⟨_, sz, _, up, T, ht, exactT⟩ := family_six m hm
  constructor
  · intro bad
    have := bad T ht
    omega
  · intro large U hu
    have := up U hu
    omega

/-- One can prescribe both the additive loss D and a minimum graph order N. -/
theorem unbounded_deficit (D N : Nat) :
    ∃ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E ∧ N ≤ L.length ∧ 7 ≤ L.length ∧
    (∀ x, degree L E x = 6) ∧
    (∃ T, SpanningTree E T) ∧
    ∀ T, SpanningTree E T → 7 * leafCount L T + D < 4 * L.length := by
  let m := D + N + 15
  have hm : 3 ≤ m := by unfold m; omega
  obtain ⟨data,sz,reg,_,T,t,_⟩ := family_six m hm
  refine ⟨_, verts blockSix m, Adj blockSix, data, by omega, by omega, reg, ⟨T,t⟩, ?_⟩
  exact (threshold_six m D hm).2 (by unfold m; omega)

/-- Minimum degree at least six, with an arbitrary fixed additive loss. -/
def LinialSix : Prop :=
  ∃ D : Nat, ∀ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E → 7 ≤ L.length → (∀ x, 6 ≤ degree L E x) →
    ∃ T, SpanningTree E T ∧ 4 * L.length ≤ 7 * leafCount L T + D

theorem not_linial_six : ¬ LinialSix := by
  rintro ⟨D,h⟩
  obtain ⟨V,L,E,g,_,big,reg,_,bad⟩ := unbounded_deficit D 0
  obtain ⟨T,t,good⟩ := h V L E g big (fun x => Nat.le_of_eq (reg x).symm)
  exact Nat.not_le_of_lt (bad T t) good

#print axioms family_six
#print axioms exact_cds_six
#print axioms threshold_six
#print axioms unbounded_deficit
#print axioms not_linial_six
end Linial
