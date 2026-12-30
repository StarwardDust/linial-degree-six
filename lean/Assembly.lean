import Glue
import Degree
import Cert
import Trees

namespace Linial
variable {k : Nat}

theorem sum_floor {V : Type} (L : List V) (a b : V → Nat) (n : Nat)
    (h : ∀ i, n + b i ≤ a i) :
    L.length * n + (L.map b).sum ≤ (L.map a).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    have := h i
    omega

theorem sum_tight {V : Type} (L : List V) (a b : V → Nat) (n : Nat)
    (h : ∀ i, a i = n + b i) :
    (L.map a).sum = L.length * n + (L.map b).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    have := h i
    omega

abbrev verts (B : Block) (k : Nat) : List (Fin k × Fin B.m) :=
  enumV (List.finRange B.m)

theorem order_ring (B : Block) (k : Nat) : (verts B k).length = k * B.m := by
  rw [verts, enumV_length, List.length_finRange]

variable (B : Block) (n : Nat) (h : Certified B n) (hk : 2 ≤ k)
include h hk

theorem lower_ring (C : Fin k × Fin B.m → Bool) (cd : CDS (Adj B) C) :
    k * (n+2) - 2 ≤ cnt (verts B k) C := by
  have dom (i : Fin k) (x : Fin B.m) (a : x ≠ B.u) (b : x ≠ B.v) :
      C (i,x) = true ∨ ∃ y, C (i,y) = true ∧ B.edge x y = true := by
    rcases cd.2 (i,x) with yes | ⟨⟨j,y⟩,cy,eg⟩
    · exact Or.inl yes
    · rcases eg with ⟨ij,e⟩ | ⟨eq,_⟩ | ⟨eq,_⟩
      · change i = j at ij
        subst j
        exact Or.inr ⟨_,cy,e⟩
      · exact (b eq).elim
      · exact (a eq).elim
  have meets (i : Fin k) : ∃ x, C (i,x) = true := by
    obtain ⟨x,xu,xv⟩ := h.interior
    rcases dom i x xu xv with a|⟨y,b,_⟩
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
  have per (i : Fin k) : Here B (fun x => C (i,x)) :=
    ⟨local_conn B hk C cd.1 h.uv (h.sym _ _ h.uv) i,
     dom i, local_meets_portal B hk C cd.1 meets i⟩
  have p := portal_lower B hk C cd.1 meets
  have s := sum_floor (List.finRange k)
    (fun i => cnt (List.finRange B.m) (fun x => C (i,x)))
    (fun i => (C (i,B.u)).toNat + (C (i,B.v)).toNat)
    n (fun i => h.low _ (per i))
  rw [List.length_finRange] at s
  rw [verts, enumV_cnt, Nat.mul_add]
  omega

theorem upper_ring : ∃ C, CDS (Adj B (k:=k)) C ∧ cnt (verts B k) C = k * (n+2) - 2 := by
  have existsChoice (i : Fin k) := h.choose (ringU i) (ringV i) (portal_nonempty hk i)
  let D := fun i => Classical.choose (existsChoice i)
  have ok (i : Fin k) : Choice B n (ringU i) (ringV i) (D i) :=
    Classical.choose_spec (existsChoice i)
  let C : Fin k × Fin B.m → Bool := fun z => D z.1 z.2
  refine ⟨C, glue_cds B hk C (fun i => (ok i).2.2.1) ?_, ?_⟩
  · intro i hi
    have link := portal_link i hi
    exact ⟨(ok i).2.1.trans link.1, (ok (nxt i)).1.trans link.2⟩
  · rw [verts, enumV_cnt, Nat.mul_add]
    have eq := sum_tight (List.finRange k)
      (fun i => cnt (List.finRange B.m) (fun x => C (i,x)))
      (fun i => (ringU i).toNat + (ringV i).toNat) n (fun i => (ok i).2.2.2)
    rw [List.length_finRange] at eq
    rw [eq]
    have := portal_exact hk
    omega

omit hk in
theorem ring_sym (_hk : 2 ≤ k) : ∀ x y : Fin k × Fin B.m, Adj B x y → Adj B y x := by
  intro x y e
  rcases e with ⟨eq,g⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact Or.inl ⟨eq.symm,h.sym _ _ g⟩
  · exact Or.inr (Or.inr ⟨b,a,c⟩)
  · exact Or.inr (Or.inl ⟨b,a,c⟩)

theorem ring_noLoops : ∀ x : Fin k × Fin B.m, ¬ Adj B x x := by
  intro x e
  rcases e with ⟨_,g⟩ | ⟨_,_,a⟩ | ⟨_,_,a⟩
  · have := h.irr x.2
    simp [this] at g
  · exact nxt_ne hk _ a
  · exact nxt_ne hk _ a

omit h hk in
def ExactLeaves {V : Type} (L : List V) (E : V → V → Prop) (l : Nat) : Prop :=
  (∀ T, SpanningTree E T → leafCount L T ≤ l) ∧
  ∃ T, SpanningTree E T ∧ leafCount L T = l

theorem exact_ring (l : Nat) (big : 3 ≤ k * B.m)
    (ar : l + (k * (n+2) - 2) = k * B.m) :
    ExactLeaves (verts B k) (Adj B) l := by
  have size := order_ring B k
  obtain ⟨up,T,tree,e⟩ := maxLeaves_of_cds (verts B k) (Adj B)
    (enumV_nodup _ (index_nodup B.m)) (enumV_mem _ index_mem)
    (by omega) (ring_sym B n h hk) (ring_noLoops B n h hk)
    _ (lower_ring B n h hk) (upper_ring B n h hk)
  refine ⟨?_,T,tree,by omega⟩
  intro U t
  have := up U t
  omega

end Linial
