import Basic

/-!
# Finite certificates for domination and connectivity

All witnesses use ordinary recursive booleans. A positive bounded search
certifies a path in the selected vertices. No completeness assertion or
upper bound on the diameter is needed to turn the certificate into Conn.
-/
namespace Linial
variable {V : Type}

def hits (L : List V) (E : V → V → Bool) (C : V → Bool) (x : V) : Bool :=
  C x || L.any (fun y => C y && E x y)

theorem hits_iff (L : List V) (full : ∀ x, x ∈ L)
    (E : V → V → Bool) (C : V → Bool) (x : V) :
    hits L E C x = true ↔ C x = true ∨ ∃ y, C y = true ∧ E x y = true := by
  simp [hits, List.any_eq_true, full]

variable [DecidableEq V]

/-- Reach the selected vertex r from x in at most n steps. The guard
on y avoids a recursive search through an unselected neighbor. -/
def via (L : List V) (E : V → V → Bool) (C : V → Bool) (r x : V) : Nat → Bool
  | 0 => decide (x = r) && C x
  | n+1 => via L E C r x n ||
      (C x && L.any (fun y => E x y && (C y && via L E C r y n)))

theorem via_conn (L : List V) (E : V → V → Bool) (C : V → Bool)
    (r : V) (n : Nat) (sym : ∀ x y, E x y = true → E y x = true)
    (good : ∀ x, C x = true → via L E C r x n = true) :
    Conn (fun x y => E x y = true) C := by
  rintro S ⟨a, ca, sa⟩ ⟨b, cb, sb⟩
  apply Classical.byContradiction
  intro none
  have stay (x y : V) (cx : C x = true) (cy : C y = true)
      (edge : E x y = true) : S x ↔ S y := by
    constructor
    · intro sx
      exact Classical.byContradiction (fun ny => none ⟨x,y,cx,cy,edge,sx,ny⟩)
    · intro sy
      exact Classical.byContradiction (fun nx => none ⟨y,x,cy,cx,sym x y edge,sy,nx⟩)
  have same (m : Nat) (x : V) (h : via L E C r x m = true) : S x ↔ S r := by
    induction m generalizing x with
    | zero =>
      simp only [via, Bool.and_eq_true, decide_eq_true_eq] at h
      exact iff_of_eq (congrArg S h.1)
    | succ m ih =>
      rw [via, Bool.or_eq_true] at h
      rcases h with prev | step
      · exact ih x prev
      · simp only [Bool.and_eq_true, List.any_eq_true] at step
        obtain ⟨cx, y, _, edge, cy, path⟩ := step
        exact (stay x y cx cy edge).trans (ih y path)
  exact sb ((same n b (good b cb)).mpr ((same n a (good a ca)).mp sa))

/-- A bounded search plus the list of closed-neighborhood checks prove
connected domination for the underlying relation. -/
theorem check_cds (L : List V) (full : ∀ x, x ∈ L)
    (E : V → V → Bool) (C : V → Bool) (r : V) (n : Nat)
    (sym : ∀ x y, E x y = true → E y x = true)
    (dom : ∀ x, hits L E C x = true)
    (good : ∀ x, C x = true → via L E C r x n = true) :
    CDS (fun x y => E x y = true) C :=
  ⟨via_conn L E C r n sym good, fun x => (hits_iff L full E C x).mp (dom x)⟩

end Linial
