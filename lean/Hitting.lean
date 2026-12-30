import Basic

/-!
A hitting-set lower-bound checker. To hit the first clause, some element
of it must be chosen. Try every such choice, discarding the clauses it hits.
A successful check means that every solution uses at least n vertices.
-/
namespace Linial
variable {V : Type}

theorem cnt_app (A B : List V) (C : V → Bool) :
    cnt (A ++ B) C = cnt A C + cnt B C := by
  induction A with
  | nil => simp [cnt]
  | cons a A ih =>
    unfold cnt at *
    simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

/-- Remove one selected occurrence while keeping every other vertex.
This needs no hypothesis on repetitions in the enumeration. -/
private theorem remove_selected (L : List V) (C : V → Bool) (x : V)
    (hx : x ∈ L) (sel : C x = true) :
    ∃ L' : List V, cnt L C = cnt L' C + 1 ∧ ∀ y ∈ L, y ≠ x → y ∈ L' := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rcases List.mem_cons.mp hx with eq | mem
    · subst z
      refine ⟨L, ?_, ?_⟩
      · unfold cnt
        rw [List.map_cons, List.sum_cons, sel]
        exact Nat.add_comm 1 _
      · intro y hy ne
        exact (List.mem_cons.mp hy).resolve_left ne
    · obtain ⟨L', drop, keep⟩ := ih mem
      refine ⟨z :: L', ?_, ?_⟩
      · unfold cnt at drop ⊢
        simp only [List.map_cons, List.sum_cons, drop, Nat.add_assoc]
      · intro y hy ne
        apply List.mem_cons.mpr
        rcases List.mem_cons.mp hy with h | h
        · exact Or.inl h
        · exact Or.inr (keep y h ne)

variable [DecidableEq V]

def enough : Nat → List (List V) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, xs :: cs =>
      xs.all (fun x => enough n (cs.filter (fun ys => !(ys.contains x))))

theorem enough_sound (L : List V) (C : V → Bool) (n : Nat) (cs : List (List V))
    (h : enough n cs = true)
    (hit : ∀ xs ∈ cs, ∃ x ∈ xs, x ∈ L ∧ C x = true) :
    n ≤ cnt L C := by
  induction n generalizing L cs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases cs with
    | nil => simp [enough] at h
    | cons xs cs =>
      obtain ⟨x, inHead, inL, sel⟩ := hit xs (by simp)
      obtain ⟨L', drop, keep⟩ := remove_selected L C x inL sel
      rw [enough] at h
      have branch := List.all_eq_true.mp h x inHead
      rw [drop]
      apply Nat.succ_le_succ
      apply ih L' _ branch
      intro ys hy
      obtain ⟨inTail, miss⟩ := List.mem_filter.mp hy
      obtain ⟨y, hy', hm, yes⟩ := hit ys (List.mem_cons_of_mem _ inTail)
      refine ⟨y, hy', keep y hm ?_, yes⟩
      intro eq
      subst y
      have present : ys.contains x = true := by simpa using hy'
      rw [present] at miss
      cases miss

end Linial
