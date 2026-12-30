import Enum

/-!
The block cycle and its portals. The two endpoints of cross edge i are
v at i and u at nxt i. A connected selection can miss at most one such
edge, by applying a cut to the interval between two missing edges.
-/
namespace Linial
variable {k : Nat}

def nxt (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def prv (i : Fin k) : Fin k :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨k - 1, by omega⟩

theorem nxt_val (i : Fin k) :
    (nxt i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  unfold nxt
  split <;> rfl

theorem prv_val (i : Fin k) :
    (prv i).val = if 0 < i.val then i.val - 1 else k - 1 := by
  unfold prv
  split <;> rfl

theorem nxt_ne (hk : 2 ≤ k) (i : Fin k) : nxt i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  rw [nxt_val] at e
  split at e <;> omega

theorem nxt_prv (i : Fin k) : nxt (prv i) = i := by
  apply Fin.ext
  rw [nxt_val, prv_val]
  by_cases h : 0 < i.val
  · rw [if_pos h]
    split <;> omega
  · rw [if_neg h]
    split <;> omega

theorem prv_nxt (i : Fin k) : prv (nxt i) = i := by
  apply Fin.ext
  rw [prv_val, nxt_val]
  by_cases h : i.val + 1 < k
  · rw [if_pos h]
    split <;> omega
  · rw [if_neg h]
    split <;> omega

/-- Even without the wrap edge, every proper nonempty cut is crossed. -/
theorem ring_cross (hk : 2 ≤ k) (S : Fin k → Prop)
    (a : ∃ i, S i) (b : ∃ i, ¬ S i) :
    ∃ i, i.val + 1 < k ∧ ¬ (S i ↔ S (nxt i)) := by
  apply Classical.byContradiction
  intro no
  have step (i : Fin k) (hi : i.val + 1 < k) : S i ↔ S (nxt i) := by
    apply Classical.byContradiction
    exact fun h => no ⟨i, hi, h⟩
  have base (j : Nat) (hj : j < k) :
      S ⟨0, by omega⟩ ↔ S ⟨j, hj⟩ := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      have link := step ⟨j, by omega⟩ hj
      have e : nxt (⟨j, by omega⟩ : Fin k) = ⟨j+1, hj⟩ := by
        apply Fin.ext
        rw [nxt_val]
        exact if_pos hj
      rw [e] at link
      exact (ih (by omega)).trans link
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  exact hy ((base y.val y.isLt).mp ((base x.val x.isLt).mpr hx))

/-- Apply the cut condition to the blocks strictly after a through b. -/
private theorem interval_cut (active : Fin k → Bool)
    (cuts : ∀ S : Fin k → Prop, (∃ i, S i) → (∃ i, ¬ S i) →
      ∃ i, active i = true ∧ ¬ (S i ↔ S (nxt i)))
    (a b : Fin k) (lt : a.val < b.val) :
    active a = true ∨ active b = true := by
  let S := fun i : Fin k => a.val < i.val ∧ i.val ≤ b.val
  obtain ⟨i, yes, changeSide⟩ := cuts S ⟨b, lt, Nat.le_refl _⟩
    ⟨a, fun h => Nat.lt_irrefl _ h.1⟩
  by_cases ha : i.val = a.val
  · exact Or.inl ((Fin.ext ha : i = a) ▸ yes)
  by_cases hb : i.val = b.val
  · exact Or.inr ((Fin.ext hb : i = b) ▸ yes)
  apply False.elim
  apply changeSide
  unfold S
  rw [nxt_val]
  split <;> constructor <;> intro h <;> constructor <;> omega

theorem inactive_unique (active : Fin k → Bool)
    (cuts : ∀ S : Fin k → Prop, (∃ i, S i) → (∃ i, ¬ S i) →
      ∃ i, active i = true ∧ ¬ (S i ↔ S (nxt i)))
    (a b : Fin k) (ha : active a ≠ true) (hb : active b ≠ true) :
    a = b := by
  by_cases lt : a.val < b.val
  · exact False.elim ((interval_cut active cuts a b lt).elim ha hb)
  by_cases gt : b.val < a.val
  · exact False.elim ((interval_cut active cuts b a gt).elim hb ha)
  exact Fin.ext (by omega)

private theorem total_all (p : Fin k → Bool) (xs : List (Fin k))
    (all : ∀ i ∈ xs, p i = true) :
    (xs.map (fun i => (p i).toNat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := all x (by simp)
    have t := ih (fun i hi => all i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, h, t]
    change 1 + xs.length = xs.length + 1
    omega

private theorem total_except (p : Fin k → Bool) (a : Fin k)
    (rest : ∀ i, i ≠ a → p i = true)
    (xs : List (Fin k)) (nd : xs.Nodup) (mem : a ∈ xs) :
    (xs.map (fun i => (p i).toNat)).sum + 1 = xs.length + (p a).toNat := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨out, nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp mem with e | h
    · subst x
      have t := total_all p xs (fun i hi => rest i (by
        intro eq
        subst i
        exact out hi))
      omega
    · have hx : x ≠ a := fun eq => out (eq.symm ▸ h)
      have t := ih nd' h
      rw [rest x hx]
      change 1 + (xs.map (fun i => (p i).toNat)).sum + 1 = _
      omega

private theorem except_one (p : Fin k → Bool) (a : Fin k)
    (rest : ∀ i, i ≠ a → p i = true) :
    ((List.finRange k).map (fun i => (p i).toNat)).sum + 1 =
      k + (p a).toNat := by
  have h := total_except p a rest (List.finRange k)
    (index_nodup k) (index_mem a)
  simpa using h

private theorem split_count (xs : List (Fin k)) (u v : Fin k → Bool) :
    (xs.map (fun i => (u i).toNat + (v i).toNat)).sum =
    (xs.map (fun i => (u i).toNat)).sum + (xs.map (fun i => (v i).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- At most one missing cross edge means at most two missing portals. -/
theorem portal_bound (hk : 2 ≤ k) (u v : Fin k → Bool)
    (h : ∀ S : Fin k → Prop, (∃ i, S i) → (∃ i, ¬ S i) →
      ∃ i, (v i && u (nxt i)) = true ∧ ¬ (S i ↔ S (nxt i))) :
    2*k ≤ ((List.finRange k).map (fun i => (u i).toNat + (v i).toNat)).sum + 2 := by
  let active := fun i => v i && u (nxt i)
  have ha : ∃ a : Fin k, ∀ i, i ≠ a → active i = true := by
    by_cases miss : ∃ a, active a ≠ true
    · obtain ⟨a, hfail⟩ := miss
      refine ⟨a, fun i different => ?_⟩
      apply Classical.byContradiction
      exact fun bad => different (inactive_unique active h i a bad hfail)
    · exact ⟨⟨0, by omega⟩, fun i _ =>
        Classical.byContradiction (fun bad => miss ⟨i, bad⟩)⟩
  obtain ⟨a, covers⟩ := ha
  have goodAt (i : Fin k) (hi : i ≠ a) : v i = true ∧ u (nxt i) = true := by
    simpa [active] using covers i hi
  have tv := except_one v a (fun i hi => (goodAt i hi).1)
  have tu := except_one u (nxt a) (fun i hi => by
    have diff : prv i ≠ a := by
      intro he
      apply hi
      rw [← he, nxt_prv]
    have good := (goodAt (prv i) diff).2
    rw [nxt_prv] at good
    exact good)
  rw [split_count]
  omega

/-- Retain all cross edges except the wrap edge. -/
def ringU (i : Fin k) : Bool := decide (0 < i.val)
def ringV (i : Fin k) : Bool := decide (i.val + 1 < k)

theorem portal_nonempty (hk : 2 ≤ k) (i : Fin k) :
    ringU i = true ∨ ringV i = true := by
  simp only [ringU, ringV, decide_eq_true_eq]
  omega

theorem portal_link (i : Fin k) (hi : i.val + 1 < k) :
    ringV i = true ∧ ringU (nxt i) = true := by
  simp only [ringU, ringV, decide_eq_true_eq, nxt_val, if_pos hi]
  omega

theorem portal_exact (hk : 2 ≤ k) :
    ((List.finRange k).map (fun i => (ringU i).toNat + (ringV i).toNat)).sum + 2 =
      2*k := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k-1, by omega⟩
  have hu := except_one ringU a (fun i hi => by
    simp only [ringU, decide_eq_true_eq]
    have ne : i.val ≠ 0 := fun e => hi (Fin.ext e)
    omega)
  have hv := except_one ringV b (fun i hi => by
    simp only [ringV, decide_eq_true_eq]
    have ne : i.val ≠ k-1 := fun e => hi (Fin.ext e)
    omega)
  have za : ringU a = false := by simp [ringU, a]
  have zb : ringV b = false := by
    simp only [ringV, b, decide_eq_false_iff_not]
    omega
  rw [za] at hu
  rw [zb] at hv
  change _ = k + 0 at hu
  change _ = k + 0 at hv
  rw [split_count]
  omega

end Linial
