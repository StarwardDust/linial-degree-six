import Layout

/-!
Each internal neighbour is counted in the vertex's own row. A portal has
one additional neighbour, in a different row, even when the ring has size two.
-/
namespace Linial

noncomputable def degree {V : Type} (L : List V) (E : V → V → Prop) (x : V) : Nat := by
  classical
  exact cnt L (fun y => decide (E x y))

private theorem sum_vanish {V : Type} (L : List V) (f : V → Nat)
    (hz : ∀ y ∈ L, f y = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    have head := hz y (by simp)
    have tail := ih (fun z h => hz z (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.sum_cons, head, tail]

private theorem sum_supported_at {V : Type} (L : List V) (nd : L.Nodup)
    (a : V) (mem : a ∈ L) (f : V → Nat) (hz : ∀ y, y ≠ a → f y = 0) :
    (L.map f).sum = f a := by
  induction L with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨out, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · subst y
      have tail := sum_vanish ys f (fun z hm => hz z (by
        intro he
        subst z
        exact out hm))
      rw [tail, Nat.add_zero]
    · have ne : y ≠ a := fun e => out (e.symm ▸ h)
      rw [hz y ne, Nat.zero_add, ih nd' h]

private theorem add_disjoint_counts {V : Type} (L : List V) (A B D : V → Bool)
    (union : ∀ y, D y = true ↔ A y = true ∨ B y = true)
    (disj : ∀ y, A y = true → B y = true → False) :
    cnt L D = cnt L A + cnt L B := by
  unfold cnt
  induction L with
  | nil => rfl
  | cons y ys ih =>
    have pt : (D y).toNat = (A y).toNat + (B y).toNat := by
      have u := union y
      have d := disj y
      cases ha : A y <;> cases hb : B y <;> cases hd : D y <;>
        simp [ha, hb, hd, Bool.toNat] at u d ⊢
    simp only [List.map_cons, List.sum_cons, pt, ih]
    omega

theorem deg_ring (B : Block) {k : Nat} (hk : 2 ≤ k) (x : Fin k × Fin B.m) :
    degree (enumV (List.finRange B.m)) (Adj B) x = localDeg B x.2 := by
  classical
  let L := enumV (k := k) (List.finRange B.m)
  have nd : L.Nodup := enumV_nodup _ (index_nodup _)
  have full : ∀ y, y ∈ L := enumV_mem _ index_mem
  let inside := fun y : Fin k × Fin B.m => decide (x.1 = y.1 ∧ B.edge x.2 y.2 = true)
  let outside := fun y : Fin k × Fin B.m => decide
    ((x.2 = B.v ∧ y.2 = B.u ∧ nxt x.1 = y.1) ∨
     (x.2 = B.u ∧ y.2 = B.v ∧ nxt y.1 = x.1))
  have joined : degree L (Adj B) x = cnt L inside + cnt L outside := by
    unfold degree
    apply add_disjoint_counts
    · intro y
      simp only [inside, outside, Adj, decide_eq_true_eq]
    · intro y hi ho
      obtain ⟨e, _⟩ := of_decide_eq_true hi
      rcases of_decide_eq_true ho with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact nxt_ne hk x.1 (h.trans e.symm)
      · exact nxt_ne hk y.1 (h.trans e)
  have intCount : cnt L inside = cnt (List.finRange B.m) (B.edge x.2) := by
    unfold L
    rw [enumV_cnt, sum_supported_at _ (index_nodup k) x.1 (index_mem x.1)]
    · simp [inside]
    · intro i hi
      unfold cnt
      apply sum_vanish
      intro y _
      simp [inside, Ne.symm hi, Bool.toNat]
  have extCount : cnt L outside = (decide (x.2 = B.u ∨ x.2 = B.v)).toNat := by
    unfold cnt
    by_cases hu : x.2 = B.u
    · have hv : x.2 ≠ B.v := fun h => B.diff (hu.symm.trans h)
      let p := (prv x.1, B.v)
      rw [sum_supported_at L nd p (full p)]
      · simp [outside, hu, p, nxt_prv]
      · intro y ne
        have h : outside y ≠ true := by
          intro hy
          rcases of_decide_eq_true hy with ⟨e, _, _⟩ | ⟨_, v, s⟩
          · exact hv e
          · apply ne
            apply Prod.ext
            · exact (prv_nxt y.1).symm.trans (congrArg prv s)
            · exact v
        cases e : outside y
        · rfl
        · exact False.elim (h e)
    by_cases hv : x.2 = B.v
    · let p := (nxt x.1, B.u)
      rw [sum_supported_at L nd p (full p)]
      · simp [outside, hv, p]
      · intro y ne
        have h : outside y ≠ true := by
          intro hy
          rcases of_decide_eq_true hy with ⟨_, u, s⟩ | ⟨e, _, _⟩
          · exact ne (Prod.ext s.symm u)
          · exact hu e
        cases e : outside y
        · rfl
        · exact False.elim (h e)
    have hzero := sum_vanish L (fun y => (outside y).toNat) (by
      intro y _
      simp [outside, hu, hv, Bool.toNat])
    rw [hzero]
    simp [hu, hv, Bool.toNat]
  rw [intCount, extCount] at joined
  exact joined

end Linial
