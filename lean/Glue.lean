import Layout

/-!
Pass between cuts of the whole graph, cuts of its ring of blocks, and
cuts inside one block. All proofs use only the explicit adjacency rule.
-/
namespace Linial
variable {k : Nat}

private theorem adj_cases {B : Block} {m n : Fin k} {x y : Fin B.m}
    (h : Adj B (m,x) (n,y)) :
    (m = n ∧ B.edge x y = true) ∨
    (x = B.v ∧ y = B.u ∧ nxt m = n) ∨
    (x = B.u ∧ y = B.v ∧ nxt n = m) := h

/-- A global cut induced by a proper block subset must use a cross edge. -/
theorem portal_lower (B : Block) (hk : 2 ≤ k) (C : Fin k × Fin B.m → Bool)
    (cc : Conn (Adj B) C) (meets : ∀ i, ∃ x, C (i,x) = true) :
    2*k ≤ ((List.finRange k).map
      (fun i => (C (i,B.u)).toNat + (C (i,B.v)).toNat)).sum + 2 := by
  apply portal_bound hk (fun i => C (i,B.u)) (fun i => C (i,B.v))
  intro S a b
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  obtain ⟨p, hp⟩ := meets i
  obtain ⟨q, hq⟩ := meets j
  obtain ⟨⟨m,x⟩, ⟨n,y⟩, cx, cy, edge, hx, hy⟩ :=
    cc (fun z => S z.1) ⟨(i,p), hp, hi⟩ ⟨(j,q), hq, hj⟩
  change S m at hx
  change ¬ S n at hy
  rcases adj_cases edge with ⟨e, _⟩ | ⟨ex, ey, e⟩ | ⟨ex, ey, e⟩
  · exact False.elim (hy (e ▸ hx))
  · subst x
    subst y
    subst n
    exact ⟨m, by simp [cx, cy], fun h => hy (h.mp hx)⟩
  · subst x
    subst y
    subst m
    exact ⟨n, by simp [cx, cy], fun h => hy (h.mpr hx)⟩

/-- The cut isolating block i forces a selected portal in that block. -/
theorem local_meets_portal (B : Block) (hk : 2 ≤ k) (C : Fin k × Fin B.m → Bool)
    (cc : Conn (Adj B) C) (meets : ∀ i, ∃ x, C (i,x) = true) (i : Fin k) :
    C (i,B.u) = true ∨ C (i,B.v) = true := by
  obtain ⟨p, hp⟩ := meets i
  obtain ⟨q, hq⟩ := meets (nxt i)
  obtain ⟨⟨m,x⟩, ⟨n,y⟩, cx, _, edge, hx, hy⟩ :=
    cc (fun z => z.1 = i) ⟨(i,p), hp, rfl⟩ ⟨(nxt i,q), hq, nxt_ne hk i⟩
  change m = i at hx
  change n ≠ i at hy
  subst m
  rcases adj_cases edge with ⟨e, _⟩ | ⟨ex, _, _⟩ | ⟨ex, _, _⟩
  · exact False.elim (hy e.symm)
  · exact Or.inr (ex ▸ cx)
  · exact Or.inl (ex ▸ cx)

/-- Restrict connectivity to one block. Give all other blocks the same
side of the cut as a selected portal if the first side has one. When
a crossing enters the block through the other portal, use the portal
edge inside the block. -/
theorem local_conn (B : Block) (hk : 2 ≤ k) (C : Fin k × Fin B.m → Bool)
    (cc : Conn (Adj B) C)
    (uv : B.edge B.u B.v = true) (vu : B.edge B.v B.u = true)
    (i : Fin k) :
    Conn (fun x y => B.edge x y = true) (fun x => C (i,x)) := by
  intro S a b
  obtain ⟨p, hp, sp⟩ := a
  obtain ⟨q, hq, sq⟩ := b
  let P := (C (i,B.u) = true ∧ S B.u) ∨ (C (i,B.v) = true ∧ S B.v)
  let T := fun z : Fin k × Fin B.m => if z.1 = i then S z.2 else P
  have inside (x : Fin B.m) : T (i,x) ↔ S x := by simp [T]
  have outside (j : Fin k) (ne : j ≠ i) (x : Fin B.m) : T (j,x) ↔ P := by
    simp [T, ne]
  obtain ⟨⟨m,x⟩, ⟨n,y⟩, cx, cy, edge, hx, hy⟩ := cc T
    ⟨(i,p), hp, (inside p).mpr sp⟩
    ⟨(i,q), hq, fun h => sq ((inside q).mp h)⟩
  by_cases hm : m = i
  · subst m
    have sx := (inside x).mp hx
    by_cases hn : n = i
    · subst n
      have same : B.edge x y = true := by
        rcases adj_cases edge with ⟨_, h⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
        · exact h
        · exact False.elim (nxt_ne hk i e)
        · exact False.elim (nxt_ne hk i e)
      exact ⟨x, y, cx, cy, same, sx, fun h => hy ((inside y).mpr h)⟩
    · apply False.elim
      apply hy
      apply (outside n hn y).mpr
      rcases adj_cases edge with ⟨e, _⟩ | ⟨ex, _, _⟩ | ⟨ex, _, _⟩
      · exact False.elim (hn e.symm)
      · subst x
        exact Or.inr ⟨cx, sx⟩
      · subst x
        exact Or.inl ⟨cx, sx⟩
  · have selected : P := (outside m hm x).mp hx
    have hn : n = i := by
      apply Classical.byContradiction
      intro ne
      exact hy ((outside n ne y).mpr selected)
    subst n
    have sy : ¬ S y := fun h => hy ((inside y).mpr h)
    rcases adj_cases edge with ⟨e, _⟩ | ⟨_, ey, _⟩ | ⟨_, ey, _⟩
    · exact False.elim (hm e)
    · subst y
      rcases selected with h | h
      · exact False.elim (sy h.2)
      · exact ⟨B.v, B.u, h.1, cy, vu, h.2, sy⟩
    · subst y
      rcases selected with h | h
      · exact ⟨B.u, B.v, h.1, cy, uv, h.2, sy⟩
      · exact False.elim (sy h.2)

/-- Locally connected selections link up through all but the wrap edge. -/
theorem glue_conn (B : Block) (hk : 2 ≤ k) (C : Fin k × Fin B.m → Bool)
    (lc : ∀ i, Conn (fun x y => B.edge x y = true) (fun x => C (i,x)))
    (links : ∀ i : Fin k, i.val + 1 < k →
      C (i,B.v) = true ∧ C (nxt i,B.u) = true) :
    Conn (Adj B) C := by
  intro S a b
  let T := fun i : Fin k => ∃ x, C (i,x) = true ∧ S (i,x)
  let R := fun i : Fin k => ∃ x, C (i,x) = true ∧ ¬ S (i,x)
  by_cases mixed : ∃ i, T i ∧ R i
  · obtain ⟨i, ta, rb⟩ := mixed
    obtain ⟨x, y, cx, cy, exy, sx, sy⟩ := lc i (fun x => S (i,x)) ta rb
    exact ⟨(i,x), (i,y), cx, cy, Or.inl ⟨rfl, exy⟩, sx, sy⟩
  · have uniform (i : Fin k) (x : Fin B.m) (cx : C (i,x) = true) :
        T i ↔ S (i,x) := by
      constructor
      · intro hi
        apply Classical.byContradiction
        exact fun bad => mixed ⟨i, hi, x, cx, bad⟩
      · exact fun sx => ⟨x, cx, sx⟩
    obtain ⟨⟨m,p⟩, cp, sp⟩ := a
    obtain ⟨⟨n,q⟩, cq, sq⟩ := b
    obtain ⟨i, hi, flip⟩ := ring_cross hk T
      ⟨m, (uniform m p cp).mpr sp⟩ ⟨n, fun h => sq ((uniform n q cq).mp h)⟩
    obtain ⟨cv, cu⟩ := links i hi
    have hv := uniform i B.v cv
    have hu := uniform (nxt i) B.u cu
    by_cases side : T i
    · have other : ¬ T (nxt i) := fun bad => flip ⟨fun _ => bad, fun _ => side⟩
      exact ⟨(i,B.v), (nxt i,B.u), cv, cu, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
             hv.mp side, fun bad => other (hu.mpr bad)⟩
    · have other : T (nxt i) := by
        apply Classical.byContradiction
        intro bad
        exact flip ⟨fun t => False.elim (side t), fun t => False.elim (bad t)⟩
      exact ⟨(nxt i,B.u), (i,B.v), cu, cv, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
             hu.mp other, fun bad => side (hv.mpr bad)⟩

theorem glue_cds (B : Block) (hk : 2 ≤ k) (C : Fin k × Fin B.m → Bool)
    (ld : ∀ i, CDS (fun x y => B.edge x y = true) (fun x => C (i,x)))
    (links : ∀ i : Fin k, i.val + 1 < k →
      C (i,B.v) = true ∧ C (nxt i,B.u) = true) :
    CDS (Adj B) C := by
  refine ⟨glue_conn B hk C (fun i => (ld i).1) links, ?_⟩
  intro z
  obtain ⟨i,x⟩ := z
  rcases (ld i).2 x with h | ⟨y, cy, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨(i,y), cy, Or.inl ⟨rfl, e⟩⟩

end Linial
