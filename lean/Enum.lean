import Basic

/-! Enumeration of all pairs (block number, local vertex), with no repeats. -/
namespace Linial
variable {V : Type} {k : Nat}

theorem index_mem (i : Fin k) : i ∈ List.finRange k := by
  have lt : i.val < (List.finRange k).length := by simp
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val, lt, ?_⟩
  apply Fin.ext
  simp

private theorem indexed_nodup (xs : List (Fin k)) (start : Nat)
    (pos : ∀ i (h : i < xs.length), (xs[i]).val = start + i) : xs.Nodup := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    have first : x.val = start := by simpa using pos 0 (by simp)
    have tailPos (i : Nat) (h : i < xs.length) :
        (xs[i]).val = (start + 1) + i := by
      have e := pos (i+1) (by simpa using h)
      rw [List.getElem_cons_succ] at e
      omega
    refine ⟨?_, ih (start+1) tailPos⟩
    intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have b := tailPos i hi
    rw [eq] at b
    omega

theorem index_nodup (k : Nat) : (List.finRange k).Nodup := by
  apply indexed_nodup _ 0
  intro i hi
  simp

def enumV (L : List V) : List (Fin k × V) :=
  (List.finRange k).flatMap (fun i => L.map (fun x => (i, x)))

private theorem row_nodup (i : Fin k) (L : List V) (nd : L.Nodup) :
    (L.map (fun x => (i,x))).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨out, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih nd'⟩
    intro mem
    obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
    have ey : y = x := congrArg Prod.snd e
    exact out (ey ▸ hy)

private theorem nodup_concat (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup)
    (disj : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨out, nd'⟩ := List.nodup_cons.mp hx
    rw [List.cons_append]
    apply List.nodup_cons.mpr
    constructor
    · intro contra
      exact (List.mem_append.mp contra).elim out (disj x (by simp))
    · exact ih nd' (fun a ha => disj a (by simp [ha]))

private theorem rows_nodup (L : List V) (nd : L.Nodup)
    (xs : List (Fin k)) (ok : xs.Nodup) :
    (xs.flatMap (fun i => L.map (fun x => (i, x)))).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨out, ok'⟩ := List.nodup_cons.mp ok
    rw [List.flatMap_cons]
    apply nodup_concat _ _ (row_nodup i L nd) (ih ok')
    intro z first rest
    obtain ⟨x, _, ex⟩ := List.mem_map.mp first
    obtain ⟨j, hj, mem⟩ := List.mem_flatMap.mp rest
    obtain ⟨y, _, ey⟩ := List.mem_map.mp mem
    have e : j = i := congrArg Prod.fst (ey.trans ex.symm)
    exact out (e ▸ hj)

theorem enumV_nodup (L : List V) (nd : L.Nodup) :
    (enumV (k:=k) L).Nodup :=
  rows_nodup L nd _ (index_nodup k)

theorem enumV_mem (L : List V) (all : ∀ v, v ∈ L) (z : Fin k × V) :
    z ∈ enumV L := by
  obtain ⟨i, x⟩ := z
  exact List.mem_flatMap.mpr ⟨i, index_mem i, List.mem_map.mpr ⟨x, all x, rfl⟩⟩

private theorem rows_length (L : List V) (xs : List (Fin k)) :
    (xs.flatMap (fun i => L.map (fun x => (i, x)))).length =
      xs.length * L.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.succ_mul]
    omega

theorem enumV_length (L : List V) :
    (enumV (k:=k) L).length = k * L.length := by
  simpa [enumV] using rows_length L (List.finRange k)

private theorem cnt_concat (xs ys : List V) (C : V → Bool) :
    cnt (xs ++ ys) C = cnt xs C + cnt ys C := by
  induction xs with
  | nil => simp [cnt]
  | cons x xs ih =>
    unfold cnt at *
    simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem cnt_row (L : List V) (i : Fin k) (C : Fin k × V → Bool) :
    cnt (L.map (fun x => (i,x))) C = cnt L (fun x => C (i,x)) := by
  simp [cnt, List.map_map, Function.comp_def]

private theorem cnt_rows (L : List V) (xs : List (Fin k)) (C : Fin k × V → Bool) :
    cnt (xs.flatMap (fun i => L.map (fun x => (i, x)))) C =
      (xs.map (fun i => cnt L (fun x => C (i,x)))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons, cnt_concat, cnt_row, ih, List.map_cons, List.sum_cons]

theorem enumV_cnt (L : List V) (C : Fin k × V → Bool) :
    cnt (enumV L) C =
      ((List.finRange k).map (fun i => cnt L (fun x => C (i,x)))).sum :=
  cnt_rows L (List.finRange k) C

end Linial
