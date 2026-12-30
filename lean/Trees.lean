import Basic

/-!
# Connected domination and spanning trees

The input graph is a symmetric, loopless relation on a finite vertex type.
A spanning tree is defined as an inclusion-minimal connected undirected
spanning subgraph. Both directions below use connectivity by cuts.
-/

namespace Linial
variable {V : Type}

/-- A leaf has exactly one neighbor. -/
def IsLeaf (T : V → V → Prop) (x : V) : Prop :=
  ∃ y, T x y ∧ ∀ z, T x z → z = y

noncomputable def indicator (P : V → Prop) : V → Bool := by
  classical
  exact fun x => decide (P x)

theorem indicator_iff {P : V → Prop} {x : V} : indicator P x = true ↔ P x := by
  classical
  simp [indicator]

noncomputable def leafCount (L : List V) (T : V → V → Prop) : Nat :=
  cnt L (indicator (IsLeaf T))

/-- Minimal connected spanning subgraph, with both orientations of each edge. -/
def SpanningTree (E T : V → V → Prop) : Prop :=
  (∀ x y, T x y → E x y) ∧
  (∀ x y, T x y → T y x) ∧
  Conn T (fun _ => true) ∧
  ∀ F : V → V → Prop, (∀ x y, F x y → T x y) →
    (∀ x y, F x y → F y x) → Conn F (fun _ => true) → ∀ x y, T x y → F x y

private theorem step_cnt (x : V) (L : List V) (C : V → Bool) :
    cnt (x :: L) C = (C x).toNat + cnt L C := by
  simp [cnt]

private theorem count_none (L : List V) (P : V → Prop) :
    cnt L (indicator P) = 0 ↔ ∀ x, x ∈ L → ¬ P x := by
  classical
  induction L with
  | nil => simp [cnt]
  | cons a L ih =>
    rw [step_cnt]
    by_cases h : P a
    · have hd : indicator P a = true := indicator_iff.mpr h
      rw [hd]
      constructor
      · change 1 + cnt L (indicator P) = 0 → _
        intro impossible
        omega
      · intro all
        exact False.elim (all a (by simp) h)
    · have hd : indicator P a = false := by simp [indicator, h]
      rw [hd]
      change 0 + cnt L (indicator P) = 0 ↔ _
      rw [Nat.zero_add, ih]
      constructor
      · intro all x mem
        rcases List.mem_cons.mp mem with eq | tail
        · exact eq.symm ▸ h
        · exact all x tail
      · exact fun all x mem => all x (List.mem_cons_of_mem _ mem)

private theorem count_one (L : List V) (nd : L.Nodup) (P : V → Prop) :
    cnt L (indicator P) = 1 ↔ ∃ x, x ∈ L ∧ P x ∧ ∀ y, y ∈ L → P y → y = x := by
  classical
  induction L with
  | nil => simp [cnt]
  | cons a L ih =>
    obtain ⟨out, nt⟩ := List.nodup_cons.mp nd
    rw [step_cnt]
    by_cases h : P a
    · rw [show indicator P a = true from indicator_iff.mpr h]
      change 1 + cnt L (indicator P) = 1 ↔ _
      constructor
      · intro total
        have zero : cnt L (indicator P) = 0 := by omega
        refine ⟨a, by simp, h, ?_⟩
        intro y mem py
        rcases List.mem_cons.mp mem with eq | tail
        · exact eq
        · exact False.elim ((count_none L P).mp zero y tail py)
      · rintro ⟨x, _, _, uniq⟩
        have ax := uniq a (by simp) h
        have zero : cnt L (indicator P) = 0 := by
          apply (count_none L P).mpr
          intro y mem py
          have ya := (uniq y (List.mem_cons_of_mem a mem) py).trans ax.symm
          exact out (ya ▸ mem)
        omega
    · have hd : indicator P a = false := by simp [indicator, h]
      rw [hd]
      change 0 + cnt L (indicator P) = 1 ↔ _
      rw [Nat.zero_add, ih nt]
      constructor
      · rintro ⟨x, mem, px, uniq⟩
        refine ⟨x, List.mem_cons_of_mem _ mem, px, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with eq | tail
        · exact False.elim (h (eq ▸ py))
        · exact uniq y tail py
      · rintro ⟨x, mem, px, uniq⟩
        have hx : x ∈ L := (List.mem_cons.mp mem).resolve_left (fun eq => h (eq ▸ px))
        exact ⟨x,hx,px,fun y hy => uniq y (List.mem_cons_of_mem _ hy)⟩

/-- A unique neighbor means degree one when calculated on the vertex list. -/
theorem isLeaf_iff_neighborCount (L : List V) (nd : L.Nodup)
    (full : ∀ x, x ∈ L) (T : V → V → Prop) (v : V) :
    IsLeaf T v ↔ cnt L (indicator (T v)) = 1 := by
  rw [count_one L nd]
  constructor
  · rintro ⟨x, e, uniq⟩
    exact ⟨x, full x, e, fun y _ => uniq y⟩
  · rintro ⟨x, _, e, uniq⟩
    exact ⟨x, e, fun y => uniq y (full y)⟩

private theorem mono_cnt (L : List V) {C D : V → Bool}
    (h : ∀ x, C x = true → D x = true) : cnt L C ≤ cnt L D := by
  induction L with
  | nil => simp [cnt]
  | cons x L ih =>
    rw [step_cnt, step_cnt]
    refine Nat.add_le_add ?_ ih
    cases c : C x with
    | false => exact Nat.zero_le _
    | true => exact Nat.le_of_eq (congrArg Bool.toNat (h x c).symm)

private theorem lt_cnt (L : List V) {C D : V → Bool}
    (h : ∀ x, C x = true → D x = true)
    {z : V} (hz : z ∈ L) (hc : C z ≠ true) (hd : D z = true) :
    cnt L C < cnt L D := by
  induction L with
  | nil => simp at hz
  | cons x L ih =>
    rw [step_cnt, step_cnt]
    rcases List.mem_cons.mp hz with e | mem
    · subst x
      have hf : C z = false := by
        cases cz : C z
        · rfl
        · exact False.elim (hc cz)
      rw [hf, hd]
      have le := mono_cnt L h
      change 0 + cnt L C < 1 + cnt L D
      omega
    · have lt := ih mem
      have le : (C x).toNat ≤ (D x).toNat := by
        cases c : C x with
        | false => exact Nat.zero_le _
        | true => exact Nat.le_of_eq (congrArg Bool.toNat (h x c).symm)
      omega

private theorem cnt_compl (L : List V) (P : V → Prop) :
    cnt L (indicator P) + cnt L (indicator (fun x => ¬ P x)) = L.length := by
  classical
  induction L with
  | nil => simp [cnt]
  | cons x L ih =>
    rw [step_cnt, step_cnt, List.length_cons]
    have e : (indicator P x).toNat + (indicator (fun y => ¬ P y) x).toNat = 1 := by
      by_cases h : P x <;> simp [indicator, h]
    omega

private theorem outside_two (L : List V) (nd : L.Nodup) (big : 3 ≤ L.length)
    (x y : V) : ∃ z, z ≠ x ∧ z ≠ y := by
  classical
  match L with
  | [] => simp at big
  | [_] => simp at big
  | [_, _] => simp at big
  | a :: b :: c :: l =>
    have ab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have ac : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have bc : b ≠ c := fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
    by_cases ax : a = x
    · subst x
      by_cases by' : b = y
      · subst y
        exact ⟨c, Ne.symm ac, Ne.symm bc⟩
      · exact ⟨b, Ne.symm ab, by'⟩
    · by_cases ay : a = y
      · subst y
        by_cases bx : b = x
        · subst x
          exact ⟨c, Ne.symm bc, Ne.symm ac⟩
        · exact ⟨b, bx, Ne.symm ab⟩
      · exact ⟨a, ax, ay⟩

private theorem same_neighbor {T : V → V → Prop} {x y z : V}
    (h : IsLeaf T x) (hy : T x y) (hz : T x z) : y = z := by
  obtain ⟨_, _, unique⟩ := h
  exact (unique y hy).trans (unique z hz).symm

private theorem leaf_neighbor (L : List V) (nd : L.Nodup) (big : 3 ≤ L.length)
    {T : V → V → Prop} (symm : ∀ x y, T x y → T y x)
    (conn : Conn T (fun _ => true))
    {x y : V} (edge : T x y) (hx : IsLeaf T x) : ¬ IsLeaf T y := by
  intro hy
  obtain ⟨z, zx, zy⟩ := outside_two L nd big x y
  obtain ⟨u,v,_,_,uv,hu,hv⟩ := conn (fun w => w = x ∨ w = y)
    ⟨x, rfl, Or.inl rfl⟩ ⟨z, rfl, fun h => h.elim zx zy⟩
  apply hv
  rcases hu with e | e
  · subst u
    exact Or.inr (same_neighbor hx uv edge)
  · subst u
    exact Or.inl (same_neighbor hy uv (symm x y edge))

/-- The non-leaves of any connected undirected spanning subgraph form
a connected dominating set in the ambient graph. No minimality needed. -/
theorem nonleaves_cds (L : List V) (nd : L.Nodup) (big : 3 ≤ L.length)
    {E T : V → V → Prop} (sub : ∀ x y, T x y → E x y)
    (symm : ∀ x y, T x y → T y x) (conn : Conn T (fun _ => true)) :
    CDS E (indicator (fun x => ¬ IsLeaf T x)) := by
  classical
  constructor
  · intro S hS hN
    obtain ⟨a, ha, sa⟩ := hS
    obtain ⟨b, hb, sb⟩ := hN
    have na : ¬ IsLeaf T a := indicator_iff.mp ha
    have nb : ¬ IsLeaf T b := indicator_iff.mp hb
    -- Move each leaf to the same side of the cut as its sole neighbor.
    let R := fun x => (¬ IsLeaf T x ∧ S x) ∨
      (IsLeaf T x ∧ ∃ y, T x y ∧ S y)
    have ra : R a := Or.inl ⟨na, sa⟩
    have rb : ¬ R b := by
      intro h
      exact h.elim (fun p => sb p.2) (fun p => nb p.1)
    obtain ⟨x,y,_,_,e,rx,ry⟩ := conn R ⟨a,rfl,ra⟩ ⟨b,rfl,rb⟩
    rcases rx with ⟨nx, sx⟩ | ⟨lx, z, xz, sz⟩
    · have ny : ¬ IsLeaf T y := fun ly =>
        ry (Or.inr ⟨ly, x, symm x y e, sx⟩)
      exact ⟨x,y, indicator_iff.mpr nx, indicator_iff.mpr ny,
        sub x y e, sx, fun sy => ry (Or.inl ⟨ny, sy⟩)⟩
    · have ny := leaf_neighbor L nd big symm conn e lx
      have sy : S y := (same_neighbor lx xz e) ▸ sz
      exact False.elim (ry (Or.inl ⟨ny, sy⟩))
  · intro x
    by_cases lx : IsLeaf T x
    · obtain ⟨y, e, unique⟩ := lx
      exact Or.inr ⟨y, indicator_iff.mpr (leaf_neighbor L nd big symm conn e
        ⟨y, e, unique⟩), sub x y e⟩
    · exact Or.inl (indicator_iff.mpr lx)

/-- Every spanning tree upper bound follows already from a lower bound on
the size of connected dominating sets. -/
theorem leaves_le_of_cds (L : List V) (E : V → V → Prop)
    (nd : L.Nodup) (big : 3 ≤ L.length)
    (d : Nat) (lb : ∀ C, CDS E C → d ≤ cnt L C) :
    ∀ T, SpanningTree E T → leafCount L T + d ≤ L.length := by
  intro T tree
  have lower := lb _ (nonleaves_cds L nd big tree.1 tree.2.1 tree.2.2.1)
  unfold leafCount
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) lower) (Nat.le_of_eq (cnt_compl L (IsLeaf T)))

private theorem least_weight {A : Type} (m : A → Nat) (good : A → Prop)
    (x : A) (hx : good x) : ∃ y, good y ∧ ∀ z, good z → m y ≤ m z := by
  classical
  suffices ∀ n : Nat, ∀ w, good w → m w ≤ n → ∃ y, good y ∧ ∀ z, good z → m y ≤ m z by
    exact this (m x) x hx (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hw h
    exact ⟨w, hw, fun z _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ n ih =>
    intro w hw h
    by_cases h' : ∃ z, good z ∧ m z < m w
    · obtain ⟨z, hz, l⟩ := h'
      exact ih z hz (by omega)
    · refine ⟨w, hw, ?_⟩
      intro z hz
      exact Nat.le_of_not_gt (fun l => h' ⟨z,hz,l⟩)

private theorem take_tree (L : List V) (full : ∀ x, x ∈ L) (H : V → V → Prop)
    (hs : ∀ x y, H x y → H y x) (hc : Conn H (fun _ => true)) :
    ∃ T, SpanningTree H T := by
  classical
  let pairs := L.flatMap (fun x => L.map (fun y => (x,y)))
  let edgeSet := fun (F : V → V → Prop) => indicator (fun p : V × V => F p.1 p.2)
  let good := fun F : V → V → Prop =>
    (∀ x y, F x y → H x y) ∧ (∀ x y, F x y → F y x) ∧ Conn F (fun _ => true)
  obtain ⟨T, ⟨sub, symm, conn⟩, minimal⟩ :=
    least_weight (fun F => cnt pairs (edgeSet F)) good H ⟨fun _ _ e => e, hs, hc⟩
  refine ⟨T, sub, symm, conn, ?_⟩
  intro F ft fs fc x y xy
  apply Classical.byContradiction
  intro missing
  have lo : cnt pairs (edgeSet T) ≤ cnt pairs (edgeSet F) :=
    minimal F ⟨fun u v e => sub u v (ft u v e), fs, fc⟩
  have mem : (x,y) ∈ pairs := by
    exact List.mem_flatMap.mpr ⟨x, full x, List.mem_map.mpr ⟨y, full y, rfl⟩⟩
  have smaller : cnt pairs (edgeSet F) < cnt pairs (edgeSet T) := by
    refine lt_cnt pairs ?_ mem ?_ ?_
    · intro p h
      apply indicator_iff.mpr
      exact ft _ _ (indicator_iff.mp h)
    · intro h
      exact missing (indicator_iff.mp h)
    · exact indicator_iff.mpr xy
  exact Nat.not_lt_of_ge lo smaller

/-- Choose one edge from each outside vertex to the dominating set. The
designated edges are the only ones incident to the outside in H. They must
remain when we thin H down to an inclusion-minimal connected subgraph. -/
theorem tree_of_cds (L : List V) (full : ∀ x, x ∈ L)
    (E : V → V → Prop) (symm : ∀ x y, E x y → E y x)
    (C : V → Bool) (cd : CDS E C) :
    ∃ T, SpanningTree E T ∧ L.length ≤ leafCount L T + cnt L C := by
  classical
  have choices : ∀ x, ∃ y, C y = true ∧ (C x = true → y = x) ∧
      (C x ≠ true → E x y) := by
    intro x
    by_cases h : C x = true
    · exact ⟨x, h, fun _ => rfl, fun n => False.elim (n h)⟩
    · obtain ⟨y, cy, e⟩ := (cd.2 x).resolve_left h
      exact ⟨y, cy, fun p => False.elim (h p), fun _ => e⟩
  let f := fun x => Classical.choose (choices x)
  have cf : ∀ x, C (f x) = true := fun x => (Classical.choose_spec (choices x)).1
  have fixed : ∀ x, C x = true → f x = x :=
    fun x => (Classical.choose_spec (choices x)).2.1
  have attach : ∀ x, C x ≠ true → E x (f x) :=
    fun x => (Classical.choose_spec (choices x)).2.2
  let H : V → V → Prop := fun x y => E x y ∧
    (C x = true ∧ C y = true ∨ C x ≠ true ∧ y = f x ∨ C y ≠ true ∧ x = f y)
  have hs : ∀ x y, H x y → H y x := by
    rintro x y ⟨e, h⟩
    refine ⟨symm x y e, ?_⟩
    rcases h with a | a | a
    · exact Or.inl ⟨a.2, a.1⟩
    · exact Or.inr (Or.inr a)
    · exact Or.inr (Or.inl a)
  have hf : ∀ x, C x ≠ true → H x (f x) := fun x n =>
    ⟨attach x n, Or.inr (Or.inl ⟨n,rfl⟩)⟩
  have hc : Conn H (fun _ => true) := by
    rintro S ⟨x,_,sx⟩ ⟨y,_,sy⟩
    by_cases sfx : S (f x)
    · by_cases sfy : S (f y)
      · have n : C y ≠ true := fun cy => sy ((fixed y cy) ▸ sfy)
        exact ⟨f y, y, rfl, rfl, hs _ _ (hf y n), sfy, sy⟩
      · obtain ⟨u,v,cu,cv,e,su,sv⟩ := cd.1 S ⟨f x, cf x, sfx⟩ ⟨f y, cf y, sfy⟩
        exact ⟨u,v,rfl,rfl,⟨e,Or.inl ⟨cu,cv⟩⟩,su,sv⟩
    · have n : C x ≠ true := fun cx => sfx ((fixed x cx).symm ▸ sx)
      exact ⟨x,f x,rfl,rfl,hf x n,sx,sfx⟩
  obtain ⟨T, sub, ts, tc, tm⟩ := take_tree L full H hs hc
  refine ⟨T, ⟨fun x y e => (sub x y e).1, ts, tc, tm⟩, ?_⟩
  have outside : ∀ x, C x ≠ true → IsLeaf T x := by
    intro x nx
    have ne : f x ≠ x := fun e => nx (e ▸ cf x)
    obtain ⟨u, v, _, _, uv, ux, _⟩ :=
      tc (fun z => z = x) ⟨x,rfl,rfl⟩ ⟨f x,rfl,ne⟩
    change u = x at ux
    subst u
    have only : ∀ z, T x z → z = f x := by
      intro z xz
      rcases (sub x z xz).2 with h | h | h
      · exact False.elim (nx h.1)
      · exact h.2
      · exact False.elim (nx (h.2.symm ▸ cf z))
    exact ⟨v, uv, fun z ez => (only z ez).trans (only v uv).symm⟩
  have inside : cnt L (indicator (fun x => ¬ IsLeaf T x)) ≤ cnt L C := by
    apply mono_cnt
    intro x hx
    exact Classical.byContradiction (fun n => (indicator_iff.mp hx) (outside x n))
  unfold leafCount
  exact Nat.le_trans (Nat.le_of_eq (cnt_compl L (IsLeaf T)).symm) (Nat.add_le_add (Nat.le_refl _) inside)

/-- Exact connected domination yields the sharp leaf bound and a matching
spanning tree. The carrier size is the length of a list without repetitions. -/
theorem maxLeaves_of_cds (L : List V) (E : V → V → Prop)
    (nd : L.Nodup) (full : ∀ x, x ∈ L) (big : 3 ≤ L.length)
    (symm : ∀ x y, E x y → E y x) (_irr : ∀ x, ¬ E x x)
    (d : Nat) (lb : ∀ C, CDS E C → d ≤ cnt L C)
    (att : ∃ C, CDS E C ∧ cnt L C = d) :
    (∀ T, SpanningTree E T → leafCount L T + d ≤ L.length) ∧
      ∃ T, SpanningTree E T ∧ leafCount L T + d = L.length := by
  have le := leaves_le_of_cds L E nd big d lb
  refine ⟨le, ?_⟩
  obtain ⟨C, h, sz⟩ := att
  obtain ⟨T, tree, hi⟩ := tree_of_cds L full E symm C h
  rw [sz] at hi
  exact ⟨T, tree, Nat.le_antisymm (le T tree) hi⟩

end Linial
