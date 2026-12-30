import Layout
import Hitting
import Cuts

/-!
A certificate lists subsets W of the non-portals and supersets N
of their external boundaries. A locally connected dominating set meeting
a portal must hit every such N. Counting these hits needs no assumption
about the order in which the points of the dominating set are selected.
-/
namespace Linial
abbrev Zone (B : Block) := List (Fin B.m)
abbrev Table (B : Block) := List (Zone B × Zone B)

def legal (B : Block) (W N : Zone B) : Bool :=
  !W.isEmpty && !(W.contains B.u) && !(W.contains B.v) &&
  W.all (fun x => (List.finRange B.m).all fun y =>
    !B.edge x y || W.contains y || N.contains y)

def Here (B : Block) (C : Fin B.m → Bool) : Prop :=
  Conn (fun x y => B.edge x y = true) C ∧
  (∀ x, x ≠ B.u → x ≠ B.v → C x = true ∨ ∃ y, C y = true ∧ B.edge x y = true) ∧
  (C B.u = true ∨ C B.v = true)

theorem must_hit (B : Block) (C : Fin B.m → Bool) (hc : Here B C)
    (W N : Zone B) (h : legal B W N = true) : ∃ y ∈ N, C y = true := by
  simp only [legal, Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hne,hu⟩,hv⟩,cut⟩ := h
  have nu : B.u ∉ W := by simpa using hu
  have nv : B.v ∉ W := by simpa using hv
  have out (x y : Fin B.m) (hx : x ∈ W) (hy : y ∉ W) (e : B.edge x y = true) :
      y ∈ N := by
    have hh := cut x hx y (index_mem y)
    simpa [e,hy] using hh
  obtain ⟨con,dom,hp⟩ := hc
  have outside : ∃ y, C y = true ∧ y ∉ W := by
    rcases hp with t|t
    · exact ⟨_,t,nu⟩
    · exact ⟨_,t,nv⟩
  have go (x : Fin B.m) (hx : x ∈ W) (cx : C x = true) : ∃ y ∈ N, C y = true := by
    obtain ⟨a,b,_,cb,e,sa,sb⟩ := con (fun t => t ∈ W) ⟨x,cx,hx⟩ outside
    exact ⟨b,out a b sa sb e,cb⟩
  have ex : ∃ x, x ∈ W := by
    cases W with
    | nil => contradiction
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨x,hx⟩ := ex
  rcases dom x (fun e => nu (e ▸ hx)) (fun e => nv (e ▸ hx)) with cx|⟨y,cy,e⟩
  · exact go x hx cx
  · by_cases hy : y ∈ W
    · exact go y hy cy
    · exact ⟨y,out x y hx hy e,cy⟩

def valid (B : Block) (L : Zone B) (cs : Table B) : Bool :=
  cs.all fun p => legal B p.1 p.2 && p.2.all (fun y => L.contains y)

theorem cost (B : Block) (C : Fin B.m → Bool) (hc : Here B C)
    (L : Zone B) (cs : Table B) (n : Nat)
    (h : valid B L cs = true) (bound : enough n (cs.map Prod.snd) = true) :
    n ≤ cnt L C := by
  apply enough_sound L C n _ bound
  intro xs hs
  obtain ⟨⟨W,N⟩,mem,eq⟩ := List.mem_map.mp hs
  change N = xs at eq
  subst xs
  simp only [valid, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨leg,sub⟩ := h (W,N) mem
  obtain ⟨y,inN,cy⟩ := must_hit B C hc W N leg
  exact ⟨y,inN,by simpa using sub y inN,cy⟩

def internal (B : Block) := fun x y => B.edge x y = true

def LocalCost (B : Block) (n : Nat) : Prop :=
  ∀ C, Here B C → n + ((C B.u).toNat + (C B.v).toNat) ≤ cnt (List.finRange B.m) C

theorem from_tables (B : Block) (X Y Z : Zone B) (nx ny nz : Nat)
    (part : List.finRange B.m = [B.u,B.v] ++ X ++ Y ++ Z)
    (gx : ∀ C, Here B C → nx ≤ cnt X C)
    (gy : ∀ C, Here B C → ny ≤ cnt Y C)
    (gz : ∀ C, Here B C → nz ≤ cnt Z C) : LocalCost B (nx+ny+nz) := by
  intro C hc
  rw [part, cnt_app, cnt_app, cnt_app]
  have a := gx C hc
  have b := gy C hc
  have c := gz C hc
  have eq : cnt [B.u,B.v] C = (C B.u).toNat + (C B.v).toNat := by simp [cnt]
  omega

/-- A finite witness for a specified pair of portal choices. -/
def Choice (B : Block) (n : Nat) (p q : Bool) (C : Fin B.m → Bool) : Prop :=
  C B.u = p ∧ C B.v = q ∧ CDS (internal B) C ∧
    cnt (List.finRange B.m) C = n + (p.toNat + q.toNat)

structure Certified (B : Block) (n : Nat) where
  sym : ∀ x y, B.edge x y = true → B.edge y x = true
  irr : ∀ x, B.edge x x = false
  uv : B.edge B.u B.v = true
  interior : ∃ x, x ≠ B.u ∧ x ≠ B.v
  low : LocalCost B n
  choose : ∀ p q : Bool, p = true ∨ q = true → ∃ C, Choice B n p q C

end Linial
