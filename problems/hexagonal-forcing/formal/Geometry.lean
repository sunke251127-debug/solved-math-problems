import Basics

/-!
Combinatorial accounting after decomposition. All geometric inputs are explicit:
no hypothesis is a bound on H, and no optimal systems are assumed here.
The plane-topological justification that each real disk supplies the input
counts is in Sections 3-7 of the accompanying manuscript.
-/
namespace Hex
open Finset

/-- A terminal component. g counts the interior vertices of one colour,
d its total number of adjacent contact hexagons, r the number of interfaces. -/
structure Terminal where
  b : ℕ
  g : ℕ
  d : ℕ
  r : ℕ
  n2 : ℕ
  n3 : ℕ
  halfV : ℕ
  missing : ℕ
  degree_sum : n3+1=b
  partition : n2+n3=halfV
  corners : 3*b=halfV+n3+g
  incidences : d+r+missing=n2
  two_tips : g=0 → 2 ≤ missing
  one_tip : g=1 → 1 ≤ missing

theorem terminal_bound (T : Terminal) : T.d + T.r ≤ T.b := by
  have h1 := T.degree_sum
  have h2 := T.partition
  have h3 := T.corners
  have h4 := T.incidences
  have h5 := T.two_tips
  have h6 := T.one_tip
  omega

/-- A finite cyclic list of boundary slots is represented by its injective
successor map. Each marked start and its successor have the same nonempty
label. Two consecutive labelled slots come from the same terminal. -/
structure Rim (V T : Type) where
  next : V → V
  injective : Function.Injective next
  label : V → Option T
  start : T → V
  mark0 : ∀ t, label (start t) = some t
  mark1 : ∀ t, label (next (start t)) = some t
  distinct : ∀ t, start t ≠ next (start t)
  apart : ∀ u i j, label u = some i → label (next u) = some j → i=j

namespace Rim
variable {V T : Type} (w : Rim V T)

def one (t : T) := w.next (w.start t)
def two (t : T) := w.next (w.one t)

theorem start_inj : Function.Injective w.start := by
  intro x y h
  exact Option.some.inj ((w.mark0 x).symm.trans ((congrArg w.label h).trans (w.mark0 y)))

theorem one_inj : Function.Injective w.one := w.injective.comp w.start_inj
theorem two_inj : Function.Injective w.two := w.injective.comp w.one_inj

theorem diff01 (i j : T) : w.start i ≠ w.one j := by
  intro he
  have hij : i=j := Option.some.inj ((w.mark0 i).symm.trans
    ((congrArg w.label he).trans (w.mark1 j)))
  subst j
  exact w.distinct i he

theorem diff12 (i j : T) : w.one i ≠ w.two j :=
  fun h => w.diff01 i j (w.injective h)

theorem collision (i j : T) (he : w.two i = w.start j) : i=j :=
  w.apart (w.one i) i j (w.mark1 i)
    ((congrArg w.label he).trans (w.mark0 j))

/-- Only a cycle of length two can lose its separator. -/
theorem separators [Fintype T] [Fintype V] [DecidableEq V] (holes : ℕ)
    (short : (univ.filter (fun i => w.two i = w.start i)).card ≤ holes) :
    3 * Fintype.card T ≤ Fintype.card V + holes := by
  classical
  let B := univ.filter (fun i => w.two i ≠ w.start i)
  let A := univ.image w.start
  let C := univ.image w.one
  let D := B.image w.two
  have d1 : Disjoint A C := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    exact w.diff01 i j h.symm
  have d2 : Disjoint (A ∪ C) D := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hx with ha|hc
    · obtain ⟨i,_,h⟩ := mem_image.mp ha
      have eq := w.collision j i h.symm
      subst i
      exact (mem_filter.mp hj).2 h.symm
    · obtain ⟨i,_,h⟩ := mem_image.mp hc
      exact w.diff12 i j h
  have ca : A.card = Fintype.card T :=
    (card_image_of_injective _ w.start_inj).trans card_univ
  have cc : C.card = Fintype.card T :=
    (card_image_of_injective _ w.one_inj).trans card_univ
  have cd : D.card = B.card := card_image_of_injective _ w.two_inj
  have cap := card_le_univ (A ∪ C ∪ D)
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,ca,cc,cd] at cap
  have split := card_filter_add_card_filter_not (s := (univ : Finset T))
    (fun i => w.two i = w.start i)
  rw [card_univ] at split
  change _ + B.card = _ at split
  omega
end Rim

/-- Bookkeeping for a connected nonempty base B. Shared side count s is
summed over long interfaces of total length l and number j.
p and p' denote the old and new boundary lengths. -/
structure Offset (x z q : ℕ) where
  b : ℕ
  l : ℕ
  j : ℕ
  s : ℕ
  p : ℕ
  p' : ℕ
  w : ℕ
  a : ℕ
  e : ℕ
  holes : ℕ
  turns : ℕ
  length : 2*j ≤ l
  zero : j=0 → l=0
  contacts : x+j=q+l
  base : b=z+l
  even_runs : 2*l ≤ s
  perimeter : p ≤ 4*b+2
  records : 2*w + 2*s + 2*j = p + 6 + 2*l
  distinct_slots : a ≤ w
  components : 0<j → a ≤ e+j
  closed : j=0 → a ≤ e ∨ (a+1 ≤ w ∧ a ≤ e+1)
  added : p' + p + 2*e = 2*s+6*a
  curvature : 2*turns + 6*holes = p'+6
  spacing : 3*q ≤ turns+holes

theorem offset_bound {x z q : ℕ} (a : Offset x z q) :
    3*q + a.j ≤ 2*a.b + 10 := by
  have edges : 3*a.a ≤ a.e+2*a.w+a.j := by
    have := a.distinct_slots
    rcases Nat.eq_zero_or_pos a.j with h|h
    · rcases a.closed h with h'|h' <;> omega
    · have := a.components h
      have := a.distinct_slots
      omega
  have h1 := a.spacing
  have h2 := a.curvature
  have h3 := a.added
  have h4 := a.records
  have h5 := a.perimeter
  have h6 := a.even_runs
  omega

inductive RegionShape (x y z q : ℕ) : Prop where
  | double : x=0 → z=0 → q=2 → 1 ≤ y → RegionShape x y z q
  | clique : y=0 → z=0 → q=x → q ≤ 3 → RegionShape x y z q
  | expanded : y=0 → Offset x z q → RegionShape x y z q

structure Region where
  x : ℕ
  y : ℕ
  z : ℕ
  q : ℕ
  shape : RegionShape x y z q

namespace Region
def D (c : Region) : ℕ := 4*c.x + 6*c.y + 2*c.z + 10 - 7*c.q

theorem budget (c : Region) :
    7*c.q ≤ 4*c.x + 6*c.y + 2*c.z + 10 ∧
    (c.D=0 → c.y=0 ∧ c.x=c.q ∧ 2*c.z+10=3*c.q) := by
  unfold D
  cases c.shape with
  | double h g t p => omega
  | clique h g t p => omega
  | expanded hy a =>
    have h1 := offset_bound a
    have h2 := a.length
    have h3 := a.contacts
    have h4 := a.base
    have h5 := a.zero
    omega

theorem budget_eq (c : Region) :
    c.D + 7*c.q = 4*c.x + 6*c.y + 2*c.z + 10 := by
  exact Nat.sub_add_cancel c.budget.1

theorem shape_four (c : Region) (h : c.q=4) (a : c.D=0) :
    c.x=4 ∧ c.y=0 ∧ c.z=1 := by
  have := c.budget.2 a
  omega

theorem other (c : Region) (h : ¬ (c.q=4 ∧ c.D=0)) :
    6 ≤ c.q + 4*c.D := by
  have := c.budget.2
  have := c.budget_eq
  omega
end Region
end Hex
