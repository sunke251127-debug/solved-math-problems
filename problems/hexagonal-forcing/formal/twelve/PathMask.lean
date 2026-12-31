import PathSum

/-! Small masks for the 32 possible replies to a history. Masks are verified against the true count at each tested size. The response offset for T₂ is sixteen. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

def cases32 : Finset ℕ := range 32

def active (x : ℕ) : Finset ℕ := cases32.filter (fun i => x.testBit i)

theorem universe_active : active 4294967295=cases32 := by decide +kernel

structure Column where
  size : ℕ
  offset : ℕ
  slot : ℕ
  masks : ℕ

def Column.code (z : Column) (r : ℕ) : ℕ := (z.masks >>> (32*r)) % 4294967296

def Column.matches (z : Column) (a : Survey) :=
  ∀ i ∈ cases32, ∀ j ∈ range 4,
    (z.code j).testBit i=decide (a i z.size=z.offset+j)

instance (z : Column) (a : Survey) : Decidable (z.matches a) := by
  unfold Column.matches
  infer_instance

structure Desks (a : Survey) (C : List Column) : Prop where
  valid : ∀ z ∈ C, z.matches a
  silent : ∀ m, (¬∃ z ∈ C, z.size=m) → ∀ i ∈ cases32, a i m=0

theorem Column.cut {z : Column} {a : Survey} (v : z.matches a) (p : j<4) :
    active (s &&& z.code j)=Plan.same a (active s) z.size (z.offset+j) := by
  ext i
  simp only [active,Plan.same,mem_filter,Nat.testBit_and,Bool.and_eq_true]
  by_cases u : i ∈ cases32
  · rw [v _ u _ (mem_range.mpr p),decide_eq_true_eq,and_assoc]
  simp [u]

structure Entry where
  bits : ℕ
  height : ℕ
  price : ℕ

abbrev Board := ℕ → Entry

def address (z : Column) (h j : ℕ) := (h >>> (44*z.slot+11*j)) % 2048

theorem addr_ok (z : Column) (h j : ℕ) : address z h j < 2048 :=
  Nat.mod_lt _ (by decide)

def child (B : Board) (z : Column) (h j : ℕ) : Entry := B (address z h j)

def surcharge (s : Entry) (m : ℕ) (allowed : List ℕ) : ℕ :=
  if s.bits=4294967295 ∧ m ∉ allowed then 1 else 0

theorem fee_le (w : Entry) (m : ℕ) (L : List ℕ) : surcharge w m L≤1 := by
  unfold surcharge
  split <;> decide

def Link (B : Board) (L : List ℕ) (u : Entry) (z : Column) (h : ℕ) :=
    (∀ j ∈ range 4, (child B z h j).bits=(u.bits &&& z.code j)) ∧
    u.height+surcharge u z.size L ≤ 1+max (max (child B z h 0).height (child B z h 1).height)
      (max (child B z h 2).height (child B z h 3).height) ∧
    u.price+surcharge u z.size [64] ≤ (active u.bits).card +
      ((child B z h 0).price+(child B z h 1).price+(child B z h 2).price+(child B z h 3).price)

instance (B : Board) (L : List ℕ) (u : Entry) (z : Column) (h : ℕ) :
    Decidable (Link B L u z h) := by
  unfold Link
  infer_instance

def SoundAt (B : Board) (C : List Column) (L : List ℕ) (i h : ℕ) :=
  let u := B i
  (u.height=0 ∧ u.price=0 ∧ u.bits≠4294967295) ∨
  (1<(active u.bits).card ∧ ∀ z ∈ C, Link B L u z h)

instance (B : Board) (C : List Column) (L : List ℕ) (i h : ℕ) :
    Decidable (SoundAt B C L i h) := by
  unfold SoundAt
  all_goals try dsimp only
  infer_instance

end Books.Sections.Policy

end Hex.Honey
