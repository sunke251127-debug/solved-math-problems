import Patterns.WindowLength
import Patterns.WindowWeight

/-! Rectangular uncertainty in the extra length and the real hit weight.
All splits with the indicated sum and orientation are allowed. -/

noncomputable section
namespace Patterns.Weighted.Window

structure Box where
  base : Bool
  start : Bool
  lo : ℕ
  hi : ℕ
  pos : 1 ≤ lo
  ordered : lo ≤ hi
  l : ℝ
  u : ℝ
  hl : 0 ≤ l
  hlu : l ≤ u
  hu : u ≤ 1

namespace Box

variable (q : Box)

def contains (w : Family) : Prop :=
  w.base=q.base ∧ w.start=q.start ∧ q.lo ≤ w.a+w.b ∧ w.a+w.b ≤ q.hi ∧
    q.l ≤ w.z ∧ w.z ≤ q.u

def shift : ℕ := if q.base && !q.start then 1 else 0

def clip := min q.u (max q.l (2/3))

def weight (K : ℕ) := if q.base ≠ q.start ∧ q.lo=1 ∧ K+q.shift ≤ 2 then q.clip else q.u

theorem clip_mem : q.l ≤ q.clip ∧ q.clip ≤ q.u :=
  ⟨le_min q.hlu (le_max_left _ _),min_le_left _ _⟩

theorem clip_toward (z : ℝ) (hl : q.l ≤ z) (hu : z ≤ q.u) :
    (z ≤ q.clip ∧ q.clip ≤ 2/3) ∨ (2/3 ≤ q.clip ∧ q.clip ≤ z) := by
  unfold clip
  rcases le_total q.l (2/3) with he|he
  · rw [max_eq_right he]
    rcases le_total z (2/3) with h|h
    · exact Or.inl ⟨le_min hu h,min_le_right _ _⟩
    · exact Or.inr ⟨le_min (h.trans hu) le_rfl,(min_le_right _ _).trans h⟩
  · rw [max_eq_left he,min_eq_right q.hlu]
    exact Or.inr ⟨he,hl⟩

theorem weight_mem (K : ℕ) : q.l ≤ q.weight K ∧ q.weight K ≤ q.u := by
  unfold weight
  split
  · exact q.clip_mem
  · exact ⟨q.hlu,le_rfl⟩

def low (z : ℝ) (hl : q.l ≤ z) (hu : z ≤ q.u) : Family :=
  ⟨q.base,q.start,q.lo,0,q.pos,z,q.hl.trans hl,hu.trans q.hu⟩

def high (z : ℝ) (hl : q.l ≤ z) (hu : z ≤ q.u) : Family :=
  ⟨q.base,q.start,q.hi,0,q.pos.trans q.ordered,z,q.hl.trans hl,hu.trans q.hu⟩

def near (K : ℕ) := q.low (q.weight K) (q.weight_mem K).1 (q.weight_mem K).2

def far := q.high q.l le_rfl q.hlu

theorem near_mem (K : ℕ) : q.contains (q.near K) :=
  ⟨rfl,rfl,le_rfl,q.ordered,q.weight_mem K⟩

theorem far_mem : q.contains q.far := ⟨rfl,rfl,q.ordered,le_rfl,le_rfl,q.hlu⟩

theorem shifts (w : Family) (hw : q.contains w) : w.model.rowShift=q.shift := by
  simp [Family.model,shift,hw.1,hw.2.1]

theorem boundary (w : Family) (hw : q.contains w) :
    w.model.boundary = if q.base=q.start then 0 else 1 := by
  simp [Family.model,hw.1,hw.2.1]

theorem low_p (z : ℝ) (hl : q.l ≤ z) (hu : z ≤ q.u) :
    (q.low z hl hu).model.p = q.lo := by simp [low,Family.model]

theorem high_p (z : ℝ) (hl : q.l ≤ z) (hu : z ≤ q.u) :
    (q.high z hl hu).model.p = q.hi := by simp [high,Family.model]

theorem p_bounds (w : Family) (hw : q.contains w) :
    (q.lo:ℝ) ≤ w.model.p ∧ w.model.p ≤ q.hi := by
  change (q.lo:ℝ) ≤ (w.a:ℝ)+w.b ∧ (w.a:ℝ)+w.b ≤ q.hi
  exact_mod_cast And.intro hw.2.2.1 hw.2.2.2.1

end Box
end Patterns.Weighted.Window
