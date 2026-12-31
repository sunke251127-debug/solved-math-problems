import PlaneLines

/-! Counts at a fixed degree and through a degree. We work with natural
numbers throughout, including the normalized comparison. -/
namespace Screening.Plane
open Finset
variable {α : Type} {X Y : α → ℚ} {E F : Finset α}
variable {t d i j m b : ℕ}

def width (t d : ℕ) := min (d+1) t

noncomputable def marks (X Y : α → ℚ) (E : Finset α) (t d : ℕ) : Finset ℕ := by
  classical
  exact (range (width t d)).filter (fun i => ¬Dep X Y E d i)

theorem mem_marks :
    i ∈ marks X Y E t d ↔ i ≤ d ∧ i < t ∧ ¬Dep X Y E d i := by
  classical
  simp [marks, width, Nat.lt_succ_iff, and_assoc]

noncomputable def level (X Y : α → ℚ) (E : Finset α) (t d : ℕ) :=
  (marks X Y E t d).card

def capacity (t b : ℕ) := ∑ j ∈ range (b+1), width t j

noncomputable def count (X Y : α → ℚ) (E : Finset α) (t b : ℕ) :=
  ∑ j ∈ range (b+1), level X Y E t j

theorem level_bound : level X Y E t d ≤ width t d := by
  classical
  unfold level marks
  exact (card_le_card (filter_subset ..)).trans (card_range _).le

theorem count_bound : count X Y E t b ≤ capacity t b :=
  sum_le_sum fun _ _ => level_bound

theorem marks_mono (s : E ⊆ F) : marks X Y E t d ⊆ marks X Y F t d := by
  intro i h
  obtain ⟨i1,i2,i3⟩ := mem_marks.mp h
  exact mem_marks.mpr ⟨i1,i2,fun v => i3 (v.down s)⟩

/-- At an incomplete level, shift indices above a missing monomial by
one. The map on marked monomials of the next level is injective. -/
theorem missing (gap : level X Y E t d < width t d) :
    level X Y E t (d+1) ≤ level X Y E t d := by
  obtain ⟨a,ha,am⟩ := exists_mem_notMem_of_card_lt_card
    (show (marks X Y E t d).card < (range (width t d)).card from
      gap.trans_le (card_range _).ge)
  have lim := mem_range.mp ha
  unfold width at lim
  have ad : Dep X Y E d a := by
    by_contra n
    exact am (mem_marks.mpr ⟨by omega,by omega,n⟩)
  have skip : ∀ i ∈ marks X Y E t (d+1), i ≠ a := by
    intro i u h
    subst i
    exact (mem_marks.mp u).2.2 (ad.mulY (by omega))
  let lift := fun i : ℕ => if i<a then i else i-1
  refine card_le_card_of_injOn lift ?_ ?_
  · intro i h
    obtain ⟨id',it,nd⟩ := mem_marks.mp h
    have v := skip i h
    unfold lift
    split
    · exact mem_marks.mpr ⟨by omega,it,fun p => nd (p.mulY (by omega))⟩
    · refine mem_marks.mpr ⟨by omega,by omega,?_⟩
      intro p
      have q := p.mulX
      rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at q
      exact nd q
  · intro i hi j hj e
    have u := skip i hi
    have v := skip j hj
    dsimp [lift] at e
    split_ifs at e <;> omega

theorem width_mono (h : d ≤ j) : width t d ≤ width t j := by
  unfold width
  omega

theorem relative (h : d ≤ j) :
    width t d * level X Y E t j ≤ width t j * level X Y E t d := by
  by_cases a : level X Y E t d < width t d
  · have v : level X Y E t j ≤ level X Y E t d := by
      induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (missing ((ih.trans_lt a).trans_le (width_mono hj))).trans ih
    exact Nat.mul_le_mul (width_mono h) v
  · have e : level X Y E t d = width t d := le_antisymm level_bound (le_of_not_gt a)
    rw [e,mul_comm (width t j)]
    exact Nat.mul_le_mul_left _ level_bound

theorem normalized :
    capacity t b * count X Y E t (b+1) ≤ capacity t (b+1) * count X Y E t b := by
  have h : capacity t b * level X Y E t (b+1) ≤ width t (b+1) * count X Y E t b := by
    unfold capacity count
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun _ v => relative (mem_range.mp v).le
  have a : capacity t (b+1) = capacity t b + width t (b+1) := sum_range_succ _ _
  have c : count X Y E t (b+1) = count X Y E t b + level X Y E t (b+1) :=
    sum_range_succ _ _
  rw [a,c,mul_add,add_mul]
  exact Nat.add_le_add_left h _

theorem capacity_pos (ht : 0<t) (n : ℕ) : 0 < capacity t n := by
  induction n with
  | zero => simp [capacity,width,ht]
  | succ n ih =>
    have h : capacity t (n+1) = capacity t n + width t (n+1) := sum_range_succ _ _
    rw [h]
    omega

theorem descend {P M : ℕ} (ht : 0<t) (s : m ≤ b)
    (h : P * capacity t b ≤ M * count X Y E t b) :
    P * capacity t m ≤ M * count X Y E t m := by
  induction b, s using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    apply ih
    apply Nat.le_of_mul_le_mul_right _ (capacity_pos ht (b+1))
    calc
      _ = P * capacity t (b+1) * capacity t b := by ac_rfl
      _ ≤ M * count X Y E t (b+1) * capacity t b := Nat.mul_le_mul_right _ h
      _ = M * (capacity t b * count X Y E t (b+1)) := by ac_rfl
      _ ≤ M * (capacity t (b+1) * count X Y E t b) := Nat.mul_le_mul_left _ normalized
      _ = _ := by ac_rfl

theorem jumps {x : α} {f : α → ℚ} (c : Clipped X Y F t) (s : E ⊆ F) (xf : x ∈ F)
    (lo : Low X Y b (b+1) f) (z : ∀ u ∈ E, f u=0) (nz : f x ≠ 0) :
    count X Y E t b + 1 ≤ count X Y F t b := by
  obtain ⟨j,jb,i,ij,a,u⟩ := newMark s xf lo z nz
  have it : i<t := by
    by_contra! tt
    exact u (c j i ij tt)
  have hi : i ∈ marks X Y F t j := mem_marks.mpr ⟨ij,it,u⟩
  have n : i ∉ marks X Y E t j := fun v => (mem_marks.mp v).2.2 a
  have strict : level X Y E t j < level X Y F t j := by
    apply card_lt_card
    exact ⟨marks_mono s,fun rev => n (rev hi)⟩
  unfold count
  apply Nat.succ_le_of_lt
  apply Finset.sum_lt_sum
  · exact fun _ _ => card_le_card (marks_mono s)
  · exact ⟨j,mem_range.mpr (by omega),strict⟩

end Screening.Plane
