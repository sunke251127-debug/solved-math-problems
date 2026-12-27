import Patterns.RayCap
import Patterns.ContactCount

/-!
# Rational formulas in a common table

Use the two reference terms and the supported rows of one list.
A row supported at weight one is supported at all positive weights.
Zero is handled separately, without canceling a possible zero of the denominator.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift Set Polynomial

variable {P K J N M : ℕ} {z : ℝ} {f : Law}

def Records (P K J N : ℕ) (z : ℝ) : Prop :=
  ∃ y, IsGLB (scores P K J z) y ∧ IsLeast (candidates P K J N z) y

theorem records (h : Complete P K J N z) : Records P K J N z := by
  obtain ⟨y,hy,hl,_⟩ := h
  exact ⟨y,hy,hl⟩

theorem Records.mono (h : Records P K J N z) (hn : N ≤ M) : Records P K J M z := by
  obtain ⟨y,hy,hl⟩ := h
  have he := hl.2 (mem_insert _ _)
  refine ⟨y,hy,?_,?_⟩
  · rcases hl.1 with h|⟨c,⟨⟨⟨hc,hi,hp,hk⟩,hj⟩,hb⟩,rfl⟩
    · exact .inl h
    exact .inr ⟨c,⟨⟨⟨hc,hi.trans hn,hp,hk⟩,hj⟩,hb⟩,rfl⟩
  rintro _ (rfl|⟨c,⟨hc,hb⟩,rfl⟩)
  · exact he
  exact hy.1 ⟨c,hc.1.1,hc.2,hb,rfl⟩

def laws (P K J N : ℕ) : Set Law :=
  insert (flatLaw K) (insert (oddLaw P (firstOddAtLeast K))
    (centerLaw '' {c ∈ list P K J N | 0 < c.row 1 c.k}))

theorem laws_finite (P K J N : ℕ) : (laws P K J N).Finite :=
  ((((list_finite P K J N).subset
    (show {c ∈ list P K J N | 0 < c.row 1 c.k} ⊆ list P K J N from
      fun _ h => h.1)).image _).insert _).insert _

theorem laws_den (hf : f ∈ laws P K J N) (hz : 0 < z) :
    0 < aeval z f.den := by
  rcases hf with rfl|rfl|⟨c,⟨_,hc⟩,rfl⟩
  · exact flat_den _ _
  · exact odd_den _ _ hz.le
  exact center_den c ((c.row_transfer _ zero_le_one hz).2 hc)

theorem laws_degree (hj : firstOddAtLeast K ≤ J) (hf : f ∈ laws P K J N) :
    f.num.natDegree ≤ J+1 ∧ f.den.natDegree ≤ J+1 := by
  rcases hf with rfl|rfl|⟨c,⟨hc,_⟩,rfl⟩
  · obtain ⟨ha,hb⟩ := flat_degree K
    exact ⟨ha.trans (Nat.zero_le _),hb.trans (Nat.zero_le _)⟩
  · obtain ⟨ha,hb⟩ := odd_degree P (firstOddAtLeast K)
    exact ⟨ha.trans (hj.trans (Nat.le_succ _)),hb.trans (hj.trans (Nat.le_succ _))⟩
  have hl : c.k+rowShift c ≤ J+1 := Nat.add_le_add hc.2 (by unfold rowShift; split <;> omega)
  obtain ⟨ha,hb⟩ := center_degree c
  exact ⟨ha.trans hl,hb.trans hl⟩

theorem select_law (hz : 0 < z) {y : ℝ} (hy : y ∈ candidates P K J N z) :
    ∃ f ∈ laws P K J N, f.value z = y := by
  rcases hy with rfl|⟨c,⟨hc,hb⟩,rfl⟩
  · rcases min_choice (scale 1 K) (Low.oddGap (firstOddAtLeast K) (z/(P:ℝ)^2)) with h|h
    · exact ⟨_,.inl rfl,(flat_value K z).trans h.symm⟩
    exact ⟨_,.inr (.inl rfl),(Joint.odd_value _ _ hz.le).trans h.symm⟩
  have he := (c.row_transfer _ hz.le one_pos).2 hb
  exact ⟨_,.inr (.inr ⟨c,⟨hc,he⟩,rfl⟩),center_value c hb⟩

theorem lower_law (hz : 0 < z) {y : ℝ} (hy : IsLeast (candidates P K J N z) y)
    (hf : f ∈ laws P K J N) : y ≤ f.value z := by
  have he := hy.2 (mem_insert _ _)
  rcases hf with rfl|rfl|⟨c,⟨hc,hb⟩,rfl⟩
  · rw [flat_value]
    exact he.trans (min_le_left _ _)
  · rw [Joint.odd_value _ _ hz.le]
    exact he.trans (min_le_right _ _)
  have hi := (c.row_transfer _ zero_le_one hz).2 hb
  rw [center_value c hi]
  exact hy.2 (.inr ⟨c,⟨hc,hi⟩,rfl⟩)

end Patterns.Weighted.Ray
