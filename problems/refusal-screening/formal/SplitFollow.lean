import SplitRoot

/-! A root outside the edge and its witness. In the mixed case the
exterior endpoint may arrive before the switch. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

def following (inside : Bool) (h k H : ℚ) :=
  if inside then (1:ℚ)/2/(h-1) else (1/2+k/2/(h-1))/(H-1)

def secondPart (inside : Bool) (h k H : ℚ) :=
  (1/2/(h-1) + following inside h k H + k/((h-1)*h))/H

theorem pool_reduce (xy : x ≠ y) (yb : y ∉ B) (yr : y ∉ R) :
    gaps R (insert x B) = gaps R (span x y B) ∧
    pool R (insert x B) = pool R (span x y B)-1 := by
  have q : R \ insert x B = R \ span x y B := by
    ext i
    simp [span]
    grind
  have z : y ∉ insert x B := by simp [yb,xy.symm]
  have c : (span x y B).card = (insert x B).card+1 := by
    rw [span_flip]
    exact card_insert_of_notMem z
  unfold gaps pool
  rw [q,c]
  push_cast
  constructor
  · rfl
  · ring

theorem follow (rs : R ⊆ S) (xs : x ∈ S) (bs : B ⊆ S)
    (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) (xr : x ∈ R) :
    rate R y * avg (step R y) (S.erase y) (first x B) =
    following (decide (y ∈ R)) ((B.card:ℚ)+2) (gaps R (span x y B)) (pool R (span x y B)) := by
  have a : x ∈ S.erase y := mem_erase.mpr ⟨xy,xs⟩
  by_cases yr : y ∈ R
  · rw [step,if_pos yr,unif_one a (smaller bs yb) xb]
    simp [rate,yr,following]
    ring
  · rw [step,if_neg yr,single (smaller rs yr) a (smaller bs yb) xb]
    obtain ⟨q,h⟩ := pool_reduce xy yb yr
    have c : ((R \ insert x B).card:ℚ) = gaps R (span x y B) := q
    rw [c,h]
    simp [rate,yr,xr,following]
    ring

theorem weighted_pair (rs : R ⊆ S) (xs : x ∈ S) (ys : y ∈ S) (bs : B ⊆ S)
    (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) (xr : x ∈ R) :
    avg R S (both x y B) = secondPart (decide (y ∈ R))
      ((B.card:ℚ)+2) (gaps R (span x y B)) (pool R (span x y B)) := by
  have h := both_rec rs xs ys bs xy xb yb
  rw [follow rs xs bs xy xb yb xr,step,if_pos xr,
      unif_one (mem_erase.mpr ⟨xy.symm,ys⟩) (smaller bs xb) yb,
      unif_two xs ys bs xy xb yb] at h
  unfold secondPart
  have pos := pool_pos R (show (span x y B).Nonempty from insert_nonempty _ _)
  apply (eq_div_iff pos.ne').mpr
  rw [mul_comm]
  unfold span gaps
  rw [h,rate,if_pos xr]
  unfold span gaps
  ring

theorem skipped_root (sub : T ⊆ S) (xs : x ∈ S) (ys : y ∈ S)
    (bs : B ⊆ S) (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B)
    (xt : x ∈ T) (m : j ∈ T \ span x y B) :
    avg (T.erase j) (S.erase j) (fun o => both x y B (front j o)) =
    secondPart (decide (y ∈ T)) ((B.card:ℚ)+2) (gaps T (span x y B)-1)
      (level T (span x y B)) := by
  have z := (mem_sdiff.mp m).2
  have no := z
  simp only [span, mem_insert,not_or] at no
  change j ≠ x ∧ j ≠ y ∧ j ∉ B at no
  have rx : x ∈ T.erase j := mem_erase.mpr ⟨no.1.symm,xt⟩
  have e : decide (y ∈ T.erase j) = decide (y ∈ T) := by simp [no.2.1.symm]
  rw [skipped (local_both x y B) z,weighted_pair (erase_subset_erase j sub)
     (mem_erase.mpr ⟨no.1.symm,xs⟩) (mem_erase.mpr ⟨no.2.1.symm,ys⟩)
      (smaller bs no.2.2) xy xb yb rx,e,level_drop m,erase_out m]

end Screening.Split.Ordering
