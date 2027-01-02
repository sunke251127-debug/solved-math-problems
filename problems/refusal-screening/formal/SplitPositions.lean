import SplitStage

/-! Exact first- and second-position probabilities under the switched
order. These identities are valid even if the witness is empty. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

theorem first_rec (rs : R ⊆ S) (xs : x ∈ S) (bs : B ⊆ S) (xb : x ∉ B) :
    pool R (insert x B) * avg R S (first x B) =
      rate R x + ((R \ insert x B).card:ℚ)/2 * avg ∅ S (first x B) := by
  rw [split_first (local_first x B) (insert_nonempty _ _) rs (insert_subset xs bs),
    sum_eq_single_of_mem x (mem_insert_self _ _)]
  · have e : (fun o => first x B (front x o)) = fun _ => (1:ℚ) :=
      funext fun o => hit_yes (early_here xb o)
    rw [e,constant,mul_one]
  · intro y m ne
    have p := (mem_insert.mp m).resolve_left ne
    have e : (fun o => first x B (front y o)) = fun _ => (0:ℚ) :=
      funext fun o => hit_no (early_lost p _ o)
    rw [e,constant,mul_zero]

theorem unif_one (xs : x ∈ S) (bs : B ⊆ S) (xb : x ∉ B) :
    avg ∅ S (first x B) = 1 / ((B.card:ℚ)+1) := by
  have c := first_rec (empty_subset S) xs bs xb
  simp [pool,rate,card_insert_of_notMem xb] at c
  apply (eq_div_iff (by positivity)).mpr
  simpa [mul_comm] using c

theorem single (rs : R ⊆ S) (xs : x ∈ S) (bs : B ⊆ S) (xb : x ∉ B) :
    avg R S (first x B) = (rate R x + ((R \ insert x B).card:ℚ)/2 /
      ((B.card:ℚ)+1)) / pool R (insert x B) := by
  have h := first_rec rs xs bs xb
  rw [unif_one xs bs xb] at h
  apply (eq_div_iff (pool_pos R (insert_nonempty x B)).ne').mpr
  rw [mul_comm,h]
  ring

theorem both_drop (xy : x ≠ y) (xb : x ∉ B) :
    (fun o => both x y B (front x o)) = first y B := by
  funext o
  simp [both,first,early_here xb,early_skip xb xy.symm]

omit [LinearOrder α] in
theorem swap_both (x y : α) (B : Finset α) : both y x B = both x y B := by
  funext o
  simp [both,and_comm]

theorem both_rec (rs : R ⊆ S) (xs : x ∈ S) (ys : y ∈ S) (bs : B ⊆ S)
    (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) :
    pool R (insert x (insert y B)) * avg R S (both x y B) =
      rate R x * avg (step R x) (S.erase x) (first y B) +
      rate R y * avg (step R y) (S.erase y) (first x B) +
      ((R \ insert x (insert y B)).card:ℚ)/2 * avg ∅ S (both x y B) := by
  have h := both_drop xy.symm yb
  rw [swap_both x y B] at h
  rw [split_first (local_both x y B) (insert_nonempty _ _) rs
      (insert_subset xs (insert_subset ys bs)),
    sum_insert (by simp [xy,xb]),sum_insert yb,both_drop xy xb,h]
  have q : (∑ z ∈ B, rate R z * avg (step R z) (S.erase z)
      (fun o => both x y B (front z o))) = 0 := by
    apply sum_eq_zero
    intro z zm
    have e : (fun o => both x y B (front z o)) = fun _ => (0:ℚ) :=
      funext fun o => hit_no (fun c => early_lost zm x o c.1)
    rw [e,constant,mul_zero]
  rw [q,add_zero]

theorem smaller (bs : B ⊆ S) (xb : x ∉ B) : B ⊆ S.erase x :=
  fun _ m => mem_erase.mpr ⟨fun e => xb (e ▸ m),bs m⟩

theorem unif_two (xs : x ∈ S) (ys : y ∈ S) (bs : B ⊆ S)
    (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) :
    avg ∅ S (both x y B) = 2 / (((B.card:ℚ)+1)*(B.card+2)) := by
  have h := both_rec (empty_subset S) xs ys bs xy xb yb
  have f1 := unif_one (mem_erase.mpr ⟨xy.symm,ys⟩) (smaller bs xb) yb
  have f2 := unif_one (mem_erase.mpr ⟨xy,xs⟩) (smaller bs yb) xb
  have z : x ∉ insert y B := by simp [xy,xb]
  simp [pool,step,rate,card_insert_of_notMem z,card_insert_of_notMem yb,f1,f2] at h
  field_simp at h ⊢
  linarith

end Screening.Split.Ordering
