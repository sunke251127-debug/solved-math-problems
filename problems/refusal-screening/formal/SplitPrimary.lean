import SplitFollow

/-! Exact primary probability with a finite ground set.  rootAvg uses
the unnormalised sum over the first point, accounting for a factor t. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

theorem root_partition {p : ℚ} (f : α → ℚ) (xt : x ∈ T)
    (xy : x ≠ y) (skip : ∀ j ∈ T \ span x y B, f j=p)
    (block : ∀ j ∈ B, f j=0) :
    (∑ j ∈ T, f j) = f x+(if y ∈ T then f y else 0)+gaps T (span x y B)*p := by
  have h (j : α) (m : j ∈ T) : f j = (if j=x then f x else 0) +
      (if j=y then f y else 0) + (if j ∉ span x y B then p else 0) := by
    by_cases a : j=x
    · subst j; simp [span,xy]
    by_cases b : j=y
    · subst j; simp [span,xy.symm]
    by_cases c : j ∈ B
    · simp [span,block j c,a,b,c]
    · have n : j ∉ span x y B := by simp [span,a,b,c]
      simp [skip j (mem_sdiff.mpr ⟨m,n⟩),n,a,b]
  have d : T.filter (· ∉ span x y B) = T \ span x y B := by ext; simp
  have j : (∑ i ∈ T, if i ∉ span x y B then p else 0) = gaps T (span x y B)*p := by
    rw [← sum_filter,d,sum_const,nsmul_eq_mul,gaps]
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,j]
  simp [gaps,xt]

theorem price_inside (h k H : ℚ) :
    (1/2+k/2/(h-1))/H+(1/2+k/2/(h-1))/H+k*secondPart true h (k-1) H =
    insidePrice h k / H := by
  unfold insidePrice secondPart following
  simp only [if_true]
  ring

theorem price_outside (h k H : ℚ) :
    (1+k/2/(h-1))/H+k*secondPart false h (k-1) H = outsidePrice h k H / H := by
  unfold outsidePrice secondPart following
  simp only [Bool.false_eq_true,if_false,div_eq_mul_inv,mul_inv_rev]
  ring

theorem primary_formula (sub : T ⊆ S) (xt : x ∈ T) (ys : y ∈ S)
    (bs : B ⊆ S) (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) :
    let W := span x y B
    let H := level T W
    let h : ℚ := B.card+2
    let k := gaps T W
    rootAvg T S (fun _ => both x y B) =
      (if y ∈ T then insidePrice h k else outsidePrice h k H) / H := by
  let f (j : α) := avg (T.erase j) (S.erase j) (fun o => both x y B (front j o))
  have miss (j : α) (m : j ∈ B) : f j = 0 := by
    have e : (fun o => both x y B (front j o)) = fun _ => (0:ℚ) :=
      funext fun o => hit_no (fun c => early_lost m x o c.1)
    unfold f
    rw [e,constant]
  have c := root_partition f xt xy
    (fun _ m => skipped_root sub (sub xt) ys bs xy xb yb xt m) miss
  have fx := endpoint sub xt ys bs xy xb yb
  dsimp only
  unfold rootAvg
  change (∑ j ∈ T, f j) = _
  rw [c]
  unfold f
  rw [fx]
  by_cases yt : y ∈ T
  · have fy := endpoint sub yt (sub xt) bs xy.symm yb xb
    rw [swap_both x y B,span_flip y x B] at fy
    rw [if_pos yt,if_pos yt,fy]
    simp only [decide_eq_true yt,rate,if_pos xt,if_pos yt]
    convert price_inside ((B.card:ℚ)+2) (gaps T (span x y B)) (level T (span x y B)) using 1
    ring
  · rw [if_neg yt,if_neg yt,add_zero]
    simp only [decide_eq_false yt,rate,if_neg yt]
    convert price_outside ((B.card:ℚ)+2) (gaps T (span x y B)) (level T (span x y B)) using 1
    ring

end Screening.Split.Ordering
