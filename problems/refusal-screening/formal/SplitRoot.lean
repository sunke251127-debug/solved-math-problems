import SplitPositions
import SplitPrices

/-! The first root is uniform in T. We use its unnormalised sum, so
the total available mass is |T|. The two possible kinds of successful
root are an endpoint and a point outside the witness and the edge. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

def rootAvg (T S : Finset α) (f : α → Reading α) :=
  ∑ j ∈ T, avg (T.erase j) (S.erase j) (fun o => f j (front j o))

def span (x y : α) (B : Finset α) := insert x (insert y B)
def gaps (T W : Finset α) : ℚ := (T \ W).card
def level (T W : Finset α) : ℚ := W.card+gaps T W-((T.card:ℚ)+1)/2

theorem root_sum {ι : Type} (T S : Finset α) (I : Finset ι) (f : ι → α → Reading α) :
    rootAvg T S (fun j o => ∑ i ∈ I, f i j o) = ∑ i ∈ I, rootAvg T S (f i) := by
  unfold rootAvg
  rw [sum_comm (s:=I)]
  exact sum_congr rfl fun j _ => integrate _ _ _ (fun i o => f i j (front j o))

theorem root_mono (T S : Finset α) {f g : α → Reading α}
    (h : ∀ j ∈ T, ∀ o, f j o ≤ g j o) : rootAvg T S f ≤ rootAvg T S g :=
  sum_le_sum fun j m => mono _ _ (fun o => h j m (front j o))

theorem root_constant (T S : Finset α) (c : ℚ) :
    rootAvg T S (fun _ _ => c) = T.card*c := by
  unfold rootAvg
  simp_rw [constant]
  rw [sum_const,nsmul_eq_mul]

theorem span_card (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) :
    (span x y B).card = B.card+2 := by
  simp [span,xy,xb,yb]

theorem span_flip (x y : α) (B : Finset α) : span x y B = span y x B :=
  insert_comm _ _ _

theorem erase_card (h : x ∈ T) : ((T.erase x).card:ℚ) = T.card-1 := by
  have c : (T.erase x).card+1=T.card := card_erase_add_one h
  have d : ((T.erase x).card:ℚ)+1=T.card := by exact_mod_cast c
  linarith

theorem erase_gaps (x : α) (T W : Finset α) :
    gaps (T.erase x) W = gaps T (insert x W) := by
  have e : T.erase x \ W = T \ insert x W := by
    ext a
    simp
    tauto
  unfold gaps
  rw [e]

theorem erase_out (h : j ∈ T \ W) :
    gaps (T.erase j) W = gaps T W-1 := by
  have e : T.erase j \ W = (T \ W).erase j := by
    ext a
    simp
    tauto
  unfold gaps
  rw [e,erase_card h]

theorem level_drop (m : j ∈ T \ W) : pool (T.erase j) W = level T W := by
  unfold pool level
  change (W.card:ℚ)+gaps (T.erase j) W-((T.erase j).card:ℚ)/2 = _
  rw [erase_out m,erase_card (mem_sdiff.mp m).1]
  ring

theorem level_at (m : x ∈ T) (n : x ∉ W) :
    pool (T.erase x) W = level T (insert x W) := by
  unfold pool level
  change (W.card:ℚ)+gaps (T.erase x) W-((T.erase x).card:ℚ)/2 = _
  rw [erase_gaps,erase_card m,card_insert_of_notMem n]
  push_cast
  ring

theorem endpoint (sub : T ⊆ S) (xt : x ∈ T) (ys : y ∈ S) (bs : B ⊆ S)
    (xy : x ≠ y) (xb : x ∉ B) (yb : y ∉ B) :
    avg (T.erase x) (S.erase x) (fun o => both x y B (front x o)) =
      (rate T y + gaps T (span x y B)/2 / ((B.card:ℚ)+1)) / level T (span x y B) := by
  have h := single (erase_subset_erase x sub) (mem_erase.mpr ⟨xy.symm,ys⟩) (smaller bs xb) yb
  have r : rate (T.erase x) y = rate T y := by simp [rate,xy.symm]
  rw [both_drop xy xb,h,r,level_at xt (by simp [xy,xb])]
  unfold span
  rw [← erase_gaps]
  rfl

end Screening.Split.Ordering
