import SplitArenaPrice
import SplitIncidence

/-! Summing the extra leaders at each endpoint gives exactly the two
local allocations, with a lower bound on each extra probability. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}

theorem extra_sum [Fintype α] (c : PairCover E T) (w : Tests E C)
    (em : e ∈ E) (eq : e = {x,y}) (lim : ∀ j ∈ T, (nbr E j).card ≤ T.card+s)
    (sz : (patch C e).card = T.card+b) (sl : (T \ patch C e).card=l) (hz : 0 ≤ Z) :
    (((absent E T x).card:ℚ)-l) *
      (if x ∈ T then priceI T.card s b l Z else priceX T.card s b l Z) ≤
      Z * pay T univ E C e (some x) := by
  have h := leaders_card c w em (show x ∈ e by rw [eq]; simp)
  rw [sl] at h
  have k : ((leaders E T C e x).card:ℚ) = (absent E T x).card-(l:ℚ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast h
  have sub : leaders E T C e x ⊆ T := fun _ m => (member_leader m).1
  rw [← k,← nsmul_eq_mul,← sum_const]
  unfold pay rootAvg
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => ?_))
  · exact sum_le_sum fun j m => arena_price c w em eq m (lim j (sub m)) sz sl hz
  · apply mul_nonneg hz
    rw [← constant (T.erase j) (univ.erase j) 0]
    exact mono _ _ fun _ => hit_nonneg _

theorem primary_local [Fintype α] (c : PairCover E T) (w : Tests E C)
    (em : {x,y} ∈ E) (xt : x ∈ T)
    (sz : (patch C {x,y}).card = T.card+b) (sl : (T \ patch C {x,y}).card=l) :
    let H : ℚ := ((T.card:ℚ)-1)/2+b+l
    pay T univ E C {x,y} none =
      (if y ∈ T then insidePrice ((T.card:ℚ)+b) l
      else outsidePrice ((T.card:ℚ)+b) l H) / H := by
  have p := paid_primary (subset_univ T) xt (mem_univ y)
    (subset_univ _) (distinct c em) em w
  dsimp only at p ⊢
  rw [← patch_eq] at p
  have q : ((C {x,y}).card:ℚ)+2=(T.card:ℚ)+b := by
    rw [patch_size c w em] at sz
    exact_mod_cast sz
  have u : gaps T (patch C {x,y}) = (l:ℚ) := by rw [gaps,sl]
  have r : level T (patch C {x,y}) = ((T.card:ℚ)-1)/2+b+l := by
    rw [level,u,sz]
    push_cast
    ring
  rwa [q,u,r] at p

theorem allocation [Fintype α] (c : PairCover E T) (w : Tests E C)
    (em : {x,y} ∈ E) (xt : x ∈ T) (lim : ∀ j ∈ T, (nbr E j).card ≤ T.card+s)
    (sz : (patch C {x,y}).card = T.card+b) (sl : (T \ patch C {x,y}).card=l) (hz : 0 ≤ Z) :
    let r : ℚ := (absent E T x).card
    let v' : ℚ := (absent E T y).card
    (if y ∈ T then internalAllocation T.card s b l Z r v'
     else exteriorAllocation T.card s b l Z r v') ≤ Z * award T univ E C {x,y} := by
  have a := extra_sum c w em rfl lim sz sl hz
  have d := extra_sum c w em (pair_comm x y) lim sz sl hz
  rw [if_pos xt] at a
  dsimp only
  rw [award_pair _ _ _ _ (distinct c em),primary_local c w em xt sz sl]
  split
  · rename_i h
    rw [if_pos h] at d
    unfold internalAllocation
    linarith
  · rename_i h
    rw [if_neg h] at d
    unfold exteriorAllocation
    linarith

end Screening.Split.Ordering
