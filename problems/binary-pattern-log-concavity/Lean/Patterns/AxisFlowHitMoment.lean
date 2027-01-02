import Patterns.AxisFlowTailAllMinima

/-!
# First moments of shifted hit counts

All sums include the endpoint. The shift needs
exactly one zero at that endpoint, which we will
supply by taking one more index than the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

def hitTotal (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (N+1), f i

def hitMark (f : ℕ → ℝ) (i : ℕ) := (i:ℝ)*f i

def hitFirst (N : ℕ) (f : ℕ → ℝ) := hitTotal N (hitMark f)

def hitSecond (N : ℕ) (f : ℕ → ℝ) := hitFirst N (hitMark f)

def hitRest (r : ℕ) (f : ℕ → ℝ) (i : ℕ) := ((r:ℝ)-i)*f i

theorem hit_total_pos (hf : ∀ i, 0 ≤ f i) (N : ℕ) : 0 ≤ hitTotal N f :=
  sum_nonneg fun i _ => hf i

theorem hit_total_prior (h : f N=0) : hitTotal N (prior f) = hitTotal N f := by
  rw [hitTotal,hitTotal,sum_range_succ',sum_range_succ f]
  simp only [prior,h,add_zero]

theorem hit_first_prior (h : f N=0) :
    hitFirst N (prior f) = hitFirst N f+hitTotal N f := by
  unfold hitFirst hitTotal
  rw [sum_range_succ',sum_range_succ (hitMark f),sum_range_succ f]
  simp only [prior,hitMark,h,mul_zero,add_zero,Nat.cast_succ,add_mul,one_mul,sum_add_distrib]

theorem hit_total_rest (r N : ℕ) (f : ℕ → ℝ) :
    hitTotal N (hitRest r f) = r*hitTotal N f-hitFirst N f := by
  simp only [hitFirst,hitTotal,hitMark,hitRest,sub_mul,sum_sub_distrib,mul_sum]

theorem hit_first_rest (r N : ℕ) (f : ℕ → ℝ) :
    hitFirst N (hitRest r f) = r*hitFirst N f-hitSecond N f := by
  unfold hitSecond hitFirst hitTotal
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold hitMark hitRest
  ring

end Patterns.Weighted.AxisFlow
