import Patterns.AxisFlowHitMoment

/-!
# Summing signed two-by-two minors

Multiply a minor by the difference of its two
indices. Its double sum is the difference of
the first moments after clearing the masses.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

def hitCross (f g : ℕ → ℝ) (i j : ℕ) :=
  ((i:ℝ)-j)*(f i*g j-f j*g i)

def hitGrid (N : ℕ) (L : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), L i j

theorem hit_cross_symm (f g : ℕ → ℝ) (i j : ℕ) : hitCross f g i j = hitCross f g j i := by
  unfold hitCross
  ring

theorem hit_grid_product (N : ℕ) (f g : ℕ → ℝ) :
    hitGrid N (fun i j => f i*g j) = hitTotal N f*hitTotal N g := by
  simp only [hitGrid,hitTotal,← mul_sum,← sum_mul]

theorem hit_grid_cross (N : ℕ) (f g : ℕ → ℝ) :
    hitGrid N (hitCross f g) = 2*(hitFirst N f*hitTotal N g-hitTotal N f*hitFirst N g) := by
  have he (i j : ℕ) : hitCross f g i j =
      (hitMark f i*g j+g i*hitMark f j)-(f i*hitMark g j+hitMark g i*f j) := by
    unfold hitCross hitMark
    ring
  unfold hitGrid
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  unfold hitFirst hitTotal
  ring

theorem hit_grid_shift (h : f N=0) :
    hitGrid N (hitCross (prior f) f) = 2*hitTotal N f^2 := by
  rw [hit_grid_cross,hit_total_prior h,hit_first_prior h]
  ring

theorem hit_grid_mark (N : ℕ) (f : ℕ → ℝ) :
    hitGrid N (hitCross (hitMark f) f) =
      2*(hitSecond N f*hitTotal N f-hitFirst N f^2) := by
  rw [hit_grid_cross]
  unfold hitSecond hitFirst
  ring

end Patterns.Weighted.AxisFlow
