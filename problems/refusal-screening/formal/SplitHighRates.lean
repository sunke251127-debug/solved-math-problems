import SplitHighChord

/-! Three lower bounds for an early witness point. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


def tie (h d R : ℚ) := min (rateAt h d 0) (rateAt h d R)
def heavy (h R : ℚ) := min (rateAt h 1 1) (rateAt h 1 R)
def wind (h B : ℚ) := 4/cube (h+B)

theorem cube_mono {x y : ℚ} (a : 2 < x) (b : x ≤ y) : cube x ≤ cube y := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have z : 0 < x-1 := by linarith
  have w : 0 < y-1 := by linarith
  exact mul_le_mul (mul_le_mul b (by linarith) z.le hy.le) (by linarith)
    (by linarith) (by positivity)

theorem rate_lower {h d x a y : ℚ} (hh : 2 < h) (dd : 0 ≤ d) (aa : 0 ≤ a)
    (ax : a ≤ x) (xy : x+1 ≤ y) :
    rateAt h d x ≤ bonus h a (y/(d+y)) := by
  have xp : 0 < x+1 := by linarith
  have yp := xp.trans_le xy
  have q : (x+1)/(d+(x+1)) ≤ y/(d+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left xy dd]
  have ha := cube_pos (show 2 < h+a by linarith)
  have hx := cube_pos (show 2 < h+x by linarith)
  unfold rateAt bonus
  exact mul_le_mul q (div_le_div_of_nonneg_left (by norm_num) ha
    (cube_mono (by linarith) (by linarith))) (by positivity) (by positivity)

theorem tie_lower {h d R a y : ℚ} (hh : 2 < h) (dd : 0 ≤ d) (aa : 0 ≤ a)
    (ar : a ≤ R) (ay : a+1 ≤ y) :
    tie h d R ≤ bonus h a (y/(d+y)) :=
  (ends hh dd le_rfl aa ar).trans (rate_lower hh dd aa le_rfl ay)

theorem heavy_lower {h R : ℚ} {a y : ℕ} (hh : 2 < h) (ar : (a:ℚ) ≤ R)
    (ay : a+1 ≤ y) (low : 2 ≤ y) :
    heavy h R ≤ bonus h a (y/(1+(y:ℚ))) := by
  rcases Nat.eq_zero_or_pos a with e|e
  · subst a
    refine (min_le_left _ _).trans (rate_lower hh (by norm_num) (by positivity)
      (by norm_num) ?_)
    exact_mod_cast low
  exact (ends hh (by norm_num) (by norm_num) (by exact_mod_cast e) ar).trans
    (rate_lower hh (by norm_num) (by positivity) le_rfl (by exact_mod_cast ay))

theorem wind_lower {h a B : ℚ} (hh : 2 < h) (aa : 0 ≤ a) (ab : a ≤ B) :
    wind h B ≤ bonus h a 1 + bonus h a 1 := by
  have p := cube_pos (show 2 < h+a by linarith)
  have w := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 4) p
    (cube_mono (by linarith) (show h+a ≤ h+B by linarith))
  rw [wind]
  refine w.trans (le_of_eq ?_)
  unfold bonus
  ring

end Screening.Split.High
