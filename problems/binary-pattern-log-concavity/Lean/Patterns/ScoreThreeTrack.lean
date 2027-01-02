import Patterns.ScoreThreeTiny

/-!
# The three possible columns for contacts at score three

The length variable x is the actual length minus the shortest
length supporting score four at positive activity. The leading
coefficient refers to the fifth power of the activity.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree

inductive Track where
  | asc
  | desc
  | longer

namespace Track

def param : Track → ℕ
  | asc | desc => 1
  | longer => 2

def base : Track → Bool
  | asc => false
  | desc | longer => true

def origin : Track → ℕ
  | asc => 6
  | desc => 7
  | longer => 9

def allowed : Track → ℕ → Prop
  | asc, n => 10 ≤ n ∧ n ≤ 12
  | desc, n => 8 ≤ n
  | longer, n => 18 ≤ n

def poly : Track → ℝ → ℝ → ℝ
  | asc, x, z => dirIII 1 (6+x) (5+x) (4+x) (3+x) (2+x) z
  | desc, x, z => dirIV 1 (7+x) (6+x) (5+x) (4+x) (3+x) z
  | longer, x, z => dirIV 2 (9+x) (7+x) (5+x) (3+x) (1+x) z

def lead : Track → ℝ → ℝ
  | asc, x => (x-7)*(x-3)*(x+2)*(x+3)*(x+4)^2/36
  | desc, x => -(x*(x+2)*(x+3)*(x+4)^2*(x+5)^2)/18
  | longer, x => -((x+3)*(x+4)*(x+5)^2*(x^3-x^2-56*x-108))/9

variable (d : Track) {x z : ℝ}

theorem param_pos : 1 ≤ d.param := by cases d <;> decide

theorem positive (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ Axis.firstCoeff d.param 3 z) :
    0 < d.poly x z := by
  cases d with
  | asc => exact III_one hx hz ((small_iff hz).mp hc)
  | desc => exact IV_one hx hz ((small_iff hz).mp hc)
  | longer => exact IV_two hx hz ((double_iff hz).mp hc)

theorem poly_cont (x : ℝ) : Continuous (d.poly x) := by
  change Continuous (fun z => d.poly x z)
  cases d <;>
    simp only [poly,dirIII,dirIV,difference,ScoreTwo.pair,ScoreTwo.trip,quart,
      ScoreTwo.pairUp,ScoreTwo.tripUp,quartUp] <;> fun_prop

theorem lead_iff (u : ℕ) : d.lead u < 0 ↔ d.allowed (d.origin+u) := by
  cases d with
  | asc =>
    by_cases hh : u ≤ 7
    · interval_cases u <;> norm_num [lead,allowed,origin]
    have h₁ : (0:ℝ) < (u:ℝ)-7 := sub_pos.mpr (by exact_mod_cast (show 7 < u by omega))
    have h₂ : (0:ℝ) < (u:ℝ)-3 := sub_pos.mpr (by exact_mod_cast (show 3 < u by omega))
    exact iff_of_false (not_lt.mpr (by unfold lead; positivity)) (by
      simp only [allowed,origin]
      omega)
  | desc =>
    cases u with
    | zero => norm_num [lead,allowed,origin]
    | succ u =>
      refine iff_of_true ?_ (by simp only [allowed,origin]; omega)
      rw [lead,neg_div]
      exact neg_neg_of_pos (by positivity)
  | longer =>
    by_cases hh : u ≤ 8
    · interval_cases u <;> norm_num [lead,allowed,origin]
    obtain ⟨t,rfl⟩ : ∃ t, u=t+9 := ⟨u-9,by omega⟩
    refine iff_of_true ?_ (by simp only [allowed,origin]; omega)
    rw [lead,neg_div]
    apply neg_neg_of_pos
    push_cast
    ring_nf
    positivity

end Track
end Patterns.Weighted.ScoreThree
