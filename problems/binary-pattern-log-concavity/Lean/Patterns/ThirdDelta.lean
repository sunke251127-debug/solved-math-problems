import Patterns.ThirdTriple

/-!
# Adjacent gap sign and possible switching lengths

All indices here start at length eight in IV for parameter one,
and length eighteen in IV for parameter two. A positive delta means
that moving one step to the right strictly improves the gap.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track

def delta (d : Track) (x z : ℝ) : ℝ :=
  (d.entries (x+1) z).step (d.entries x z)

/-- Fifth coefficient in the two IV columns. -/
def leading : Track → ℝ → ℝ
  | asc, _ => 0
  | desc, x => (1-x)*(x+3)*(x+4)^3*(x+5)^3*(x+6)^4*(x+7)^2/51840
  | longer, x => -(x+11)*(x+12)*(x+13)^3*(x+14)^3*(x+15)^2*(x+16)*
      (x^3+15*x^2-136*x-2112)/25920

def start : Track → ℕ
  | asc => 0
  | desc => 2
  | longer => 12

variable {d : Track} {z : ℝ}

theorem delta_sign (d : Track) (hz : 0 < z) (i : ℕ) :
    (d.G z (i+1) < d.G z i ↔ 0 < d.delta i z) ∧
    (d.G z (i+1) = d.G z i ↔ d.delta i z = 0) ∧
    (d.G z i < d.G z (i+1) ↔ d.delta i z < 0) := by
  have h := Triple.signs (d.mid_pos hz (i+1)) (d.mid_pos hz i)
  push_cast at h
  simpa only [G,delta,Nat.cast_add,Nat.cast_one] using h

theorem delta_cont (d : Track) (x : ℝ) : Continuous (d.delta x) := by
  change Continuous (fun z => d.delta x z)
  cases d <;>
    simp only [delta,entries,Triple.step,Triple.basic,Triple.up,ScoreTwo.pair,ScoreTwo.trip,quart,
      ScoreTwo.pairUp,ScoreTwo.tripUp,quartUp] <;> fun_prop

theorem leading_neg (hd : d.base = true) (i : ℕ) :
    d.leading i < 0 ↔ d.start ≤ i := by
  cases d with
  | asc => contradiction
  | desc =>
    by_cases hi : i ≤ 1
    · interval_cases i <;> norm_num [leading,start]
    have hx : 0 < (i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < i by omega))
    refine iff_of_true ?_ (show 2 ≤ i by omega)
    rw [leading,← neg_sub (i:ℝ) 1]
    simp only [neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)
  | longer =>
    by_cases hi : i ≤ 11
    · interval_cases i <;> norm_num [leading,start]
    obtain ⟨a,rfl⟩ : ∃ a, i = a+12 := ⟨i-12,by omega⟩
    refine iff_of_true ?_ (show 12 ≤ a+12 by omega)
    rw [leading]
    simp only [neg_mul,neg_div]
    apply neg_neg_of_pos
    have ht : (0:ℝ) < (↑(a+12:ℕ):ℝ)^3+15*(↑(a+12:ℕ):ℝ)^2-136*(↑(a+12:ℕ):ℝ)-2112 := by
      push_cast
      ring_nf
      positivity
    positivity

end Patterns.Weighted.ScoreThree.Track
