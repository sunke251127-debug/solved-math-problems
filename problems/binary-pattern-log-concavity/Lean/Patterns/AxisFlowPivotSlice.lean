import Patterns.AxisFlowPivotLine

/-!
# A change of scale on a score slice

The lower and preceding counts are multiplied by the same
positive number. Combining the two choices of first edge
commutes with this operation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def ScoreSlice.raised (s : ℕ) (S : ScoreSlice) : ScoreSlice :=
  ⟨scoreLift s*S.lo,S.mid,S.hi,scoreLift s*S.prev⟩

theorem raised_merge (s : ℕ) (x : ℝ) (S T : ScoreSlice) :
    (ScoreSlice.merge x S T).raised s = ScoreSlice.merge x (S.raised s) (T.raised s) := by
  simp only [ScoreSlice.merge,ScoreSlice.raised,mul_add,mul_left_comm (scoreLift s) x]

def raisedRaw (p s n r i a : ℕ) := (rawSlice p s n r i a).raised s

def raisedCenter (c : Center) (i : ℕ) := (centerSlice c i).raised (orderAt c)

def raisedCut (c : Center) (e i : ℕ) := (cutSlice c e i).raised (orderAt c)

theorem raised_split (hk : 2 ≤ c.k) (i : ℕ) :
    raisedCenter c i = ScoreSlice.merge (boundary c) (raisedCut c 0 i) (raisedCut c 1 i) := by
  rw [raisedCenter,center_split hk,raised_merge] <;> rfl

theorem raised_sound (hp : 1 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) (hw : r ≤ s+1) (n i a : ℕ) :
    (raisedRaw p s n r i a).Sound := by
  have he := raw_sound hp hs hr n i a
  have ht := (score_lift_pos hs).le
  refine ⟨mul_nonneg ht he.lower,he.center,he.upper,mul_nonneg ht he.previous,?_⟩
  have hh := core_gain hp (by omega : r-1 ≤ r) (by omega : r-1 ≤ s-1+1) n i a
  rw [show s-1+2=s+1 by omega,Nat.sub_add_cancel hs,Nat.sub_add_cancel hr,
    Nat.cast_sub hs,Nat.cast_one] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))
  simp only [raisedRaw,ScoreSlice.raised,rawSlice]
  rw [mul_assoc (scoreLift _),mul_right_comm,score_lift_mul hs]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
