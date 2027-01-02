import Patterns.AxisWords

/-!
# Invariance under a change of split

At a common weight and orientation the entire row depends on the
two exponents only through their sum. This permits a single length
threshold for all splits, including the two extreme ones.
-/

namespace Patterns.Weighted.Axis

variable {Z : ℝ} (w v : Family Z)
  (hb : w.base = v.base) (hs : w.start = v.start)
  (hp : w.a+w.b = v.a+v.b) (hz : w.z = v.z)
include hb hs hp hz

theorem model_eq : w.model = v.model := by
  have he : (w.a:ℝ)+w.b = v.a+v.b := by exact_mod_cast hp
  unfold Family.model
  congr 1 <;> simp [hb, hs]

theorem words_eq (n : ℕ) (hn : 1 ≤ n) :
    w.words n = v.words n := by
  funext k
  rw [w.words_eq_entry n k hn,v.words_eq_entry n k hn, model_eq w v hb hs hp hz,
    hp, Family.offset, Family.offset, hb, hs]

theorem gap_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (mode : Bool) :
    w.gap mode n k = v.gap mode n k := by
  rw [Family.gap, Family.gap, words_eq w v hb hs hp hz n hn, model_eq w v hb hs hp hz]

end Patterns.Weighted.Axis
