import Patterns.DimerHorizontal
import Patterns.DimerMixture
import Patterns.DimerBridge

/-! Quantitative insertion from a slope condition on the row and
a prefix condition on its predecessors. There is no minimum slot count. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable (m : Model) (p c : ℕ)

def loss (p : ℕ) (z : ℝ) := 1/3-z/(6*(p:ℝ)-14+z)

theorem loss_lower (hp : 3 ≤ p) : 2/15 ≤ loss p m.z := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 < 6*(p:ℝ)-14+m.z := by linarith only [hh,m.hz]
  rw [loss,le_sub_comm,div_le_iff₀ ht]
  linarith only [hh,m.hz']

theorem recovery (hp : 3 ≤ p) (j n : ℕ) :
    (6*(p:ℝ)-14)*(domino p ⊛ tiles m p c j) n ≤
    (step p ⊛ tiles m p c (j+1)) n := by
  have ht : ∀ i, ((6*(p:ℝ)-14) • domino p) i ≤ (step p ⊛ step p) i := replacement _ hp
  have hh := left_mono ht (tiles_nn m p c j) n
  rw [scale_product,Length.assoc] at hh
  exact hh.trans (right_mono (with_step m p c j) (step_kernel p).nn n)

theorem after_step (hp : 3 ≤ p) (j n : ℕ) (hn : 0 < tiles m p c (j+2) n) :
    0 < (step p ⊛ tiles m p c (j+1)) n := by
  have ht : (3:ℝ) ≤ p := by exact_mod_cast hp
  have he := recovery m p c hp j n
  have hy := convolve_nn (domino_nn p) (tiles_nn m p c j) n
  rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hn
  linarith only [hn,he,mul_le_mul_of_nonneg_right m.hz' hy,
    mul_le_mul_of_nonneg_right ht hy,hy]

theorem single_loss (hp : 3 ≤ p) (j n : ℕ)
    (hs : 1 ≤ c+j) (h : Slope (tiles m p c j))
    (hn : 0 < tiles m p c j n) (ha : 0 < (step p ⊛ tiles m p c j) n) :
    available (c+j+1) (step p ⊛ tiles m p c j) n + 1/3 <
      available (c+j) (tiles m p c j) n := by
  unfold available
  rw [Nat.cast_succ]
  field_simp
  linarith only [insertion h (tiles_marked m p c hp j) hs (tiles_nn m p c j) n hn ha]

theorem insertion_loss (hp : 3 ≤ p) (hb : m.boundary ≤ 1) (j n : ℕ)
    (ho : ∀ t ≤ j, Ordered m p c t) (h : Slope (tiles m p c (j+1)))
    (hn : 0 < tiles m p c (j+1) n) (ha : 0 < tiles m p c (j+2) n) :
    available (c+(j+2)) (tiles m p c (j+2)) n + loss p m.z <
      available (c+(j+1)) (tiles m p c (j+1)) n := by
  have ht := after_step m p c hp j n ha
  have hm := mixture ((tiles_free m p c (j+1)).insert p) (by omega)
    (convolve_nn (domino_nn p) (tiles_nn m p c j))
    (domino_order m p c hb j (fun t _ => ho t (by omega)) (ho _ le_rfl))
    (by simp [convolve,(domino_kernel p).zero]) ht
    (by have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
        linarith only [hh]) m.hz (recovery m p c hp j n)
  rw [tiles,loss,show c+(j+2)=c+(j+1)+1 by omega]
  linarith only [hm,single_loss m p c hp (j+1) n (by omega) h hn ht]

theorem initial_slope (hb : m.boundary=0 ∨ m.boundary=1) :
    Slope (tiles m p c 1) := by
  rw [tiles]
  cases c with
  | zero => rw [identity_right]; exact slope_edge p hb
  | succ c => exact (slope_edge p hb).product (free_leg c).1 (edge_kernel _ m.hb) (free_leg c).2

theorem initial_loss (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (n : ℕ) (hn : 0 < tiles m p c 1 n) (ha : 0 < tiles m p c 2 n) :
    available (c+2) (tiles m p c 2) n + loss p m.z <
      available (c+1) (tiles m p c 1) n := by
  refine insertion_loss m p c hp (by rcases hb with h|h <;> simp [h])
    0 n ?_ (initial_slope m p c hb) hn ha
  intro t ht
  rw [show t=0 by omega]
  exact ordered_start m p c

end Patterns.Weighted.Dimer
