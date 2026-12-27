import Patterns.AxisFlowWalkMean
import Patterns.AxisFlowFractionDistance

/-!
# The two recursions for changes in the mean

At the first slot the additional choice has no
displacement. In every later row the double step
skips the preceding slot and translates by p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

def decline (m : Model Z) (p n i s : ℕ) :=
  freeMean (tier m p n i 0) s - freeMean (tier m p n (i+1) 0) s

def fullShift (m : Model Z) (p n i s : ℕ) :=
  freeMean (tier m p n i 0) s - freeMean (tier m p n i p) s

theorem mixed_mean {f g k : ℕ → ℝ} (hf : 0 < f s) (hg : 0 < g s) (hk : 0 < k s)
    (h : k s = f s+x*g s) (h' : k (s+1) = f (s+1)+x*g (s+1)) :
    freeMean k s = (f s/k s)*freeMean f s+(1-f s/k s)*freeMean g s := by
  apply mul_right_cancel₀ hk.ne'
  have he : (f s/k s)*k s=f s := div_mul_cancel₀ _ hk.ne'
  have ht : (1-f s/k s)*k s=x*g s := by rw [sub_mul,one_mul,he]; linarith only [h]
  rw [mean_mul hk,add_mul,mul_right_comm (f s/k s),he,mul_comm (f s),mean_mul hf,
    mul_right_comm (1-f s/k s),ht,mul_comm (x*g s),← mul_assoc,
    mul_right_comm (freeMean g s),mean_mul hg]
  simp only [firstMoment,h']
  ring

theorem LongRange.decline_start (h : LongRange p n r s) (m : Model Z) :
    decline m p n 0 s = conditional m p n 0 s*walkDrop m p n 0 s := by
  have hh := mixed_mean (h.walk_pos m (Nat.zero_le _))
    (h.room_pos m (Nat.zero_le _) (Nat.zero_le _) (Nat.le_succ s))
    (h.room_pos m h.hr (Nat.zero_le _) (Nat.le_succ s))
    (expand_one m p n 0 s) (expand_one m p n 0 (s+1))
  rw [decline,hh,conditional,walkDrop]
  ring

theorem LongRange.decline_step (h : LongRange p n r s) (m : Model Z)
    (hi : i+1 ≤ r) :
    decline m p n (i+1) s =
      conditional m p n (i+1) s*walkDrop m p n (i+1) s +
        (1-conditional m p n (i+1) s)*(fullShift m p n i s-decline m p n i s) := by
  have he : ∀ j, tier m p n (i+2) 0 j = walk m p n (i+1) 0 j+m.z*tier m p n i p j := by
    intro j
    rw [expand_two,zero_add]
  have hh := mixed_mean (h.walk_pos m hi)
    (h.room_pos m (by omega : i ≤ r+1) le_rfl (Nat.le_succ s))
    (h.room_pos m (by omega : i+2 ≤ r+1) (Nat.zero_le _) (Nat.le_succ s))
    (he s) (he (s+1))
  rw [decline,hh,conditional,walkDrop,fullShift,decline]
  ring

end Patterns.Weighted.AxisFlow
