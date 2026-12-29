import Patterns.AxisFlowHighPlace

/-!
# Space remaining after an offset

The free mean is uniformly bounded below even
at the largest permitted delay. This also
controls every change of a single offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.remaining (H : HighRange p n r s) (hh : h ≤ s) :
    16/25*(n:ℝ) ≤ (n:ℝ)-((↑((r+1)*p:ℕ)):ℝ)-h ∧ (r+1)*p+h < n := by
  have ht : (h:ℝ) ≤ s := by exact_mod_cast hh
  have hl : 16/25*(n:ℝ) ≤ (n:ℝ)-((↑((r+1)*p:ℕ)):ℝ)-h := by
    push_cast
    linarith only [H.space,ht]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr H.positive
  have hn : (↑((r+1)*p:ℕ):ℝ)+h < n := by linarith only [hl,hp]
  exact ⟨hl,by exact_mod_cast hn⟩

theorem HighRange.free (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r i a) (hh : h ≤ s) :
    16/25*(n:ℝ) ≤ freeMean (tier m p n i a) h :=
  (H.remaining hh).1.trans (free_floor m H.hp (by omega)
    (ha.1.trans (Nat.le_succ _)) (ha.room H) (hh.trans H.upper) ha.2)

theorem HighRange.kept (H : HighRange p n r s) (m : Model Z)
    (ha : HighPlace p r i (a+d)) (hd : d ≤ p) (hh : h ≤ s) :
    (1-2*loadFactor p n s)*tier m p n i a h ≤ tier m p n i (a+d) h := by
  obtain ⟨hl,hn⟩ := H.remaining hh
  have hm := step_cost m H.hp (by omega) (ha.1.trans (Nat.le_succ _)) (ha.room H)
    (hh.trans H.upper) ha.2 hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr H.positive
  have hv := mul_le_mul (Nat.cast_le.mpr hd : (d:ℝ) ≤ p)
    (Nat.cast_le.mpr hh) (Nat.cast_nonneg h) (Nat.cast_nonneg p)
  apply le_trans _ hm
  apply mul_le_mul_of_nonneg_right _ (H.row_pos m (ha.earlier (Nat.le_add_right _ _))
    (hh.trans (Nat.le_succ _))).le
  apply sub_le_sub_left
  rw [div_le_iff₀ (by linarith only [hl,hp])]
  linarith only [hv,mul_le_mul_of_nonneg_left hl H.load.1.le,load_eq H.positive p s,
    show 0 ≤ (p:ℝ)*s by positivity]

end Patterns.Weighted.AxisFlow
