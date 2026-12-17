import Patterns.LengthShape

/-! When the number of parts goes up, the prescribed total may
stay fixed or go down by an arbitrary stride. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {s i j n : ℕ}

theorem Kernel.normalized_between (hm : Kernel m) (hs : 1 ≤ s)
    (hi : 0 < normalized m i s) (hj : 0 < normalized m j s)
    (hin : i ≤ n) (hnj : n ≤ j) (hsi : s ≤ i) :
    0 < normalized m n s := by
  rw [normalized_pos hs hsi] at hi
  rw [normalized_pos hs (by omega)] at hj ⊢
  exact (hm.factors _ hs).reg.between hi hj hin hnj

theorem Kernel.span (hm : Kernel m) (hs : 1 ≤ s) (hi : s ≤ i) (hij : i ≤ j) (d : ℕ) :
    normalized m (j+d) s * normalized m i s ≤
      normalized m (i+d) s * normalized m j s := by
  induction d with
  | zero => rw [add_zero,add_zero,mul_comm]
  | succ d ih =>
    rw [← add_assoc,← add_assoc]
    by_cases hp : 0 < normalized m (j+d+1) s * normalized m i s
    · have ha := pos_of_mul_pos_left hp (normalized_nn hm hs _)
      have hb := pos_of_mul_pos_right hp (normalized_nn hm hs _)
      have hc := hm.normalized_between hs hb ha (by omega : i ≤ i+d) (by omega) hi
      apply le_of_mul_le_mul_right _ hc
      linarith only [mul_le_mul_of_nonneg_left
        (hm.length hs (by omega : s ≤ i+d) (by omega : i+d ≤ j+d)) hb.le,
        mul_le_mul_of_nonneg_left ih (normalized_nn hm hs (i+d+1))]
    · exact (le_of_not_gt hp).trans (mul_nonneg (normalized_nn hm hs _) (normalized_nn hm hs _))

private theorem smaller (hm : Kernel m) (hs : 1 ≤ s)
    (hi : 0 < normalized m i (s+1)) (hsi : s+1 ≤ i) :
    ∃ t, s ≤ t ∧ t ≤ i ∧ 0 < normalized m t s := by
  rw [normalized_pos (by omega) hsi,parts] at hi
  have hf := hm.factors s hs
  obtain ⟨a,b,he,_,hb⟩ := (convolve_pos_iff hm.nn hf.reg.nn).mp hi
  have ht := hf.start b hb
  exact ⟨b,ht,by omega,(normalized_pos hs ht).mpr hb⟩

private theorem larger (hm : Kernel m) (hs : 1 ≤ s) (hi : s ≤ i)
    (hp : 0 < normalized m i s) :
    ∃ t, i ≤ t ∧ 0 < normalized m t (s+1) := by
  rw [normalized_pos hs hi] at hp
  have ha : ∃ a, 0 < m a := by
    by_contra! h
    have he : m = 0 := funext fun a => le_antisymm (h a) (hm.nn _)
    obtain _|k := s
    · omega
    simp [parts,convolve,he] at hp
  obtain ⟨a,ha⟩ := ha
  have := hm.start ha
  refine ⟨a+i,by omega,(normalized_pos (by omega) (by omega)).mpr ?_⟩
  rw [parts]
  exact (convolve_pos_iff hm.nn (hm.factors s hs).reg.nn).mpr ⟨a,i,rfl,ha,hp⟩

theorem Kernel.diagonal (hm : Kernel m) (hs : 1 ≤ s) (hn : s+2 ≤ n) (d : ℕ) :
    normalized m (n+d+d) s * normalized m n (s+2) ≤ normalized m (n+d) (s+1)^2 := by
  by_cases hp : 0 < normalized m (n+d+d) s * normalized m n (s+2)
  · have ht : 1 ≤ s+1 := by omega
    have ha := pos_of_mul_pos_left hp (normalized_nn hm (by omega) _)
    have hb := pos_of_mul_pos_right hp (normalized_nn hm hs _)
    obtain ⟨v,hv,hvn,h₁⟩ := smaller hm ht hb hn
    obtain ⟨u,hu,hun,h₂⟩ := smaller hm hs h₁ hv
    obtain ⟨w,hw,h₃⟩ := larger hm hs (by omega) ha
    have hc := hm.normalized_between hs h₂ ha (by omega : u ≤ n) (by omega) hu
    have hd := hm.normalized_between ht h₁ h₃ hvn (by omega) hv
    refine le_trans ?_ (hm.ultra hs (by omega : s+2 ≤ n+d))
    have he := hm.span hs (by omega : s ≤ n) (by omega : n ≤ n+d) d
    have hf := hm.tp hs (by omega : s+1 ≤ n) (by omega : n ≤ n+d)
    have hg := hm.tp ht hn (by omega : n ≤ n+d)
    apply le_of_mul_le_mul_right _ (mul_pos hc hd)
    linarith only [mul_le_mul_of_nonneg_right he (mul_pos hb hd).le,
      mul_le_mul_of_nonneg_right hf (mul_nonneg (normalized_nn hm hs (n+d)) hb.le),
      mul_le_mul_of_nonneg_right hg (mul_nonneg (normalized_nn hm hs (n+d)) hc.le)]
  · exact (le_of_not_gt hp).trans (sq_nonneg _)

end Patterns.Length
