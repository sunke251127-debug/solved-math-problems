import Patterns.SwitchMin
import Patterns.WeightedThree

/-! Outside the shifted original scale, positive weights select a
single parity class at all lengths of the extra two-run factor. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

private theorem pow_sign {z : ℝ} (hz : 0 < z) (k : ℕ) :
    (k%2=0 → 0 < (-z)^k) ∧ (k%2=1 → (-z)^k < 0) := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ : ∃ i,k=2*i := ⟨k/2,by omega⟩
    rw [pow_mul,neg_sq]
    positivity
  · intro h
    obtain ⟨i,rfl⟩ : ∃ i,k=2*i+1 := ⟨k/2,by omega⟩
    rw [pow_succ,pow_mul,neg_sq]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private theorem parity_det (hz : 0 < w.z) (k : ℕ) (hk : 1 ≤ k) :
    (w.index k%2=0 → 0 < det w.model k) ∧
    (w.index k%2=1 → det w.model k < 0) := by
  have hb : w.model.boundary=(w.offset:ℝ) := by simp [model,offset]
  have h₀ : w.offset=0 ∨ w.offset=1 := by unfold offset; split <;> simp
  rw [det,hb]
  unfold index
  rcases h₀ with h|h <;> rw [h]
  · rw [Nat.cast_zero,zero_mul,zero_sub,← pow_succ,Nat.sub_add_cancel (by omega),Nat.add_zero]
    exact pow_sign hz _
  · have hv : 0 < (1:ℝ)*(w.model.p+1)-w.model.z := by
      linarith only [w.model.hp,w.model.hz']
    have hsg := pow_sign hz (k+w.model.rowShift-1)
    rw [Nat.cast_one]
    exact ⟨fun _ => mul_pos (hsg.1 (by omega)) hv,
      fun _ => mul_neg_of_neg_of_pos (hsg.2 (by omega)) hv⟩

theorem degree_parity (hz : 0 < w.z) (u : Bool) (hc : w.correction u=0)
    (k : ℕ) (hk : 1 ≤ k) :
    (w.index k%2=0 → 1 < column w.model (w.correction u) k) ∧
    (w.index k%2=1 → column w.model (w.correction u) k < 1) := by
  have hscale : scale (w.correction u) k=1 := by
    simp [scale,hc,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm := sq_pos_of_pos (mass_pos w.model (k+w.model.rowShift))
  have hv := w.parity_det hz k hk
  rw [column,hscale,one_mul,gamma]
  exact ⟨fun h => lt_add_of_pos_right _ (div_pos (mul_pos (by positivity) (hv.1 h)) hm),
    fun h => add_lt_of_neg_right _ (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (hv.2 h)) hm)⟩

theorem parity_minimizer (hz : 0 < w.z) (u : Bool) (hc : w.correction u=0)
    (K k : ℕ) (hK : 1 ≤ K) :
    w.minimizing u K k ↔ k=(if w.index K%2=1 then K else K+1) := by
  have hl := w.degree_parity hz u hc K hK
  have hr := w.degree_parity hz u hc (K+1) (by omega)
  have he : w.index (K+1)=w.index K+1 := by unfold index; omega
  rw [w.minimizing_cases]
  split
  · next h =>
    have h₁ := (hl.2 h).trans (hr.1 (by omega))
    simp [h₁.le,h₁.not_ge]
  · next h =>
    have h₁ := (hr.2 (by omega)).trans (hl.1 (by omega))
    simp [h₁.le,h₁.not_ge]

end Patterns.Weighted.Family
