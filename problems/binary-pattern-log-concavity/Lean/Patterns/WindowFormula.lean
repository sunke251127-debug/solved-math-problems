import Patterns.WindowExtrema

/-! Parity resolves the two consecutive column limits on a box. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box) (w : Family)

def degree : ℕ := if q.base && q.start then 1 else 0

def factor (useDegree : Bool) (k : ℕ) :=
  scale (if useDegree then 0 else (q.degree : ℝ)) k

theorem factor_pos (useDegree : Bool) (k : ℕ) :
    0 < q.factor useDegree k := by
  unfold factor scale
  split <;> positivity

theorem factor_next (useDegree : Bool) (k : ℕ) :
    q.factor useDegree k ≤ q.factor useDegree (k+1) := by
  let a : ℝ := if useDegree then 0 else (q.degree : ℝ)
  have ha : 0 ≤ a := by unfold a; split <;> positivity
  change scale a k ≤ scale a (k+1)
  unfold scale
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ha]

private theorem sign (z : ℝ) (j : ℕ) :
    (-z)^j = (if j%2=0 then (1:ℝ) else -1) * z^j := by
  rw [← neg_one_mul z,mul_pow]
  by_cases h : j%2=0
  · rw [if_pos h,show j=2*(j/2) by omega,pow_mul (-1:ℝ)]
    norm_num
  · rw [if_neg h,show j=2*(j/2)+1 by omega,pow_succ (-1:ℝ),pow_mul (-1:ℝ)]
    norm_num

theorem plain_formula (hw : q.contains w) (heq : q.base=q.start)
    (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    column w.model (w.correction useDegree) k =
      q.factor useDegree k * (1 + ((k:ℝ)+q.degree) *
        ((if k%2=0 then 1 else -1) * plainSize w.model k)) := by
  have hs : w.model.rowShift=0 := by rw [q.shifts w hw]; simp [shift,heq]
  have hd : w.model.degreeShift=q.degree := by simp [degree,Family.model,hw.1,hw.2.1]
  have hb : w.model.boundary=0 := by rw [q.boundary w hw,if_pos heq]
  unfold column Family.correction gamma det factor plainSize
  rw [hs,hd,hb,zero_mul,zero_sub,Nat.add_zero,← pow_succ,Nat.sub_add_cancel hk,sign]
  ring

theorem edge_formula (hw : q.contains w) (heq : q.base≠q.start)
    (useDegree : Bool) (k : ℕ) (hk : 1 ≤ k) :
    column w.model (w.correction useDegree) k =
      1 + (k:ℝ) * ((if (k+q.shift)%2=0 then -1 else 1) *
        edgeSize w.model (k+q.shift)) := by
  have hd : w.model.degreeShift=0 := by
    rw [show w.model.degreeShift=q.degree by simp [degree,Family.model,hw.1,hw.2.1]]
    unfold degree
    cases hb : q.base <;> cases hs : q.start <;> simp [hb,hs] at heq ⊢
  have hb : w.model.boundary=1 := by rw [q.boundary w hw,if_neg heq]
  have hsign : ((k+q.shift-1)%2=0) ↔ ¬ (k+q.shift)%2=0 := by omega
  unfold column Family.correction gamma det scale edgeSize
  rw [hd,hb,q.shifts w hw,sign]
  simp only [hsign,ite_not]
  simp [div_self (by positivity : (k:ℝ)+1≠0)]
  split <;> ring

end Patterns.Weighted.Window.Box
