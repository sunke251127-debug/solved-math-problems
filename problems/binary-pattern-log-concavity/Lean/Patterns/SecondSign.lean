import Patterns.SecondRegisters
import Mathlib.Tactic.LinearCombination

/-!
# Two endpoint computations determine a second-order sign

Each score contributes 24 times a squared mass times its log
coefficient. Clearing all three masses leaves the positive and
negative sums of SecondKernel, with a positive common multiplier.
-/

noncomputable section
namespace Patterns.Weighted.Second.Bounds

private theorem combine {n : ℕ} {x y z : Moments ℝ} {a b c : ℝ}
    (hl : plus n x - minus n x = 24*x.m^2*a)
    (hm : plus (n+1) y - minus (n+1) y = 24*y.m^2*b)
    (hr : plus (n+2) z - minus (n+2) z = 24*z.m^2*c) :
    positive n x y z - negative n x y z = 24*x.m^2*y.m^2*z.m^2*(2*b-a-c) := by
  unfold positive negative
  linear_combination 2*x.m^2*z.m^2 * hm - y.m^2*z.m^2 * hl - x.m^2*y.m^2 * hr

variable {Z : ℝ} (w : Family Z) {P a b n : ℕ}

theorem correct {d : ℝ} (hd : 0 < d) (hb : w.base = true) (hs : w.start = true)
    (hp : w.a+w.b = P) (n : ℕ) :
    let s := totals (P:ℝ) d (w.z*d) n
    ∃ M : ℝ, 0 < M ∧ s.1 - s.2 = M*correction w (n+1) := by
  have h₁ : w.model.p = (P:ℝ) := by simp [Family.model,← hp]
  have h₂ : w.model.boundary = 0 := by simp [Family.model,hb,hs]
  let r := registers w.model d
  have h₃ : 0 < (r n).m := positive_mass w.model d hd n
  have h₄ : 0 < (r (n+1)).m := positive_mass w.model d hd (n+1)
  have h₅ : 0 < (r (n+2)).m := positive_mass w.model d hd (n+2)
  refine ⟨24*(r n).m^2*(r (n+1)).m^2*(r (n+2)).m^2,by positivity,?_⟩
  simp only [totals,← h₁,show w.z = w.model.z from rfl,
    registers_eq w.model d h₂,update,correction,Nat.add_sub_cancel]
  exact combine (n:=n) (register_log d w hb hs n) (register_log d w hb hs (n+1))
    (register_log d w hb hs (n+2))

theorem sign {d : ℕ} (hd : 1 ≤ d) (hb : w.base = true) (hs : w.start = true)
    (hp : w.a+w.b = P) (ha : (a:ℝ)/d ≤ w.z) (hb' : w.z ≤ (b:ℝ)/d) (n : ℕ) :
    ((totals P d b n).2 < (totals P d a n).1 → 0 < correction w (n+1)) ∧
    ((totals P d b n).1 < (totals P d a n).2 → correction w (n+1) < 0) := by
  have hd' : (0:ℝ) < d := by positivity
  obtain ⟨hp',hn'⟩ := interval (P:=P) (d:=d) ((div_le_iff₀ hd').mp ha)
    ((le_div_iff₀ hd').mp hb') n
  obtain ⟨M,hM,hm⟩ := correct w hd' hb hs hp n
  constructor
  · intro h
    have h' := sub_pos.mpr (hp' h)
    rw [hm] at h'
    exact pos_of_mul_pos_right h' hM.le
  · intro h
    have h' := sub_neg.mpr (hn' h)
    rw [hm] at h'
    exact neg_of_mul_neg_right h' hM.le

end Patterns.Weighted.Second.Bounds
