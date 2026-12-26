import Patterns.JointForm
import Mathlib.Tactic.LinearCombination

/-!
# Two-variable comparisons near reciprocal length zero

A regular expression has an exact two-point difference with continuous
coefficients at the diagonal point. This elementary calculus is closed
under rational operations where denominators stay nonzero. Later we
use the signs of the two coefficients to compare adjacent lengths.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Filter Topology

abbrev Point := ℝ × ℝ
abbrev Pair := Point × Point

def origin (t : ℝ) : Point := (t,0)
def diagonal (t : ℝ) : Pair := (origin t,origin t)

def slopeLaw (f : Point → ℝ) (a b : Pair → ℝ) (x : Pair) : Prop :=
  f x.1 - f x.2 =
    (x.1.1-x.2.1)*a x + (x.1.2-x.2.2)*b x

structure Regular (t : ℝ) (f : Point → ℝ) : Prop where
  near : ∀ᶠ x in 𝓝 (origin t), ContinuousAt f x
  variation : ∃ a b : Pair → ℝ,
    ContinuousAt a (diagonal t) ∧ ContinuousAt b (diagonal t) ∧
    ∀ᶠ x in 𝓝 (diagonal t), slopeLaw f a b x

namespace Regular

variable {t : ℝ} {f g : Point → ℝ}

theorem continuous (hf : Regular t f) : ContinuousAt f (origin t) :=
  hf.near.self_of_nhds

theorem left (hf : Regular t f) :
    ContinuousAt (fun p : Pair => f p.1) (diagonal t) :=
  (show ContinuousAt f (diagonal t).1 from hf.continuous).comp continuousAt_fst

theorem right (hf : Regular t f) :
    ContinuousAt (fun p : Pair => f p.2) (diagonal t) :=
  (show ContinuousAt f (diagonal t).2 from hf.continuous).comp continuousAt_snd

theorem const (c : ℝ) : Regular t (fun _ => c) :=
  ⟨Eventually.of_forall fun _ => continuousAt_const,fun _ => 0,fun _ => 0,
    continuousAt_const,continuousAt_const,Eventually.of_forall fun _ => by simp [slopeLaw]⟩

theorem fst : Regular t (fun x => x.1) :=
  ⟨Eventually.of_forall fun _ => continuousAt_fst,fun _ => 1,fun _ => 0,
    continuousAt_const,continuousAt_const,Eventually.of_forall fun _ => by simp [slopeLaw]⟩

theorem snd : Regular t (fun x => x.2) :=
  ⟨Eventually.of_forall fun _ => continuousAt_snd,fun _ => 0,fun _ => 1,
    continuousAt_const,continuousAt_const,Eventually.of_forall fun _ => by simp [slopeLaw]⟩

theorem add (hf : Regular t f) (hg : Regular t g) :
    Regular t (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf.variation
  obtain ⟨c,d,hc,hd,k⟩ := hg.variation
  refine ⟨(hf.near.and hg.near).mono (fun _ h => h.1.add h.2),_,_,
    ha.add hc,hb.add hd,?_⟩
  filter_upwards [h,k] with x hx kx
  unfold slopeLaw at hx kx ⊢
  simp only [Pi.add_apply]
  linear_combination hx + kx

theorem mul (hf : Regular t f) (hg : Regular t g) :
    Regular t (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf.variation
  obtain ⟨c,d,hc,hd,k⟩ := hg.variation
  refine ⟨(hf.near.and hg.near).mono (fun _ h => h.1.mul h.2),_,_,
    (ha.mul hg.left).add (hf.right.mul hc),(hb.mul hg.left).add (hf.right.mul hd),?_⟩
  filter_upwards [h,k] with x hx kx
  unfold slopeLaw at hx kx ⊢
  simp only [Pi.add_apply,Pi.mul_apply]
  linear_combination g x.1 * hx + f x.2 * kx

theorem sub (hf : Regular t f) (hg : Regular t g) :
    Regular t (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem inv (hf : Regular t f) (hn : f (origin t) ≠ 0) :
    Regular t (fun x => (f x)⁻¹) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf.variation
  have hc := hf.left.mul hf.right
  have hh : f (diagonal t).1 * f (diagonal t).2 ≠ 0 := mul_ne_zero hn hn
  refine ⟨?_,_,_,ha.neg.div hc hh,hb.neg.div hc hh,?_⟩
  · filter_upwards [hf.near,hf.continuous.eventually_ne hn] with x hx h'
    exact hx.inv₀ h'
  filter_upwards [h,hf.left.eventually_ne hn,hf.right.eventually_ne hn] with x hx h₁ h₂
  unfold slopeLaw at hx ⊢
  simp only [Pi.div_apply,Pi.mul_apply]
  field_simp
  linear_combination -hx

theorem div (hf : Regular t f) (hg : Regular t g) (hn : g (origin t) ≠ 0) :
    Regular t (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem pow (hf : Regular t f) (k : ℕ) : Regular t (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (t:=t) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

end Regular
end Patterns.Weighted.Turning
