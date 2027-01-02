import Patterns.EventualExpansion
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Second-order expansions with a convergent cubic remainder

The coefficients are c, −a, b in increasing powers of 1/n.
Keeping the scaled remainder avoids any assumption about the
sign of a limit when the first correction vanishes.
-/

noncomputable section
namespace Patterns.Weighted.Second
open Filter Topology Asymptotics

def residual (f : ℕ → ℝ) (c a b : ℝ) (n : ℕ) :=
  (n:ℝ) * (n * (n * (f n - c) + a) - b)

def Expands (f : ℕ → ℝ) (c a b : ℝ) : Prop :=
  ∃ d : ℝ, Tendsto (residual f c a b) atTop (𝓝 d)

variable {f g : ℕ → ℝ} {c a b r p q : ℝ}

namespace Expands

private theorem lower {u : ℕ → ℝ} {v d : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*(u n - v)) atTop (𝓝 d)) :
    Tendsto u atTop (𝓝 v) := by
  have hh := (h.div_atTop tendsto_natCast_atTop_atTop).add_const v
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem second (h : Expands f c a b) :
    Tendsto (fun n : ℕ => (n:ℝ)*(n*(f n-c)+a)) atTop (𝓝 b) := by
  obtain ⟨_,h⟩ := h
  exact lower h

theorem first (h : Expands f c a b) :
    Tendsto (fun n : ℕ => (n:ℝ)*(f n-c)) atTop (𝓝 (-a)) := by
  apply lower (d:=b)
  simpa only [sub_neg_eq_add] using h.second

theorem leading (h : Expands f c a b) : Tendsto f atTop (𝓝 c) := lower h.first

theorem error (h : Expands f c a b) :
    (fun n : ℕ => f n - c + a/n - b/n^2) =O[atTop] (fun n : ℕ => 1/(n:ℝ)^3) := by
  obtain ⟨d,hd⟩ := h
  refine isBigO_of_div_tendsto_nhds ?_ d (hd.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun e => (ne_of_gt (show (0:ℝ) < 1/(n:ℝ)^3 by positivity) e).elim
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [residual,Pi.div_apply]
  field_simp

theorem congr (hf : Expands f c a b) (h : f =ᶠ[atTop] g) : Expands g c a b := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d,hd.congr' ?_⟩
  filter_upwards [h] with n hn
  rw [residual,residual,hn]

theorem const (c : ℝ) : Expands (fun _ => c) c 0 0 := by
  refine ⟨0,?_⟩
  unfold residual
  simp

theorem linear (a : ℝ) : Expands (fun n : ℕ => 1-a/n) 1 a 0 := by
  refine ⟨0,(tendsto_const_nhds (x:=(0:ℝ))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold residual
  field_simp
  ring

theorem add (hf : Expands f c a b) (hg : Expands g r p q) :
    Expands (fun n => f n + g n) (c+r) (a+p) (b+q) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,h'⟩ := hg
  refine ⟨_,(h.add h').congr' ?_⟩
  filter_upwards with n
  unfold residual
  ring

theorem smul (hf : Expands f c a b) (v : ℝ) :
    Expands (fun n => v*f n) (v*c) (v*a) (v*b) := by
  obtain ⟨_,h⟩ := hf
  refine ⟨_,(h.const_mul v).congr' ?_⟩
  filter_upwards with n
  unfold residual
  ring

theorem div_const (hf : Expands f c a b) (v : ℝ) :
    Expands (fun n => f n/v) (c/v) (a/v) (b/v) := by
  simpa only [div_eq_inv_mul] using hf.smul v⁻¹

theorem mul (hf : Expands f c a b) (hg : Expands g r p q) :
    Expands (fun n => f n * g n) (c*r) (a*r+c*p) (b*r+c*q+a*p) := by
  have h := (hf.second.mul hg.first).sub (hg.second.const_mul a)
  obtain ⟨_,h₀⟩ := hf
  obtain ⟨_,h₁⟩ := hg
  refine ⟨_,(((h₀.mul_const r).add (h₁.const_mul c)).add h).congr' ?_⟩
  filter_upwards with n
  unfold residual
  ring

theorem div (hf : Expands f 1 a b) (hg : Expands g 1 p q) :
    Expands (fun n => f n / g n) 1 (a-p) (b-q-(a-p)*p) := by
  have h := (hg.second.const_mul (a-p)).sub (hg.first.const_mul (b-q-(a-p)*p))
  have hlim := hg.leading
  obtain ⟨_,h₀⟩ := hf
  obtain ⟨_,h₁⟩ := hg
  refine ⟨_,(((h₀.sub h₁).add h).div hlim one_ne_zero).congr' ?_⟩
  filter_upwards [hlim.eventually_ne one_ne_zero] with n hn
  simp only [residual,Pi.div_apply]
  field_simp
  ring

end Expands
end Patterns.Weighted.Second
