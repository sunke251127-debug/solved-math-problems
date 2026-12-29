import Patterns.AxisFlowArcExtract

/-!
# Linear operations on length series

The coefficients are real. We keep the values on
the full punctured disk to allow shifts in both
directions without a convention at the origin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

theorem arc_zero : ArcSeries (fun _ => 0) (fun _ => 0) := by
  intro X _ _
  simp

theorem ArcSeries.add (hf : ArcSeries f F) (hg : ArcSeries g H) :
    ArcSeries (fun n => f n+g n) (fun X => F X+H X) := by
  intro X hx hu
  simpa only [Complex.ofReal_add,add_mul] using (hf X hx hu).add (hg X hx hu)

theorem ArcSeries.sub (hf : ArcSeries f F) (hg : ArcSeries g H) :
    ArcSeries (fun n => f n-g n) (fun X => F X-H X) := by
  intro X hx hu
  simpa only [Complex.ofReal_sub,sub_mul] using (hf X hx hu).sub (hg X hx hu)

theorem ArcSeries.scale (hf : ArcSeries f F) (v : ℝ) :
    ArcSeries (fun n => v*f n) (fun X => v*F X) := by
  intro X hx hu
  simpa only [Complex.ofReal_mul,mul_assoc] using (hf X hx hu).mul_left (v:ℂ)

theorem arc_sum {A : ℕ → ℕ → ℝ} {B : ℕ → ℂ → ℂ}
    (p : ℕ) (h : ∀ j, ArcSeries (A j) (B j)) :
    ArcSeries (fun n => ∑ j ∈ range p, A j n) (fun X => ∑ j ∈ range p, B j X) := by
  intro X hx hu
  simp only [Complex.ofReal_sum,sum_mul]
  exact hasSum_sum fun j _ => h j X hx hu

theorem ArcSeries.congr (hf : ArcSeries f F) (ha : ∀ n, f n = g n)
    (hb : ∀ X, F X = H X) : ArcSeries g H :=
  by rwa [← funext ha,← funext hb]

theorem ArcSeries.next (hf : ArcSeries f F) (h₀ : f 0=0) :
    ArcSeries (fun n => f (n+1)) (fun X => F X/X) := by
  intro X hx hu
  have ht := (hasSum_nat_add_iff' 1).mpr (hf X hx hu)
  rw [sum_range_one,h₀,Complex.ofReal_zero,zero_mul,sub_zero] at ht
  have hX := norm_pos_iff.mp hx
  apply (ht.div_const X).congr_fun
  intro n
  rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hX]

theorem ArcSeries.prev (hf : ArcSeries f F) :
    ArcSeries (fun n => if n=0 then 0 else f (n-1)) (fun X => X*F X) := by
  intro X hx hu
  rw [← hasSum_nat_add_iff' 1,sum_range_one]
  simp only [if_pos rfl,if_pos (show True from trivial),Complex.ofReal_zero,zero_mul,sub_zero,Nat.succ_ne_zero,
    if_false,Nat.add_sub_cancel]
  apply ((hf X hx hu).mul_left X).congr_fun
  intro n
  rw [pow_succ]
  ring

end Patterns.Weighted.AxisFlow
