import Patterns.PeakQuadratic

/-!
# A finite certificate for a strict lower bound on a threshold

Every premise of `certify` is rational arithmetic when m, A, B and c
are rational. The conclusion quantifies over all real radii.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier Real

def trial (p : ℕ) (A : ℝ) := 1-A/p

variable {p : ℕ} {x z A B m c : ℝ}

def DepthBound (p : ℕ) (c : ℝ) : Prop :=
  ∀ {x z d : ℝ}, 0 < x → x < 1 → 0 < z → 0 ≤ d →
    (1+d)*profile p x z ≤ 1 → c*exp (5.89*d) < z

theorem DepthBound.lt (hc : DepthBound p c) (hp : 14 ≤ p) : c < critical p := by
  have hs : (hit {p} 1).Nonempty := attainable.mpr ⟨p,Set.mem_singleton p,hp⟩
  obtain ⟨hz,q,hq,hq',x,hx,he⟩ := (first le_rfl hs).1
  rw [Set.mem_singleton_iff] at hq
  subst q
  simpa [critical] using hc hx.1 hx.2 hz (le_refl 0) (by simpa using he)

def result (p : ℕ) (m A B : ℝ) :=
  price p A B (trial p A) * (1+(height p m A B (trial p A^p)-0.000000000001))

theorem certify (hp : 37 ≤ p) (hp' : p ≤ 74)
    (hu : c ≤ 1187300) (hA : 12 ≤ A) (hA' : A < p)
    (ht : edge p^(p-1) ≤ 0.000003)
    (hm : 1187300*(12^3*edge p^(p-2)) ≤ (p:ℝ)^2*2*0.999997^2)
    (hr : Check p m A B (trial p A^p) (trial p A))
    (hv : c < result p m A B) : DepthBound p c := by
  have hi : 0 < p := by omega
  have hA0 : 0 < A := by linarith
  have h1 : 0 < trial p A := by
    unfold trial
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hA')
  have h2 : trial p A < 1 := by unfold trial; exact sub_lt_self 1 (by positivity)
  have h3 : A = radius p (trial p A) := by
    unfold radius trial
    field_simp
    ring
  intro x z d hx h hz hd hl
  by_contra! ht'
  have hu' := ht'.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
  have hy := radius_depth hp hp' hx h hz hd hl
  have hy' : 12 ≤ radius p x := by linarith
  have he := share_bounds hi hx h hz
  have ha := (tilt_range (by linarith : 0 < radius p x) he.1 he.2).1
  have ha' := tilt_le hp hx h hz hd hu' rfl hy rfl ht hm
  have hq := tiny hp hx hy' ht
  have hf := scaled_gap hi hp' hx h hz hd hl hq rfl hy' rfl ha'
  have hs := hr.certify (by positivity) hy' ha ha' (pow_pos hx _).le hq
    (nearby hp hx hy' h1 h3 hA ht) (at_anchor hp hx h1 h3) hd hf
  have hb := support_le hp hx h hz h1 h2 hr.signs.1 hr.signs.2 h3 rfl rfl hq
  have hv' : c < z/exp (5.89*d) := by
    refine lower (v := height p m A B (trial p A^p)-0.000000000001)
      (div_pos hz (exp_pos _)) (price_pos hi h1 hr.signs.1 hr.signs.2) ?_ hv
    rw [log_div hz.ne' (exp_pos _).ne',log_exp]
    linarith only [hs,hb]
  exact ht'.not_gt ((lt_div_iff₀ (exp_pos _)).mp hv')

end Patterns.Density.Peak
