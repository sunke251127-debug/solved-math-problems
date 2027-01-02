import SplitScaling

/-! The wide row rule and the rounding term can only improve the gap. -/
namespace Screening.Split.Packet

open Wide

theorem eta_mono {t d e₁ e₂ x a : ℚ} (k : Row) (u v h : ℚ)
    (tp : 0 < t) (ap : 0 < a) (he : e₁ ≤ e₂) :
    partCost t d e₁ x a u v h k ≤ partCost t d e₂ x a u v h k := by
  unfold partCost unitCost
  apply sub_le_sub _ (le_refl _)
  apply sub_le_sub _ (le_refl _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold loss
  linarith only [he]

theorem fee_identity {t x a : ℚ} (d e z w u v h : ℚ)
    (tp : 0 < t) (xp : 0 < x) (ap : 0 < a) :
    let j := 24*(t-1)
    unitCost t x (loss rat x d t e w) w j (t-1) a u v h -
      unitCost t x (loss rat x d t e z) z j (t-1) a u v h =
        (z-w)/(24*t)*((x+1)/a - gain u v h / x) := by
  dsimp only [unitCost]
  have same (r s p q j : ℚ) : (r-j-p)-(s-j-q)=r-s-(p-q) := by ring
  rw [same]
  unfold loss rat
  push_cast
  field_simp
  ring

theorem rule_mono {x d t a u v h : ℚ} (e : ℚ)
    (ht : 4 ≤ t) (xd : d+4 ≤ 2*x) (qx : t-1 ≤ x)
    (up : 0 ≤ u) (ux : u ≤ x+1) (vp : 0 ≤ v)
    (ap : 0 < a) (au : a ≤ t-1) (hp : 0 < h) :
    partCost t d e x a u v h .large ≤ partCost t d e x a u v h .wide := by
  have tp : 0 < t := by linarith
  have xp : 0 < x := by linarith
  have z := large_tax ht xd
  have gu : gain u v h ≤ u := mul_le_of_le_one_right up (max_le (by decide)
      (sub_le_self _ (div_nonneg vp hp.le)))
  have cmp := (div_le_div_of_nonneg_right (gu.trans ux) xp.le).trans
    (div_le_div_of_nonneg_left (by linarith) ap (au.trans qx))
  apply sub_nonneg.mp
  have eq := fee_identity d e (tax rat .large x (t-1) d t) (24*(t-1)) u v h tp xp ap
  have q0 := mul_nonneg (div_nonneg (sub_nonneg.mpr z)
    (show 0 ≤ 24*t by positivity)) (sub_nonneg.mpr cmp)
  rw [← eq] at q0
  exact q0

theorem Setting.mono (f : Setting) {k : Row} {x : ℕ} {a u v h : ℚ}
    (p : Permitted f.b x (f.t-1) f.l k) (up : 0 ≤ u) (ux : u ≤ x+1) (vp : 0 ≤ v)
    (ap : 0 < a) (au : a ≤ (f.t:ℚ)-1) (hp : 0 < h) :
    partCost f.t f.d (eta rat f.b f.d f.t) x a u v h k ≤
    partCost f.t f.d (exactEta f.d f.m f.t) x a u v h (f.rule x) := by
  have tp : (0:ℚ) < f.t := by linarith [f.htq]
  refine (eta_mono k u v h tp ap (f.lay.eta_lower f.htq f.ml f.mu)).trans ?_
  rcases p with rfl|⟨lt,qx,rfl⟩
  · exact le_rfl
  have hx : f.d+4 ≤ 2*x := by
    have a := f.lay.large (show f.l<x by exact_mod_cast lt)
    omega
  unfold Setting.rule
  rw [actual,if_pos lt,if_pos qx]
  exact rule_mono _ f.htq (by exact_mod_cast hx) qx up ux vp ap au hp

end Screening.Split.Packet
