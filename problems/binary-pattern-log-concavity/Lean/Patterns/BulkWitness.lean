import Patterns.BulkGlobal

/-!
# An exact rational upper test

A strict sign change for the polynomial and a nonpositive gap at
a trial radius suffice. All arithmetic for p = 55 is rational.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Set

theorem upper_test {p : ℕ} {x e z : ℝ} (hp : 14 ≤ p) (hx : 0 < x)
    (h : x < 1) (he : 0 < e) (he' : e < 1) (hz : 0 < z)
    (ht : levelPoly p e z x < 0)
    (hc : excess p (1+mean p x) e + (p+1+e)*p*geom (x^p) ≤ 0) :
    critical p < z := by
  have hp' : 0 < p := by omega
  obtain ⟨y,hy,hi⟩ := transport (by omega : 3 ≤ p) hx h he he' hz ht
  have hb := gap_order hp' hy.1 hy.2 h he he'
  rw [← balance] at hc
  refine (fixed hp hz).2.2.mp ⟨y,⟨hy.1,hy.2.trans h⟩,?_⟩
  rw [profile,hi,div_lt_one (spread_pos hp' hy.1 (hy.2.trans h) he he'),← sub_neg]
  exact hb.trans_le hc

private lemma sign55 :
    levelPoly 55 0.87256908170515 1187190.20276 0.77431075 < 0 := by
  norm_num [levelPoly]

private lemma moments55 :
    1+mean 55 0.77431075 ≤ 4.43082848182597 ∧
    geom ((0.77431075:ℝ)^55) ≤ 0.0000007768572421923252 := by
  norm_num [mean,geom]

theorem fifty_five : critical 55 < 1187190.20276 := by
  apply upper_test (p := 55) (x := 0.77431075) (e := 0.87256908170515)
    (z := 1187190.20276) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sign55
  have hm : 0 ≤ 1+mean 55 0.77431075 :=
    add_nonneg zero_le_one (mean_nonneg (by decide) (by norm_num) (by norm_num))
  apply le_trans (add_le_add
    (excess_mono (Nat.cast_nonneg 55) hm moments55.1
      (by norm_num : (0:ℝ) < 0.87256908170515) (by norm_num))
    (mul_le_mul_of_nonneg_left moments55.2
      (show (0:ℝ) ≤ ((↑(55:ℕ):ℝ)+1+0.87256908170515)*↑(55:ℕ) by norm_num)))
  norm_num [excess]

theorem small_bracket {P : ℕ} (hp : P ≤ 55) :
    window P < firstWeight P ∧ firstWeight P < 1187190.20276 :=
  ⟨window_lt P,((firstWeight_min P).2 ⟨55,hp,by decide,rfl⟩).trans_lt fifty_five⟩

end Patterns.Density.Barrier
