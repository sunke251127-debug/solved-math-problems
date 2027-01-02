import SplitHighRounding

/-! Several possible leaf counts can be checked together via a lower
bound on the head probability. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem head_linear {x l : ℚ} (l1 : 1 ≤ l) (h : l < x) :
    headPay x 1 + (l-1)/(x*(x-1)*(x-1)) ≤ headPay x l := by
  have hx : 0 < x := by linarith
  have hw : 0 < x-1 := by linarith
  have hl : 0 < x-l := by linarith
  have v := div_le_div_of_nonneg_left (sub_nonneg.mpr l1)
    (show 0 < x*(x-1)*(x-l) by positivity)
    (mul_le_mul_of_nonneg_left (show x-l ≤ x-1 by linarith)
      (show 0 ≤ x*(x-1) by positivity))
  apply le_trans (add_le_add_right v _)
  unfold headPay
  exact le_of_eq (by field_simp;ring)

theorem proxy_floor (hh : 3 ≤ h) (ll : 1 ≤ L) (ld : L ≤ D)
    (dh : D < h) (db : D ≤ B) :
    (proxy B h D Z:ℚ) ≤ oneCost B h D L Z * N := by
  let y := min (N/(h*(h-1)*(h-1))) (heavyN h (B-D))
  have a := head_floor (show 1 < h by omega)
  rw [Nat.cast_one] at a
  have b := heavy_floor hh (B-D)
  rw [Nat.cast_sub db] at b
  have ib : (y:ℚ) ≤ heavy h ((B:ℚ)-D)*N :=
    le_trans (by exact_mod_cast (show y ≤ heavyN h (B-D) from min_le_right _ _)) b
  have ia : (y:ℚ) ≤ N / ((h:ℚ)*(h-1)*(h-1)) := by
    have w := quotient N (h*(h-1)*(h-1))
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have z : (y:ℚ) ≤ ((N/(h*(h-1)*(h-1)):ℕ):ℚ) := by exact_mod_cast min_le_left _ _
    refine (z.trans w).trans (le_of_eq ?_)
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
  have l1 : 1 ≤ (L:ℚ) := by exact_mod_cast ll
  have l2 : (L:ℚ) < h := by exact_mod_cast ld.trans_lt dh
  have l3 : (L:ℚ) ≤ D := by exact_mod_cast ld
  have r := mul_le_mul_of_nonneg_right (head_linear l1 l2) Npos.le
  have y1 := mul_le_mul_of_nonneg_left ia (sub_nonneg.mpr l1)
  have y2 := mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr l3)
  have z := mul_le_mul_of_nonneg_left (wind_floor hh B) (show (0:ℚ) ≤ Z by positivity)
  change ((2*headN h 1+(D-1)*y+Z*windN h B:ℕ):ℚ) ≤ oneCost B h D L Z * N
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (ll.trans ld),
    Nat.cast_one,oneCost]
  simp only [div_eq_mul_inv] at r y1
  linarith only [a,r,y1,y2,z]

theorem up_spec {p : ℕ → Bool} {n i : ℕ} (h : up n p=true) (lt : i < n) :
    p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [up,Bool.and_eq_true] at h
    by_cases eq : i=n
    · exact eq.symm ▸ h.1
    exact ih h.2 (by omega)

theorem band_spec {p : ℕ → Bool} {l u i : ℕ}
    (h : band l u p=true) (lo : l ≤ i) (hi : i ≤ u) : p i=true := by
  have w := up_spec h (show i-l < u+1-l by omega)
  simpa only [Nat.sub_add_cancel lo] using w

theorem Frame.bounds (f : Frame t c B h w) :
    5 ≤ B ∧ t+1 ≤ h ∧ h ≤ B+1 ∧ 3 ≤ h := by
  rcases f with ⟨_,_,_,_,_,_,_⟩
  omega

theorem layer_spec {p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (f : Frame t c B h w) (k : layer p B=true) (low : 2 ≤ D) (high : D < h) :
    p t c B h w D=true := by
  obtain ⟨_,hc,sc,b,z,u,v⟩ := f
  have q := band_spec k hc (by omega)
  have y := band_spec q z u
  dsimp only at y
  rw [show B+1-c=t by omega,show B+2-w=h by omega] at y
  exact band_spec y low (by omega)

end Screening.Split.High
