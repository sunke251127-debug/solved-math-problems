import Patterns.DimerHull

/-! Two replacement positions suffice for any minor of four
nonnegative linear functionals. In particular this applies to the
Toeplitz minors and to the slope comparison. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {S : Coeffs → Prop} {X : Coeffs}

theorem Hull.nonneg (hx : Hull S X) (f : Test) (hf : ∀ Y, S Y → 0 ≤ f Y) : 0 ≤ f X := by
  have h := hx.linear (f:=-f) (fun Y hy => neg_nonpos.mpr (hf Y hy))
  simpa using h

theorem Hull.minor (hx : Hull S X) (a b c d : Test)
    (ha : ∀ Y, S Y → 0 ≤ a Y) (hc : ∀ Y, S Y → 0 ≤ c Y)
    (hd : ∀ Y, S Y → 0 ≤ d Y)
    (ht : Two S (fun Y => a Y*b Y ≤ c Y*d Y)) : a X*b X ≤ c X*d X := by
  have ha' := hx.nonneg a ha
  have hc' := hx.nonneg c hc
  have hd' := hx.nonneg d hd
  by_contra! h
  have hp : 0 < a X := by
    rcases ha'.eq_or_lt with hh|hh
    · rw [← hh,zero_mul] at h; exact (h.not_ge (mul_nonneg hc' hd')).elim
    exact hh
  let u := (a X*b X-c X*d X)/(c X+1)
  have hg : 0 < c X+1 := by positivity
  have hu : 0 < u := div_pos (sub_pos.mpr h) hg
  have he : u*(c X+1)=a X*b X-c X*d X := div_mul_cancel₀ _ hg.ne'
  let r := (d X+u)/a X
  have hr : r*a X=d X+u := div_mul_cancel₀ _ hp.ne'
  have hs : Two S (fun Y => 0 < (r • a-d) Y → (b-r • c) Y ≤ 0) := by
    intro A hA B hB x y h1 h2
    let Y := x • A+y • B
    have hy : Hull S Y := ((Hull.entry hA).scale h1).add ((Hull.entry hB).scale h2)
    have ht' : a Y*b Y ≤ c Y*d Y := ht A hA B hB x y h1 h2
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    intro hw
    change 0 < r*a Y-d Y at hw
    have hy' := hy.nonneg a ha
    have hv : 0 < a Y := by
      rcases hy'.eq_or_lt with hh|hh
      · rw [← hh,mul_zero] at hw; linarith only [hy.nonneg d hd,hw]
      exact hh
    change b Y-r*c Y ≤ 0
    apply nonpos_of_mul_nonpos_left _ hv
    linarith only [ht',mul_le_mul_of_nonneg_left (sub_pos.mp hw).le (hy.nonneg c hc)]
  have hv := hx.separate hs (show 0 < (r • a-d) X by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hr]; linarith)
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hv
  linarith only [he,hu,mul_le_mul_of_nonneg_right hv hp.le,congrArg (fun x => x*c X) hr]

def coeffAt (n : ℕ) : Test := LinearMap.proj n

def lengthAt (n : ℕ) : Test := (n:ℝ) • coeffAt n

def halfAt (n : ℕ) : Test where
  toFun X := halfSum X n
  map_add' X Y := by
    simp only [halfSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Length.add_right]; ring
  map_smul' r X := by
    simp only [halfSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,right_scale,RingHom.id_apply]; ring

theorem Hull.kernel (hx : Hull S X) (ht : Two S Kernel) : Kernel X := by
  have hn (n : ℕ) (Y : Coeffs) (hy : S Y) : 0 ≤ coeffAt n Y := (ht.one hy).nn n
  have hz := hx.linear (f:=coeffAt 0) (fun Y hy => (ht.one hy).zero.le)
  have hi (n : ℕ) : 0 ≤ X n := hx.nonneg (coeffAt n) (hn n)
  refine ⟨le_antisymm hz (hi 0),hi,?_⟩
  intro i j d hij
  exact hx.minor (coeffAt i) (coeffAt (j+d)) (coeffAt (i+d)) (coeffAt j)
    (hn _) (hn _) (hn _) (fun A hA B hB x y h1 h2 => (ht A hA B hB x y h1 h2).cross i j d hij)

theorem Hull.slope (hx : Hull S X) (hk : Two S Kernel) (ht : Two S Slope) : Slope X := by
  have hn (i : ℕ) (Y : Coeffs) (hy : S Y) : 0 ≤ lengthAt i Y :=
    mul_nonneg (Nat.cast_nonneg _) ((hk.one hy).nn i)
  have hh (i : ℕ) (Y : Coeffs) (hy : S Y) : 0 ≤ halfAt i Y :=
    add_nonneg (mul_nonneg (by norm_num) ((hk.one hy).nn i))
      (convolve_nn unit_kernel.nn (hk.one hy).nn _)
  intro i j hij
  exact hx.minor (lengthAt j) (halfAt i) (lengthAt i) (halfAt j) (hn _) (hn _) (hh _)
    (fun A hA B hB x y h1 h2 => ht A hA B hB x y h1 h2 i j hij)

end Patterns.Weighted.Dimer
