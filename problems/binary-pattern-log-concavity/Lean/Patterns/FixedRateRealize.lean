import Patterns.FixedRateSharp

/-!
# An exact family realizing each finite full-degree ratio

Use orientation IV and any split of p. The ordinary score
is 2m+1 and the right entry with m+1 dimers has d units of
slack. There is no boundary term.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis Joint

variable {p a b m d : ℕ} {c : Center}

def trial (p d t : ℕ) := (t:ℝ)*Ratio.A p t (d+p+1)

theorem factor_exact (m : ℕ) (v : ℝ) :
    (((2*m+1:ℕ):ℝ)+2)*
      (((((2*m+1:ℕ):ℝ)+1)*((2*m+1+1:ℕ):ℝ))/(4*((m:ℝ)+1)^2)*v) =
        ((2*m+3:ℕ):ℝ)*v := by
  push_cast
  field_simp
  ring

theorem literal_trial (hp : 2 ≤ p) (hb : c.base=true) (hs : c.start=true)
    (hw : c.p=p) (hk : c.k=2*m+1)
    (hn : c.n=(m+1)*p+(2*m+3)+d) :
    Ratio.needed c ≤ c.n ∧ normalized c = trial p d (2*m+3) := by
  have hr : c.k+rowShift c=2*m+1 := by simp [rowShift,hb,hs,hk]
  have ht : c.k+degreeShift c=2*m+1+1 := by simp [degreeShift,hb,hs,hk]
  have he : boundary c = 0 := by simp [boundary,hb,hs]
  have ho : offset c = 0 := by simp [offset,hb,hs]
  have h : Ratio.needed c ≤ c.n := by
    rw [Ratio.needed,hr,ht,ho,he,hw,hn,show (2*m+1)/2=m by omega]
    rw [Nat.add_mul m 1 p,one_mul]
    split <;> omega
  have hl : c.n = offset c+(m+1)*c.p+(2*m+1+1)+1+d := by
    rw [ho,hw,hn]
    omega
  obtain ⟨hl',hm,hu⟩ := Ratio.three c hr ht hl
  refine ⟨h,?_⟩
  rw [of_limit (by omega : 2 ≤ c.p) (full_limit h),Ratio.odd_scaled c hr,
    neg_neg,hl',hm,hu,he,Nat.cast_zero,zero_mul,hw,hk,
    Ratio.coefficient d (2*m+1) m (by omega : 1 ≤ p)
      (show 1 ≤ 2*m+1+1 by omega)]
  exact factor_exact m (Ratio.A p (2*m+3) (d+p+1))

theorem trial_word (hp : 2 ≤ p) (hab : a+b=p) (m d : ℕ) :
    ∃ c : Center, c.a=a ∧ c.b=b ∧ c.base=true ∧ c.start=true ∧
      c.k=2*m+1 ∧ Ratio.needed c ≤ c.n ∧ 0 < c.row 0 c.k ∧
      normalized c = trial p d (2*m+3) := by
  let c : Center :=
    ⟨true,true,a,b,(m+1)*p+(2*m+3)+d,2*m+1,by omega,by omega,by omega⟩
  obtain ⟨hn,hu⟩ := literal_trial (c:=c) (m:=m) (d:=d) hp rfl rfl hab rfl rfl
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,hn,?_,hu⟩
  have hp' : 2 ≤ c.p := by change 2 ≤ a+b; omega
  apply (c.support_fixed le_rfl hp' c.k).mpr
  change 2*(2*m+1)+1 ≤ (m+1)*p+(2*m+3)+d
  have h := Nat.mul_le_mul_left (m+1) hp
  omega

end Patterns.Weighted.FixedRate
