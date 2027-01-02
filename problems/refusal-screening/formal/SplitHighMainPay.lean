import SplitHighParameters

/-! The primary probability and an estimate for the natural scale of
the additional probabilities. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem Frame.square (f : Frame t c B h w) : B*B ≤ peak t c := by
  have ht := f.order
  have hc := f.cap
  have hs := f.side
  have u : 3*t+2*c ≤ t*t := by
    by_cases z : t=4
    · subst t;omega
    have : 5 ≤ t := by omega
    nlinarith
  have k := Nat.mul_le_mul_left (c-2) u
  have e := f.max
  have v : 2*peak t c+ (c-2)*(3*t+2*c)=2*(B*B)+(c-2)*(t*t) := by
    have ew := congrArg (fun i => i*i) e
    have g : c-2+2=c := by omega
    nlinarith only [ew,e,peak_eq t c,
      congrArg (fun i => i*(t*t)) g,congrArg (fun i => i*(3*t+2*c)) g]
  omega

theorem Frame.size_rel (f : Frame t c B h w) :
    t+1 ≤ h ∧ h ≤ B+1 ∧ B ≤ 2*(h-1) ∧ 5 ≤ h ∧ 5 ≤ B := by
  obtain ⟨_,_,_,_,_,_,_⟩ := f
  omega

theorem Frame.primary (f : Frame t c B h w) :
    (w:ℚ)*(h-1)+2 ≤ 2*(peak t c:ℚ)/h ∧
      (2*(peak t c:ℚ)/h ≤ (w:ℚ)*(h-1)+2 → w=c) := by
  obtain ⟨ht,hc,hs,_,_,u,z⟩ := f
  have hp : 0 < (h:ℚ) := by exact_mod_cast (show 0 < h by omega)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have e : ((w:ℚ)*(h-1)+2)*h = w*(h:ℚ)*h + 2*h - w*h := by ring
  rw [e,sub_le_iff_le_add,le_sub_iff_add_le]
  by_cases y : w=c
  · have a : h=t+1 := by omega
    rw [a,y]
    refine ⟨?_,fun _ => rfl⟩
    exact_mod_cast (show c*(t+1)*(t+1)+2*(t+1) ≤ 2*peak t c+c*(t+1) by
      nlinarith [peak_eq t c])
  have a : w*(t+h) ≤ (c-1)*(2*t+2) := by
    have v : w ≤ c-1 := by omega
    have g := Nat.mul_le_mul_left (c-1-w) (show w ≤ 2*t+2 by omega)
    have r : c-1-w+(2*t+2)=t+h := by omega
    have b : w+(c-1-w)=c-1 := by omega
    rw [← r]
    nlinarith only [g,congrArg (fun i => i*(2*t+2)) b]
  have b := Nat.mul_le_mul_right (t+1) (show 2*(c-1) ≤ t-1 by omega)
  have n : w*(t+h)+2 < t*(t+1) := by
    nlinarith [congrArg (fun i => i*(t+1)) (show t-1+1=t by omega)]
  have g := Nat.mul_lt_mul_of_pos_left n (show 0 < c-w by omega)
  have id : w*h*h + 2*h < 2*peak t c+w*h := by
    have e2 := congrArg (fun r => r*(w*(t+h)+2)) (show c-w+t+1=h by omega)
    have e3 := congrArg (fun r => r*(t*(t+1))) (show c-w+w=c by omega)
    nlinarith only [e2,e3,g,peak_eq t c]
  have r : (w:ℚ)*h*h+2*h < 2*peak t c+(w:ℚ)*h := by exact_mod_cast id
  exact ⟨r.le,fun e => (r.not_ge e).elim⟩

end Screening.Split.High
