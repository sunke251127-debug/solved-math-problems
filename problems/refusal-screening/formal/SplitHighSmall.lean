import SplitHighProxy

/-! Soundness and coverage of the bounded tests. The zero-deficit case
is handled algebraically for every order. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


theorem finite_one (f : Frame t c B h w) (b : B ≤ 31) (p : Pendant t c h w D L Z) :
    (w:ℚ)+1+1/D < (peak t c:ℚ)*oneCost B h D L Z := by
  obtain ⟨lo,_,up,hh⟩ := f.bounds
  obtain ⟨d,l,u,r,k⟩ := p
  have dh : D < h := by omega
  have db : D ≤ B := by omega
  have z := layer_spec f (band_spec passed_leaves lo b) d dh
  rw [checkLeaf] at z
  rw [show h-1-D=Z by omega,Bool.or_eq_true] at z
  rcases z with a|a
  · have m := of_decide_eq_true a
    have lt := lift_floor (t:=t) (c:=c) (w:=w) (d:=1) (D:=D) (by decide) (by omega)
      (proxy_floor (Z:=Z) hh l u dh db) (by simpa using m)
    simpa using lt
  · have v := of_decide_eq_true (band_spec a (show max 1 (c*t+c+1-(c*D+w)) ≤ L by omega) u)
    have lt := lift_floor (t:=t) (c:=c) (w:=w) (d:=1) (D:=D) (by decide) (by omega)
      (one_floor (Z:=Z) hh u dh db) (by simpa using v)
    simpa using lt

theorem finite_two (f : Frame t c B h w) (b : B ≤ 15) (p : Regular t c h d D X Y Z)
    (nz : X+Y+Z≠0) :
    (w:ℚ)+1/d+1/D < (peak t c:ℚ)*twoCost B h d D X Y Z := by
  obtain ⟨lo,_,up,hh⟩ := f.bounds
  obtain ⟨m,g,r,n,e,_,s⟩ := p
  have dh : D < h := by omega
  have db : D ≤ B := by omega
  have z := layer_spec f (band_spec passed_pairs lo b) (m.trans g) dh
  have v := band_spec (band_spec z m g) (Nat.zero_le X) (by omega)
  dsimp only at v
  rw [show X+D-d=Y by omega,show h-1-D-X=Z by omega,if_neg nz,if_pos s] at v
  exact lift_floor (by omega) (by omega) (two_floor hh g db) (of_decide_eq_true v)

end Screening.Split.High
