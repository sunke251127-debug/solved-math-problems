import Patterns.PermanentRate

/-!
# Orientation III wins at width six

At even total compare the left counts directly. For odd
total the denominator has a strict gain from its final
factor, even after allowing the extra boundary term.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {k : ℕ} {u v : Bool}

theorem second_left (hk : 4 ≤ k) : Permanent.left k false true < line k := by
  change (k-2)+(k-3)*(2*k-4) < (k-2)*(2*k-3)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 4+x-2=2+x by omega,show 4+x-3=1+x by omega,
    show 2*(4+x)-4=4+2*x by omega,show 2*(4+x)-3=5+2*x by omega]
  apply Recovery.gap (4+2*x) (by positivity)
  ring

theorem odd_left (hk : 4 ≤ k) (v : Bool) :
    Permanent.left k true v*(2*k+1)^2 < line k*((2*k+3)*(2*k+4)) := by
  have he : Permanent.left k true v ≤ line k+(k-1) := by
    cases v
    · exact le_rfl
    change (k-2)*(2*k-2) ≤ (k-2)*(2*k-3)+(k-1)
    rw [show 2*k-2=2*k-3+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  have hs := odd_factor (by omega : 3 ≤ k) (by decide : 2 ≤ 2) (.inl hk)
  have hl : 0 < line k := by unfold line; exact Nat.mul_pos (by omega) (by omega)
  apply lt_of_le_of_lt ((Nat.mul_le_mul_right _ he).trans hs)
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hl

theorem odd_den (k : ℕ) :
    Permanent.den 6 k false = (2*k+1)^2*((2*k+2)^2*(2*k+3)) ∧
    Permanent.den 6 k true = ((2*k+3)*(2*k+4))*((2*k+2)^2*(2*k+3)) := by
  constructor <;> norm_num [Permanent.den,Permanent.size,rising] <;> ring

theorem left_strict (hk : 4 ≤ k) (he : ¬ (u=false ∧ v=false)) :
    Permanent.left k u v*Permanent.den 6 k false <
      line k*Permanent.den 6 k u := by
  cases u
  · have hv : v=true := by cases v <;> simp_all
    rw [hv]
    exact Nat.mul_lt_mul_of_pos_right (second_left hk) (Permanent.den_pos _ _ _)
  rw [(odd_den k).1,(odd_den k).2,← Nat.mul_assoc,← Nat.mul_assoc (line k)]
  exact Nat.mul_lt_mul_of_pos_right (odd_left hk v) (by positivity)

theorem other_rate (hk : 4 ≤ k) (he : ¬ (u=false ∧ v=false)) :
    Permanent.rate 6 k u v < Permanent.rate 6 k false false := by
  have hd : 0 < (Permanent.den 6 k u:ℝ) := by exact_mod_cast Permanent.den_pos 6 k u
  have hf : 0 < (Permanent.den 6 k false:ℝ) := by exact_mod_cast Permanent.den_pos 6 k false
  rw [Permanent.rate,Permanent.rate,div_lt_div_iff₀ hd hf]
  have hi : Permanent.num 6 k u v*Permanent.den 6 k false <
      Permanent.num 6 k false false*Permanent.den 6 k u := by
    let a := (k+1)*3*2*6
    change (k+1)*Permanent.left k u v*3*2*6*Permanent.den 6 k false <
      (k+1)*line k*3*2*6*Permanent.den 6 k u
    calc
      _ = a*(Permanent.left k u v*Permanent.den 6 k false) := by unfold a; ring
      _ < a*(line k*Permanent.den 6 k u) :=
        Nat.mul_lt_mul_of_pos_left (left_strict hk he) (by unfold a; positivity)
      _ = _ := by unfold a; ring
  exact_mod_cast hi

end Patterns.Weighted.FixedRate
