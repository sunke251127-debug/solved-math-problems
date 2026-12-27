import IntegerBasis

/-! The comparison needed before the next hub. A strict inequality
in either test makes at least one output coordinate strictly larger. -/
namespace Hex.Honey.Branch
variable {u v w z : Vec}

def Beats (x y : Vec) := y.off ≤ x.off ∧ y.sum ≤ x.sum
def Exact (x y : Vec) := x.off=y.off ∧ x.sum=y.sum

theorem exact_eq : Exact u v ↔ u=v := by
  constructor
  · rintro ⟨x,y⟩
    apply ext x
    unfold Vec.sum at y
    omega
  rintro rfl
  exact ⟨rfl,rfl⟩

theorem mix_off (a b : ℕ) (u v) : (mix a b u v).off=a*u.off+b*v.off := rfl
theorem mix_sum (a b : ℕ) (u v) : (mix a b u v).sum=a*u.sum+b*v.sum := by
  simp only [Vec.sum,mix]
  ring

theorem Beats.mix_le (x : Beats u v) (y : Beats w z) (a b : ℕ) :
    Beats (mix a b u w) (mix a b v z) := by
  rw [Beats,mix_off,mix_off,mix_sum,mix_sum]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_left a x.1) (Nat.mul_le_mul_left b y.1),
    Nat.add_le_add (Nat.mul_le_mul_left a x.2) (Nat.mul_le_mul_left b y.2)⟩

theorem Beats.mix_eq (x : Beats u v) (y : Beats w z) {a b : ℕ} (h : 0<a) (g : 0<b) :
    mix a b u w=mix a b v z ↔ u=v ∧ w=z := by
  rw [← exact_eq,← exact_eq (u:=u),← exact_eq (u:=w)]
  simp only [Exact,mix_off,mix_sum]
  have c {i j k l : ℕ} (p : j ≤ i) (q : l ≤ k) :
      a*i+b*k=a*j+b*l ↔ i=j ∧ k=l := by
    refine ⟨fun e => ⟨?_,?_⟩,?_⟩
    · by_contra r
      have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne p (Ne.symm r)) h
      have := Nat.mul_le_mul_left b q
      omega
    · by_contra r
      have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne q (Ne.symm r)) g
      have := Nat.mul_le_mul_left a p
      omega
    rintro ⟨rfl,rfl⟩
    rfl
  rw [c x.1 y.1,c x.2 y.2]
  tauto

theorem Beats.cross (h : Beats u v) (b) : (H v).get b ≤ (H u).get b := by
  unfold Beats Vec.sum at h
  cases b <;> simp only [H,Vec.get,Bool.false_eq_true,if_false,if_true] <;> omega

theorem H_inj : Function.Injective H := by
  intro u v h
  have := congrArg Vec.off h
  have := congrArg Vec.on h
  simp only [H] at *
  apply ext <;> omega

theorem H_Y (n : ℕ) : H (Y 0 n)=X (n+1) := rfl

theorem Y_off_bound (n : ℕ) : (Y n 0).off ≤ 56*14^n ∧ (Y n 0).sum ≤ 64*14^n := by
  have h : (Z n 0).off ≤ 14^n ∧ (Z n 0).on ≤ 14^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Z,pow_succ]
      simp only [E]
      omega
  simp only [Y,M,Vec.sum]
  omega

theorem Y_three (n : ℕ) (p : 3 ≤ n) : (Y n 0).sum < 54*14^n := by
  have step (k : ℕ) : (Y (k+1) 0).sum ≤ 14*(Y k 0).sum := by
    simp only [Y,Z,E,M,Vec.sum]
    omega
  induction n, p using Nat.le_induction with
  | base => decide
  | succ k l ih =>
    rw [pow_succ]
    have := step k
    omega

end Hex.Honey.Branch
