import FrozenArm

/-! Eight numerical cases. In each case the index differs from the
chain index by at most one. The same lower bound handles all eight. -/
namespace Hex.Honey.Branch
set_option autoImplicit false

def Obstacle (q g c : ℕ) :=
  (q=2 ∧ g=2 ∧ 1≤c) ∨ (q=4 ∧ g=2 ∧ 2≤c) ∨
    (q=5 ∧ g=1 ∧ 11≤c) ∨ (q=7 ∧ g=1 ∧ 18≤c)

private theorem charge_cost {q g c d o b n h : ℕ}
    (a : Obstacle q g c) (x : 2≤d) (k : d+b≤3)
    (f : 2*d+6+b=q+4*g+o) (p : 2*n+g=2*h+o+b) (y : b≤o)
    (p' : d+b≤2 ∨ 0<n) :
    2^(d+b)*(X (n+1)).off≤4*(48^o*18^b*(X h).off*c) := by
  have t : d+b≤2 ∨ (X (n+1)).off≤416*(X n).off := by
    rcases p' with e|e
    · exact Or.inl e
    right
    rw [X,step_eq]
    simp only
    have := quarter_X e
    omega
  have n1 := (size_X n).2
  have h1 := (size_X h).2
  have np := scale_X n
  have hp := (scale_X h).2
  rcases a with ⟨rfl,rfl,m⟩|⟨rfl,rfl,m⟩|⟨rfl,rfl,m⟩|⟨rfl,rfl,m⟩
  all_goals
    apply le_trans _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ m))
    rcases (show (d=2 ∧ b=0) ∨ (d=2 ∧ b=1) ∨ (d=3 ∧ b=0) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show o=0 by omega,show h=n+1 by omega]
    omega
  · rw [show o=1 by omega,show h=n by omega]
    omega
  · rw [show o=2 by omega,show h=n by omega]
    omega
  · omega
  · omega
  · rw [show o=0 by omega,show h=n+1 by omega]
    omega
  · rw [show o=1 by omega,show h=n by omega]
    omega
  · obtain rfl : n=h+1 := by omega
    rw [show o=2 by omega]
    omega
  · obtain rfl : n=h+1 := by omega
    rw [show o=3 by omega]
    omega
  · omega
  · omega
  · rw [show o=1 by omega,show h=n by omega]
    omega

theorem obstacle_mass {q g c d o b n h a r : ℕ}
    (A : Obstacle q g c) (x : 2≤d) (k : r≤3) (e : r=d+a+b)
    (f : 2*d+6+b=q+4*g+o) (p : 2*n+g=2*h+o+b) (y : b≤o)
    (p' : r≤2 ∨ 0<n) :
    2^r*(X (n+1)).off ≤ 4*(invoice a o b h*c) := by
  have t := charge_cost A x (show d+b≤3 by omega) f p y (by omega)
  rw [show r=a+(d+b) by omega,pow_add,mul_assoc]
  exact (Nat.mul_le_mul_left (2^a) t).trans_eq (by unfold invoice;ring)

theorem ratio_low (n : ℕ) : 6*(X n).off < 25*(X n).on := by
  cases n with
  | zero => decide
  | succ n =>
    have := (size_X n).2
    have := (size_X n).1
    have : 0<(X n).on := by
      cases n with
      | zero => decide
      | succ j =>
        rw [X,step_eq]
        simp only
        have := (size_X j).2
        omega
    rw [X,step_eq]
    simp only
    omega

theorem price_margin (n : ℕ) :
    649*(4*Charge.total n)<362*(X (n+1)).off := by
  have h := ratio_low n
  rw [← total,Y,Z,M,Vec.sum,show X (n+1)=step (X n) from rfl,step_eq]
  simp only
  omega

theorem defect_price (n r : ℕ) :
    649*(4*(2^r*Charge.total n))<362*(2^r*(X (n+1)).off) := by
  rw [mul_left_comm 4,mul_left_comm 649,mul_left_comm 362]
  exact Nat.mul_lt_mul_of_pos_left (price_margin _) (Nat.two_pow_pos _)

end Hex.Honey.Branch
