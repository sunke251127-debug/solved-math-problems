import AnnualSteps

/-! Fifth differences along an arithmetic progression and an embedding into every fourth order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def sample (f : ℕ → ℤ) (p n : ℕ) :=
  f (n+p*5) - 5*f (n+p*4) + 10*f (n+p*3) - 10*f (n+p*2) + 5*f (n+p) - f n

theorem sample_ok (f : ℕ → ℤ) (p n : ℕ) : tower p 5 f n=sample f p n := by
  simp only [sample,tower,jump]
  rw [show n+p+p+p+p+p=n+p*5 by omega,show n+p+p+p+p=n+p*4 by omega,
    show n+p+p+p=n+p*3 by omega,show n+p+p=n+p*2 by omega]
  omega

def quartic (a b c d e : ℤ) (n : ℕ) : ℤ :=
  a*(n:ℤ)^4+b*(n:ℤ)^3+c*(n:ℤ)^2+d*(n:ℤ)+e

theorem vanish (a b c d e : ℤ) (p n : ℕ) :
    sample (quartic a b c d e) p n=0 := by
  unfold sample quartic
  push_cast
  ring

def Pieces (p : ℕ) (f : ℕ → ℤ) :=
  ∀ n, ∃ s a b c d e : ℤ, s≠0 ∧ ∀ j : ℕ, s*f (n+p*j)=quartic a b c d e (n+p*j)

theorem killed (h : Pieces p f) : Stops p 5 f := by
  intro n
  obtain ⟨s,a,b,c,d,e,z,h⟩ := h n
  have a₀ := h 0
  have a₁ := h 1
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at a₀ a₁
  rw [sample_ok]
  suffices s*sample f p n=0 from (mul_eq_zero.mp this).resolve_left z
  rw [← vanish a b c d e p n]
  unfold sample
  simp only [mul_add,mul_sub,mul_left_comm s (5:ℤ),mul_left_comm s (10:ℤ),h,a₀,a₁]

theorem tower_eq (h : ∀ i, f (n+p*i)=g (m+q*i)) (d : ℕ) :
    tower p d f n=tower q d g m := by
  induction d generalizing n m with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using h 0
  | succ d ih =>
    rw [tower,tower,jump,jump,ih h]
    have e : ∀ i, f (n+p+p*i)=g (m+q+q*i) := by
      intro i
      have g := h (i+1)
      rw [Nat.mul_succ,Nat.mul_succ,show n+(p*i+p)=n+p+p*i by omega,
        show m+(q*i+q)=m+q+q*i by omega] at g
      exact g
    rw [ih e]

def side (n : ℕ) : ℤ := 2*(((n^2/4:ℕ):ℤ)+1)

def total (f : ℕ → ℤ) (t : ℕ) :=
  if (t+3)%4=2 then f ((t+3)/4)
  else if (t+3)%4=1 then side ((t+3)/4)
  else 2

theorem total_period (t : p=4*q) (a : Stops q 5 f) (b : Stops q 5 side) :
    Stops p 5 (total f) := by
  subst p
  intro n
  have e (i : ℕ) : n+4*q*i+3=n+3+4*(q*i) := by ring
  have r (i : ℕ) : (n+4*q*i+3)%4=(n+3)%4 := by rw [e];omega
  have s (i : ℕ) : (n+4*q*i+3)/4=(n+3)/4+q*i := by rw [e];omega
  by_cases u : (n+3)%4=2
  · rw [← a ((n+3)/4)]
    apply tower_eq
    intro i
    simp only [total,r,s,if_pos u]
  by_cases v : (n+3)%4=1
  · rw [← b ((n+3)/4)]
    apply tower_eq
    intro i
    simp only [total,r,s,if_pos v,if_neg u]
  have flat : Stops q 5 (fun _ => 2) := by
    intro j
    rw [sample_ok]
    unfold sample
    norm_num
  rw [← flat ((n+3)/4)]
  apply tower_eq
  intro i
  simp only [total,r,if_neg u,if_neg v]

end Shores.Annual
end Hex.Honey
