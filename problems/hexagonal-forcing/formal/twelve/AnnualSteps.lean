import Basics

/-! A common-step lemma for integer-valued quasipolynomials. A period is a step whose iterated forward difference vanishes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

def jump (p : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n+p) - f n

def tower (p : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0,f => f
  | d+1,f => jump p (tower p d f)

def Stops (p d : ℕ) (f : ℕ → ℤ) := ∀ n, tower p d f n=0
def Stays (p : ℕ) (f : ℕ → ℤ) := ∀ n, f (n+p)=f n
def Quasi (p : ℕ) (f : ℕ → ℤ) := ∃ d, Stops p d f

theorem through (p q d : ℕ) (f : ℕ → ℤ) :
    tower p d (jump q f)=jump q (tower p d f) := by
  induction d with
  | zero => rfl
  | succ d u =>
    rw [tower,tower,u]
    funext n
    simp only [jump]
    rw [Nat.add_right_comm n p q]
    omega

theorem commute (p q d m : ℕ) (f : ℕ → ℤ) :
    tower p d (tower q m f)=tower q m (tower p d f) := by
  induction m with
  | zero => rfl
  | succ m u => rw [tower,tower,through,u]

theorem null (p d : ℕ) : Stops p d (fun _ => 0) := by
  induction d with
  | zero => intro n; rfl
  | succ d u =>
    intro n
    rw [tower,jump,u,u,sub_zero]

theorem Stops.jump_right (a : Stops p d f) (q : ℕ) :
    Stops p d (jump q f) := by
  intro n
  rw [through,jump,a,a,sub_zero]

theorem Stops.higher (a : Stops p d f) (q m : ℕ) :
    Stops p d (tower q m f) := by
  intro n
  have e : tower p d f=fun _ => 0 := funext a
  rw [commute,e]
  exact null q m n

theorem lower : Stops p (d+1) f ↔ Stops p d (jump p f) := by
  unfold Stops
  rw [through,tower]

theorem final_step : Stops p (d+1) f ↔ Stays p (tower p d f) := by
  simp only [Stops,Stays,tower,jump,sub_eq_zero]

theorem Stays.times (a : Stays p f) (t : ℕ) : Stays (p*t) f := by
  intro n
  induction t with
  | zero => simp
  | succ t i => rw [Nat.mul_succ,← Nat.add_assoc,a,i]

theorem Stays.remainder (a : Stays p f) (b : Stays q f) : Stays (q%p) f := by
  intro n
  have e := a.times (q/p) (n+q%p)
  rw [Nat.add_assoc,Nat.mod_add_div,b] at e
  exact e.symm

theorem Stays.common (a : Stays p f) (b : Stays q f) : Stays (Nat.gcd p q) f := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases t : p=0
    · simpa [t] using b
    rw [Nat.gcd_rec]
    exact ih (q%p) (Nat.mod_lt _ (by omega)) (a.remainder b) a

theorem Stays.diff (a : Stays p f) (q : ℕ) : Stays p (jump q f) := by
  intro n
  unfold jump
  rw [Nat.add_right_comm n p q,a,a]

theorem Stays.scale (a : Stays p (jump p f)) (n i : ℕ) :
    f (n+p*i)=f n+(i:ℤ)*jump p f n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have s := a.times i n
    unfold jump at s ⊢
    rw [Nat.mul_succ,← Nat.add_assoc,Int.natCast_succ,add_mul,one_mul]
    unfold jump at ih
    omega

theorem Stays.other (a : Stays q f) (b : Stops p d f) (z : 0<q) : Stays p f := by
  induction d generalizing f with
  | zero =>
    change ∀ n, f n=0 at b
    intro n
    rw [b,b]
  | succ d ih =>
    have c := ih (a.diff p) (lower.mp b)
    intro n
    have e := c.scale n q
    rw [Nat.mul_comm p q,a.times p] at e
    have h : (q:ℤ)*jump p f n=0 := by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by omega))

theorem Stops.multiple (a : Stops p d f) (t : p∣q) : Stops q d f := by
  induction d generalizing f with
  | zero => exact a
  | succ d ih =>
    have b := final_step.mp a
    have c : Stays q (tower p d f) := by
      obtain ⟨i,rfl⟩ := t
      exact b.times i
    apply lower.mpr
    apply ih
    intro n
    rw [through,jump,c,sub_self]

theorem Stops.common (a : Stops p d f) (b : Quasi q f) (z : 0<p) :
    Stops (Nat.gcd p q) d f := by
  obtain ⟨m,e⟩ := b
  induction d generalizing f with
  | zero => exact a
  | succ d ih =>
    have s := final_step.mp a
    have l := s.other (e.higher p d) z
    apply lower.mpr
    apply ih _ (e.jump_right _)
    intro n
    rw [through,jump,s.common l,sub_self]

end Shores.Annual
end Hex.Honey
