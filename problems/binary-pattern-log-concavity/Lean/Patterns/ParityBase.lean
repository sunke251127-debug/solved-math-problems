import Patterns.BesselPair
import Patterns.NestedBase

/-! Fixed-score references for the two elementary transition counts.
The Boolean flag is true for 10 and false for 01. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative

def deg (u : Bool) (k : ℕ) := 2*k + u.toNat
def mass (u : Bool) (k : ℕ) : ℝ := 1/((deg u k).factorial:ℝ)
def oneWord (u : Bool) (n k : ℕ) : ℝ := n.choose (deg u k)
def size (u v : Bool) (k : ℕ) := 2*k+u.toNat+v.toNat
def twoWords (u v : Bool) (n m : ℕ) := convolve (oneWord u n) (oneWord v m)

theorem literal (p : Nested.Chain) (u v : Bool) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    convolve (p.count u false 0 1 n) (p.count v false 0 1 m) = twoWords u v n m := by
  have he (u : Bool) (l : ℕ) (h : 1 ≤ l) :
      p.count u false 0 1 l = oneWord u l := by
    funext i
    exact p.plain_count u false 1 l i h
  rw [he _ _ hn,he _ _ hm]
  rfl

theorem mass_pos (u : Bool) (k : ℕ) : 0 < mass u k := by
  have hp := Nat.factorial_pos (deg u k)
  unfold mass
  positivity

private theorem mass_step (u : Bool) (k : ℕ) :
    mass u (k+1)=mass u k / (((deg u k:ℝ)+1)*((deg u k:ℝ)+2)) := by
  have he : deg u (k+1) = deg u k+2 := by unfold deg; omega
  rw [mass,mass,he,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  rw [div_div]
  congr 1
  ring

theorem mass_bessel (u : Bool) :
    mass u = bweight (1/2+(u.toNat:ℝ)) (1/4) := by
  funext k
  induction k with
  | zero => cases u <;> norm_num [bweight,bessel,mass,deg]
  | succ k ih =>
    rw [mass_step,ih,bweight,bweight,bessel,pow_succ]
    cases u <;> norm_num [deg] <;> field_simp <;> ring

theorem mass_ref (u : Bool) : InfiniteRef (mass u) := by
  let r := bessel (1/2+(u.toNat:ℝ))
  have hr : InfiniteRef r := bessel_ref (by positivity)
  have he (i : ℕ) : mass u i=r i*(1/4)^i := by rw [mass_bessel]; rfl
  have h₁ (i : ℕ) : rightRatio (mass u) i=rightRatio r i/4 := by
    rw [rightRatio,he,he,rightRatio,pow_succ]
    have hp := hr.pos i
    field_simp
  have h₂ (i : ℕ) : leftRatio (mass u) i=4*leftRatio r i := by
    cases i with
    | zero => simp [leftRatio,prev]
    | succ i => rw [ratio_inverse,ratio_inverse,h₁,inv_div,div_eq_mul_inv]
  refine ⟨mass_pos u,?_,?_⟩
  · intro i
    have h := hr.up i
    unfold Curved at *
    rw [h₁,h₁,h₁]
    linarith only [h]
  · intro i
    have h := hr.down i
    unfold Curved at *
    rw [h₂,h₂,h₂]
    linarith only [h]

theorem transition_closed_iff (u v : Bool) :
    GlobalClosed (mass u) (mass v) ↔ u=true ∧ v=true := by
  rw [mass_bessel,mass_bessel,bessel_pair_iff (by positivity) (by positivity)
    (by positivity) (by positivity)]
  cases u <;> cases v <;> norm_num

end Patterns.Parity
