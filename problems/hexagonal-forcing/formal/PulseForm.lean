import PulseKernel
import PulseFold

/-! Polarization and reflection. Only the antisymmetric part of the
profile matters in the comparison of two second variations with
equal first variation. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h w : ℕ → ℤ}

def rev (n : ℕ) (h : ℕ → ℤ) (i : ℕ) := h (n-i)
def skewAt (n : ℕ) (g : ℕ → ℤ) := ∀ i, i≤n → g (n-i) = -g i
def wing (n : ℕ) (g : ℕ → ℤ) := (sites n).filter fun i => 2*i<n ∧ g i≠0
def bil (n : ℕ) (g h : ℕ → ℤ) :=
  ∑ i ∈ sites n, g i * ∑ j ∈ sites n, h j * kern n i j
def highScore (n : ℕ) (g : ℕ → ℤ) := bil n g g

theorem in_wing : i ∈ wing n g ↔ 2*i<n ∧ g i≠0 := by
  rw [wing,mem_filter,in_sites]
  exact ⟨And.right,fun z => ⟨by omega,z⟩⟩

theorem wing_zero (a : skewAt n g) (h : wing n g=∅) {i : ℕ} (p : i≤n) :
    g i=0 := by
  have z := a _ p
  rcases lt_trichotomy (2*i) n with e|e|e
  · by_contra b
    have : i ∈ wing n g := in_wing.mpr ⟨e,b⟩
    simp [h] at this
  · rw [show n-i=i by omega] at z
    omega
  by_contra b
  have : n-i ∈ wing n g := in_wing.mpr ⟨by omega,by omega⟩
  simp [h] at this

theorem bil_comm (n : ℕ) (g h : ℕ → ℤ) : bil n g h=bil n h g := by
  simp only [bil,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [kern_symm n j i]
  ring

theorem bil_sub (n : ℕ) (g h w : ℕ → ℤ) : bil n (g-h) w=bil n g w-bil n h w := by
  simp only [bil,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem bil_sub_right (n : ℕ) (g h w : ℕ → ℤ) : bil n g (h-w)=bil n g h-bil n g w := by
  rw [bil_comm,bil_sub,bil_comm n h g,bil_comm n w g]

theorem bil_rev (n : ℕ) (g h : ℕ → ℤ) : bil n (rev n g) (rev n h)=bil n g h := by
  unfold bil
  rw [← reflect_sum n (fun i => rev n g i * ∑ j ∈ sites n, rev n h j * kern n i j)]
  refine sum_congr rfl fun i e => ?_
  have u := in_sites.mp e
  dsimp only [rev]
  rw [Nat.sub_sub_self u]
  congr 1
  rw [← reflect_sum n (fun j => h (n-j) * kern n (n-i) j)]
  exact sum_congr rfl fun j e => by
    rw [Nat.sub_sub_self (in_sites.mp e),kern_back u (in_sites.mp e)]

theorem bil_sign (s : skewAt n g) (h : ℕ → ℤ) : bil n g (rev n h)= -bil n g h := by
  have z := bil_rev n g h
  have x : bil n (rev n g) (rev n h) = -bil n g (rev n h) := by
    unfold bil
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i e => by rw [rev,s _ (in_sites.mp e),neg_mul]
  omega

theorem bil_diff (s : skewAt n (g-h)) :
    highScore n g-highScore n h=bil n (g-h) (g-rev n h) := by
  rw [bil_sub_right,bil_sign s,bil_sub,bil_sub,bil_comm n h g,highScore,highScore]
  ring

theorem fold_skew (p : ∀ i, i≤n → foldAt n g i=foldAt n h i) :
    skewAt n (g-h) ∧ skewAt n (g-rev n h) := by
  constructor <;> intro i e <;> have q := p i e <;> unfold foldAt at q
  · simp only [Pi.sub_apply];omega
  simp only [Pi.sub_apply,rev,Nat.sub_sub_self e]
  omega

theorem skew_sum (s : skewAt n g) (f : ℕ → ℤ) :
    ∑ i ∈ sites n, g i*f i = ∑ i ∈ wing n g, g i*(f i-f (n-i)) := by
  let v (i : ℕ) := if 2*i<n ∧ g i≠0 then g i*f i else 0
  let w (i : ℕ) := if 2*i<n ∧ g i≠0 then -(g i*f (n-i)) else 0
  have e (i) (h : i ∈ sites n) : g i*f i=v i+w (n-i) := by
    have p := in_sites.mp h
    have y := s i p
    unfold v w
    rw [Nat.sub_sub_self p,y]
    split_ifs with a b c
    · omega
    · ring
    · ring
    have : g i=0 := by
      by_cases z : 2*i=n
      · rw [show n-i=i by omega] at y
        omega
      omega
    rw [this,zero_mul,add_zero]
  rw [sum_congr rfl e,sum_add_distrib,reflect_sum n w,← sum_add_distrib]
  unfold wing
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by unfold v w;split <;> ring

end Hex.Honey.Radial
