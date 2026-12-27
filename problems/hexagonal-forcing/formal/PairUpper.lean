import PairOne

/-! Convert a pair of nested sums over suffixes to the strict upper
triangle of the symmetric kernel. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

def later (n i : ℕ) := (sites n).filter fun j => i<j
def halfScore (n : ℕ) (g : ℕ → ℤ) :=
  ∑ i ∈ sites n, ∑ j ∈ later n i, g i * g j * kern n i j

theorem twice_half (n : ℕ) (g : ℕ → ℤ) : highScore n g=2*halfScore n g := by
  let t (i j : ℕ) := if i<j then g i * g j * kern n i j else 0
  have e (i j) : g i*(g j*kern n i j)=t i j+t j i := by
    unfold t
    rcases lt_trichotomy i j with x|rfl|x
    · rw [if_pos x,if_neg x.not_gt]
      ring
    · simp [kern_zero]
    rw [if_neg x.not_gt,if_pos x,kern_symm n j i]
    ring
  have w : ∑ i ∈ sites n, ∑ j ∈ sites n, t j i=halfScore n g := by
    rw [sum_comm]
    simp only [halfScore,later,sum_filter,t]
  simp only [highScore,bil,mul_sum,e,sum_add_distrib,w,two_mul]
  simp only [halfScore,later,sum_filter,t]

theorem after_sum (n i : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ later n i, f j=∑ j ∈ range (n-i), f (i+1+j) := by
  refine sum_bij' (fun j _ => j-(i+1)) (fun j _ => i+1+j) ?_ ?_ ?_ ?_ ?_
  · intro j e
    dsimp only
    have t := mem_filter.mp e
    have p : i<j := t.2
    have := in_sites.mp t.1
    rw [mem_range]
    omega
  · intro j e
    dsimp only
    have := mem_range.mp e
    exact mem_filter.mpr ⟨in_sites.mpr (by omega),by omega⟩
  · intro j e
    dsimp only
    have := (mem_filter.mp e).2
    omega
  · intro j _
    exact Nat.add_sub_cancel_left _ _
  intro j e
  dsimp only
  have := (mem_filter.mp e).2
  congr 1
  omega

theorem code_drop (W : List ℕ) (i j : ℕ) :
    code (W.drop i) j=code W (i+j) := by simp [code,feeAt,List.getElem?_drop]

theorem crossed (l : W.length=n+1) :
    4*crossTerm n (1:ℤ) W=32^n*halfScore n (code W) := by
  rw [crossTerm,halfScore,mul_sum (s:=sites n),mul_sum (s:=sites n)]
  refine sum_congr rfl fun i e => ?_
  rw [firstTerm,List.length_drop,l,show n+1-(i+1)=n-i by omega,after_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun j p => ?_
  have h := mem_range.mp p
  rw [away_one,List.length_drop,List.length_drop,l,start_one,start_one,tip_one,code_drop,
    kern_order n (by omega : i≤i+1+j),show i+1+j-i=j+1 by omega,
    show n+1-(i+1)-(j+1)=n-(i+1+j) by omega]
  simp only [Int.cast_id]
  have b : (32:ℤ)^n=32^i*32^j*32*32^(n-(i+1+j)) := by
    rw [← pow_add,← pow_succ,← pow_add,show i+j+1+(n-(i+1+j))=n by omega]
  rw [b]
  ring

theorem cross_one (l : W.length=n+1) :
    8*crossTerm n (1:ℤ) W=32^n*highScore n (code W) := by
  rw [twice_half]
  linear_combination 2*crossed l

end Hex.Honey.Radial