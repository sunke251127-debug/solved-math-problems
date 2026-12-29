import PulseWeights
import Mathlib.Tactic.LinearCombination

/-! Uniqueness of the folded profile from the first weighted sum.
The residues of all weighted summands have the same unit factor.
The second argument uses only finiteness and a geometric decrease. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h : ℕ → ℤ}

def stock (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ sites n, g i
def lowScore (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ sites n, g i*loadAt n i
def foldAt (n : ℕ) (g : ℕ → ℤ) (i : ℕ) := g i+g (n-i)
def reduced (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ sites n, g i*dropAt n i

structure Small (n : ℕ) (g : ℕ → ℤ) : Prop where
  pos : ∀ i, i≤n → 0≤g i
  total : stock n g≤12

theorem Small.nonneg (v : Small n g) : 0≤stock n g :=
  sum_nonneg fun i m => v.pos i (in_sites.mp m)

theorem fold_total (n : ℕ) (g : ℕ → ℤ) : stock n (foldAt n g)=2*stock n g := by
  simp only [stock,foldAt,sum_add_distrib,reflect_sum n g,two_mul]

theorem stock_residue (n : ℕ) (g : ℕ → ℤ) :
    ∃ z : ℤ, lowScore n g=stock n g*U n+88*z := by
  have a (S : Finset ℕ) (v : S ⊆ sites n) :
      ∃ z : ℤ, ∑ i ∈ S, g i*loadAt n i=(∑ i ∈ S, g i)*U n+88*z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i S h ih =>
      obtain ⟨b,e⟩ := product_mod i (n-i)
      rw [Nat.add_sub_of_le (in_sites.mp (v (mem_insert_self _ _)))] at e
      obtain ⟨c,q⟩ := ih ((subset_insert ..).trans v)
      refine ⟨g i*b+c,?_⟩
      rw [sum_insert h,sum_insert h,q,loadAt,e]
      ring
  exact a _ (Subset.refl _)

theorem same_stock (u : Small n g) (v : Small n h) (p : lowScore n g=lowScore n h) :
    stock n g=stock n h := by
  obtain ⟨a,x⟩ := stock_residue n g
  obtain ⟨b,y⟩ := stock_residue n h
  obtain ⟨t,z,r⟩ := U_unit n
  have q : stock n g-stock n h=88*(t*(b-a)-z*(stock n g-stock n h)) := by
    linear_combination t*(p-x+y)-(stock n g-stock n h)*r
  have := u.nonneg
  have := v.nonneg
  have := u.total
  have := v.total
  generalize t*(b-a)-z*(stock n g-stock n h)=j at q
  omega

theorem reduced_fold (n : ℕ) (g : ℕ → ℤ) :
    reduced n (foldAt n g)=2*(stock n g*(1+loadAt n (n/2))-lowScore n g) := by
  have z : ∑ i ∈ sites n, g (n-i)*dropAt n i=reduced n g := by
    rw [reduced,← reflect_sum n (fun i => g i*dropAt n i)]
    refine sum_congr rfl fun i m => ?_
    dsimp only [dropAt]
    rw [load_symm (in_sites.mp m)]
  have e : reduced n g=stock n g*(1+loadAt n (n/2))-lowScore n g := by
    simp only [reduced,dropAt,mul_sub,sum_sub_distrib,← sum_mul,stock,lowScore]
  rw [← e,two_mul]
  unfold reduced at z ⊢
  simp only [foldAt,add_mul,sum_add_distrib,z]

theorem fold_depth (e : i≤n) (g : ℕ → ℤ) : foldAt n g (depth n i)=foldAt n g i := by
  unfold depth
  rcases min_choice i (n-i) with z|z
  · rw [z]
  rw [z,foldAt,foldAt,Nat.sub_sub_self e,add_comm]

theorem fold_pos (w : Small n g) (e : i≤n) : 0≤foldAt n g i :=
  add_nonneg (w.pos _ e) (w.pos _ (by omega))

end Hex.Honey.Radial
