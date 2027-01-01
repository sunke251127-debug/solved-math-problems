import RadialResultSets
import RadialAll
import AnnualFundamental

/-! P and R now count actual groupings and actual excess tables respectively. Derive the two closed polynomials, with the initial orders included. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Single
variable {X : Multiset ℕ}
open Shores.Annual

noncomputable def reductions (k : ℕ) := (catalog k).image (projectRecord k)

def P (k : ℕ) := (catalog k).card
noncomputable def R (k : ℕ) := (reductions k).card

theorem complete (d : 3≤k) : Complete k (catalog k) := fun _ => catalog_iff d

theorem reductions_iff (d : 3≤k) :
    X ∈ reductions k ↔ ∃ D : World, Optimal D.A k ∧ Seen D.A X :=
  (complete d).image_exact d

theorem basic_sum (l : 1≤n) :
    2*(((singles (4*n+2)).card:ℤ)+1)=(n:ℤ)*(3*n-1) := by
  rcases (show n=1 ∨ 2≤n by omega) with rfl|h
  · rw [singles,if_neg (by decide),if_neg (by decide),card_empty]
    decide
  rw [singles,if_neg (by omega),if_pos (by omega),second_count]
  let m := (4*n+2-10)/4
  have s : n=m+2 := by unfold m;omega
  change 2*(((((m+1)*(3*m+8)/2 : ℕ) : ℤ))+1)=_
  rw [s]
  have q : 2*((m+1)*(3*m+8)/2)=(m+1)*(3*m+8) := by
    have even : ∃ v, (m+1)*(3*m+8)=2*v := by
      obtain ⟨r,p|p⟩ : ∃ r, m=2*r ∨ m=2*r+1 := ⟨m/2,by omega⟩
      · rw [p]
        exact ⟨(2*r+1)*(3*r+4),by ring⟩
      rw [p]
      exact ⟨(r+1)*(3*(2*r+1)+8),by ring⟩
    obtain ⟨v,hv⟩ := even
    omega
  have t : (2:ℤ)*(((m+1)*(3*m+8)/2 : ℕ) : ℤ)=((m:ℤ)+1)*(3*m+8) := by
    exact_mod_cast q
  rw [mul_add,t,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem actual_totals (l : 1≤n) :
    2*(P (4*n+2):ℤ)=grouped n ∧ 2*(R (4*n+2):ℤ)=reduced n := by
  have d : 3≤4*n+2 := by omega
  have p : 2*(P (4*n+2):ℤ)=grouped n := by
    rw [P,catalog_size d,doubles,if_pos (by omega),show (4*n+2)/4=n by omega,grouped]
    have b := basic_sum l
    have z := pair_total n
    omega
  refine ⟨p,?_⟩
  have s := (complete (show 3≤Shores.Five.degree n by unfold Shores.Five.degree;omega)).saving l
  rw [show Shores.Five.degree n=4*n+2 by unfold Shores.Five.degree;omega] at s
  unfold P at p
  unfold R reductions reduced
  omega

theorem quartics (l : 1≤n) :
    384*(P (4*n+2):ℤ)=formP n ∧ 5760*(R (4*n+2):ℤ)=formR n := by
  obtain ⟨p,r⟩ := actual_totals l
  rw [← formP_exact,← formR_exact,← p,← r]
  constructor <;> ring

theorem same_total (d : 3≤k) (e : k%4≠2) : R k=P k := (complete d).unique d e

theorem odd_side (d : 3≤k) (e : k%4=1) : P k=(k/4)^2/4+1 := by
  rw [P,catalog_size d,doubles,if_neg (by omega),card_empty,add_zero,singles]
  split
  · rw [first_count,show (k-9)/4+2=k/4 by omega]
  rw [if_neg (by omega),card_empty,show k/4=1 by omega]
  decide

theorem other_side (d : 3≤k) (e : k%4≠1) (w : k%4≠2) : P k=1 := by
  rw [P,catalog_size d,singles,if_neg (by omega),if_neg (by omega),doubles,if_neg w,card_empty,card_empty]

end Radial
end Hex.Honey
