import GroveEnd
import GroveNumber

/-! Finite recursion on subtree sizes. All integers returned are values of the subtree polynomial. The recursion uses no quotient of geometric objects. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

def sums (a : ℕ) (L R : List ℕ) : List ℕ :=
  L.flatMap fun v => R.map fun w => a+(v+w)

theorem sums_mem {L R : List ℕ} : n ∈ sums j L R ↔ ∃ v ∈ L, ∃ w ∈ R, j+(v+w)=n := by
  simp only [sums,List.mem_flatMap,List.mem_map]

def crop (b : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => [0]
  | 0, _+1, _ => []
  | _+1, _+1, 0 => []
  | t+1, m+1, d+1 =>
    (List.range (m+1)).flatMap fun i =>
      sums (b^(i+1)) (crop b t i 5) (crop b t (m-i) d)

theorem Nursery.listed (p : Nursery M U) (b : ℕ) {d t : ℕ} (h : M.card≤d) (f : M.sum≤t) :
    number b U ∈ crop b t M.sum d := by
  induction p generalizing t d with
  | nil =>
    rw [Multiset.sum_zero,crop]
    exact List.mem_singleton.mpr rfl
  | @cons W V R S c s z ih iq =>
    rw [Multiset.card_cons] at h
    rw [Multiset.sum_cons] at f ⊢
    cases d with
    | zero => omega
    | succ d =>
      cases t with
      | zero => omega
      | succ t =>
        rw [show W.sum+1+R.sum=W.sum+R.sum+1 by omega,crop,List.mem_flatMap]
        refine ⟨W.sum,List.mem_range.mpr (by omega),sums_mem.mpr ?_⟩
        rw [show W.sum+R.sum-W.sum=R.sum by omega,number_cons,number_add]
        exact ⟨_,ih s (by omega),_,iq (by omega) (by omega),rfl⟩

theorem listed_iff {d t : ℕ} (f : n≤t) :
    j ∈ crop b t n d ↔ ∃ M U, Nursery M U ∧ M.card≤d ∧ M.sum=n ∧ number b U=j := by
  constructor
  · induction t generalizing n d j with
    | zero =>
      have : n=0 := by omega
      subst n
      rw [crop,List.mem_singleton]
      rintro rfl
      exact ⟨_,_,Nursery.nil,by simp,rfl,rfl⟩
    | succ t ih =>
      cases n with
      | zero =>
        rw [crop,List.mem_singleton]
        rintro rfl
        exact ⟨_,_,Nursery.nil,by simp,rfl,rfl⟩
      | succ m =>
        cases d with
        | zero => simp [crop]
        | succ d =>
          rw [crop,List.mem_flatMap]
          rintro ⟨i,h,r⟩
          rw [List.mem_range] at h
          obtain ⟨u,a,v,g,rfl⟩ := sums_mem.mp r
          obtain ⟨W,V,w,e,y,rfl⟩ := ih (by omega) a
          obtain ⟨R,S,q,s,z,rfl⟩ := ih (by omega) g
          exact ⟨_,_,Nursery.cons w e q,by rw [Multiset.card_cons];omega,
            by rw [Multiset.sum_cons];omega,by rw [number_cons,number_add,y]⟩
  rintro ⟨M,U,p,h,rfl,rfl⟩
  exact p.listed b h f

end Forests
end Hex.Honey
