import FanMass

/-! The bins congruent to 22 in shifted coordinates recover the unordered multiset of path lengths for any fixed set of arm sizes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
theorem binary_open (h i : ℕ) : binary h i= i ::ₘ (h-i) ::ₘ 0 := rfl

theorem list_cons {α : Type} (x : α) (L : List α) :
    ((x :: L : List α) : Multiset α)=x ::ₘ (L : Multiset α) := rfl

theorem trail_mark (n m j : ℕ) :
    (trail (cells n) m).count (22+35*j)=if j<m then 1 else 0 := by
  induction m with
  | zero =>
    rw [trail,Multiset.count_singleton]
    split <;> split <;> omega
  | succ m ih =>
    have s : 22+35*j≠0 := by omega
    have t : 22+35*j≠cells n-(22+35*m) := by unfold cells;omega
    have u : 22+35*j≠35*(m+1) := by omega
    have v : 22+35*j≠cells n-35*(m+1) := by unfold cells;omega
    rw [trail]
    simp only [binary_open,Multiset.count_add,ih,Multiset.count_replicate,Multiset.count_zero,
      Multiset.count_cons]
    split_ifs <;> omega

def tails (j : ℕ) (L : List ℕ) := (L.map fun a => if j<a then 1 else 0).sum

theorem trace_mark (L : List ℕ) (n j : ℕ) :
    (traceList (cells n) L).count (22+35*j)=tails j L := by
  induction L with
  | nil => simp [traceList,tails]
  | cons b L ih =>
    simp only [traceList,tails,List.map_cons,List.sum_cons,Multiset.count_add,trail_mark] at ih ⊢
    rw [ih]

theorem tail_zero (L : List ℕ) :
    (L : Multiset ℕ).count 0+tails 0 L=L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [tails,List.map_cons,List.sum_cons,list_cons,Multiset.count_cons,
      List.length_cons] at ih ⊢
    split_ifs <;> omega

theorem tail_step (L : List ℕ) (j : ℕ) :
    (L : Multiset ℕ).count (j+1)+tails (j+1) L=tails j L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [tails,List.map_cons,List.sum_cons,list_cons,Multiset.count_cons] at ih ⊢
    split_ifs <;> omega

theorem recover_rays {L M : List ℕ} (h : L.length=M.length)
    (e : traceList (cells n) L=traceList (cells n) M) : (L : Multiset ℕ)=M := by
  have w (j : ℕ) : tails j L=tails j M := by rw [← trace_mark L n,e,trace_mark]
  ext i
  cases i with
  | zero =>
    have a := tail_zero L
    have b := tail_zero M
    rw [w] at a
    omega
  | succ j =>
    have a := tail_step L j
    have b := tail_step M j
    rw [w,w] at a
    omega

end Forests
end Hex.Honey
