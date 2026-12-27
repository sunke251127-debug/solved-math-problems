import FrozenStep

/-! A uniform bound with a frozen root. No lower bound on the size
of an attached component and no exclusion of ternary ties is assumed. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem frozen_tree (a : D.FrozenFrame r) (p : r ∈ S)
    (l : D.LinkedOn S) (e : D.excess S < S.card) (z : D.AlignedAway r S d) :
    ∃ c o b h : ℕ, (∑ i ∈ S.erase r, D.fee i)=c+b ∧
      (∑ i ∈ S.erase r, D.toRoot r i)+(b:ℤ)=(o:ℤ) ∧
      D.spanAway r S d=1+2*h+o+b ∧
      invoice c o b h*(D.cold r).card ≤ D.frozenSum r S d := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    rcases le_or_gt S.card 1 with x|x
    · have h : S={r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr p)
        (by simpa using x)).symm
      subst S
      refine ⟨0,0,0,0,?_⟩
      simp [spanAway,surface,D.last_ends,invoice,X,Branch.e,D.frozen_end]
    obtain ⟨i,m,y,t,v⟩ := D.pick_frozen l e x r
    obtain ⟨d',z',c,o,b,h,f,q,w,u⟩ := D.paid_step a p m y v z
    obtain ⟨c',o',b',h',f',q',w',u'⟩ := ih _ (erase_ssubset m)
      (mem_erase.mpr ⟨y.symm,p⟩) (D.keep_linked l v) (D.remove_frozen e m v) z'
    have g : i ∈ S.erase r := mem_erase.mpr ⟨y,m⟩
    refine ⟨c+c',o+o',b+b',h+h',?_,?_,by omega,?_⟩
    · rw [← add_sum_erase _ _ g,erase_right_comm]
      omega
    · rw [← add_sum_erase _ _ g,erase_right_comm]
      omega
    refine (Nat.mul_le_mul_right _ (combine_invoice c o b h c' o' b' h')).trans ?_
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ u').trans u

theorem focal_count (hk : 3≤k) (a : Optimal D.A k) (g : 2≤D.gap r) :
    Fintype.card D.Area=2*((k-3)/4)+1+(D.figures r).D := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  rw [D.count_areas hk l (D.clean_min a.2.2.1 a.2.2.2).2.1,sum_eq_single r]
  · exact fun i _ y => D.next_flat hk a (D.large_fee hk a g y)
  simp

theorem frozen_global (hk : 3≤k) (a : Optimal D.A k) (g : 2≤D.gap r) :
    ∃ c o b h : ℕ, (k-3)%4=D.fee r+c+b ∧ D.demand r+(b:ℤ)=(o:ℤ) ∧
      2*((k-3)/4)+(D.figures r).D=2*h+o+b ∧
      invoice c o b h*(D.cold r).card ≤ (maxima D.A).card := by
  letI : Nonempty D.Area := ⟨r⟩
  let d := fun _ : D.Gate => Mark.mk false 0
  have z : D.AlignedAway r univ d := by rw [AlignedAway,surface,D.no_ends,empty_sdiff];simp
  have h : D.excess univ < (univ : Finset D.Area).card := by
    have := D.excess_all
    rw [card_univ]
    omega
  have f := D.frozen_frame hk a g
  obtain ⟨c,o,b,j,v,t,n,e⟩ := D.frozen_tree f (mem_univ r) D.all_linked h z
  rw [D.counted_at_root hk a f] at t
  simp only [spanAway,surface,D.no_ends,empty_sdiff,sum_empty,card_univ,D.focal_count hk a g] at n
  have := D.fee_rest hk a r
  exact ⟨c,o,b,j,by omega,t,by omega,e.trans (D.frozen_start r d)⟩

end Hex.Honey.World
