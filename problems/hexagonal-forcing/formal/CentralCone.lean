import HeavyCases

/-! Nonnegative interpolation preserves equality even when the upper
coefficient of a branch of zero height vanishes. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


variable {d₀ : D.Gate → Mark}

theorem crown_height (z : D.AlignedEnds {i} d₀) (p : t ∈ D.joint i)
    (q : D.zeroPorts i=∅) : 0 < (d₀ t).height := by
  have h := (z _ (mem_singleton_self i) _ p ((D.last_ends i).symm ▸ p)).1
  simp [Mark.length,D.odd_iff z p,q] at h
  omega

theorem central_step (b : t ∉ K) (c : t ∉ R) (i : D.Area) (d : D.Gate → Mark) :
    2^D.fee i*(Y K.card (D.targetIndex i d (insert t R))).sum =
      (coeff (d t).height).off*(2^D.fee i*(Y K.card (D.targetIndex i d R)).sum)+
      (coeff (d t).height).on*(2^D.fee i*(Y (insert t K).card (D.targetIndex i d R)).sum) := by
  have h : D.targetIndex i d (insert t R)=D.targetIndex i d R + (d t).height := by
    rw [targetIndex,targetIndex,sum_insert c,add_comm (d t).height,add_assoc]
  rw [h,Y_expand,mix_sum,card_insert_of_notMem b]
  ring

theorem central_cone (a : D.CentralNode i) (z : D.AlignedEnds {i} d₀)
    (q : K ∪ R ⊆ D.joint i) (b : Disjoint K R) :
    2^D.fee i*(Y K.card (D.targetIndex i d₀ R)).sum ≤ D.rootBill i d₀ K R ∧
    (D.rootBill i d₀ K R=2^D.fee i*(Y K.card (D.targetIndex i d₀ R)).sum ↔ D.Crown i (K ∪ R)) := by
  induction R using Finset.induction_on generalizing K with
  | empty =>
    rw [union_empty] at q ⊢
    rw [targetIndex,sum_empty,add_zero,show D.rootBill i d₀ K ∅=D.cornerSum i K by
      simp [rootBill,chargeRow,entry,cornerSum,corner]]
    exact a.tests K q
  | @insert t R m ih =>
    have x : t ∉ K := fun h => disjoint_left.mp b h (mem_insert_self ..)
    have f : K ∪ R ⊆ K ∪ insert t R := union_subset_union (Subset.refl _) (subset_insert ..)
    have p := q (mem_union_right K (mem_insert_self t R))
    have g : insert t K ∪ R=K ∪ insert t R := by ext;simp
    have v := b.mono_right (subset_insert t R)
    have l := ih (K:=K) (f.trans q) v
    have h := ih (K:=insert t K) (by rw [g];exact q) (disjoint_insert_left.mpr ⟨m,v⟩)
    rw [g] at h
    obtain ⟨o,y⟩ := coeff_pos (d₀ t).height
    rw [D.rootBill_step z p x m,D.central_step x m]
    exact sharp_mix l h (fun k => ⟨k.1,k.2.1,D.mono_unique k.2.2 f⟩)
      o (fun k => y (D.crown_height z p k.1))

theorem central_length (a : D.CentralNode i) (z : D.AlignedEnds {i} d₀) :
    D.treeLength {i} d₀=2*D.targetIndex i d₀ (D.joint i)+1 := by
  have g (t) (p : t ∈ D.zeroPorts i) :
      (d₀ t).length=2*(d₀ t).height+1 := by
    simp [Mark.length,D.odd_iff z ((D.zero_sub i) p),p]
  have f (t) (p : t ∈ D.joint i \ D.zeroPorts i) :
      (d₀ t).length=2*(d₀ t).height := by
    obtain ⟨m,n⟩ := mem_sdiff.mp p
    simp [Mark.length,D.odd_iff z m,n]
  rw [treeLength,card_singleton,D.last_ends,← sum_sdiff (D.zero_sub i),
      sum_congr rfl f,sum_congr rfl g,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
      nsmul_eq_mul,Nat.cast_id,mul_one,targetIndex,← sum_sdiff (D.zero_sub i)]
  have := a.even
  omega

theorem central_bound (a : D.CentralNode i) (z : D.AlignedEnds {i} d₀)
    (g : D.treeLength {i} d₀=2*n+1) :
    2^D.fee i*Charge.total n ≤ D.value {i} d₀ ∧
    (D.value {i} d₀=2^D.fee i*Charge.total n ↔ D.Crown i (D.joint i)) := by
  have h := D.central_cone (K:=∅) (R:=D.joint i) a z (by simp) (by simp)
  have e : D.targetIndex i d₀ (D.joint i)=n := by
    rw [D.central_length a z] at g
    omega
  rwa [D.root_sum,e,card_empty,Branch.total,empty_union] at h

end Hex.Honey.World
