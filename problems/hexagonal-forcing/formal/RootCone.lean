import RootMix
import RootChoice

/-! Interpolation by nonnegative integers. A zero multiplier may
hide a higher corner only in cases already strictly suboptimal. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}
variable {R : Finset D.Gate} {n : ℕ}

noncomputable def targetIndex (i : D.Area) (d : D.Gate → Mark) (R : Finset D.Gate) :=
  (D.zeroPorts i).card/2+∑ t ∈ R, (d t).height

theorem height_pos (a : D.CornerLaw i) (z : D.AlignedEnds {i} d₀) (p : t ∈ D.joint i)
    (q : (D.figures i).q=8) : 0 < (d₀ t).height := by
  have h := (z _ (mem_singleton_self i) _ p ((D.last_ends i).symm ▸ p)).1
  simp [Mark.length,D.odd_iff z p,a.eight q] at h
  omega

theorem target_step (b : t ∉ K) (c : t ∉ R) (i : D.Area) (d : D.Gate → Mark) :
    2*(Y K.card (D.targetIndex i d (insert t R))).sum =
      (coeff (d t).height).off*(2*(Y K.card (D.targetIndex i d R)).sum)+
      (coeff (d t).height).on*(2*(Y (insert t K).card (D.targetIndex i d R)).sum) := by
  have h : D.targetIndex i d (insert t R)=D.targetIndex i d R + (d t).height := by
    rw [targetIndex,targetIndex,sum_insert c,add_comm (d t).height,add_assoc]
  rw [h,Y_expand,mix_sum,card_insert_of_notMem b]
  ring

theorem root_cone (a : D.CornerLaw i) (z : D.AlignedEnds {i} d₀)
    (q : K ∪ R ⊆ D.joint i) (b : Disjoint K R) :
    2*(Y K.card (D.targetIndex i d₀ R)).sum ≤ D.rootBill i d₀ K R ∧
    (D.rootBill i d₀ K R=2*(Y K.card (D.targetIndex i d₀ R)).sum ↔ D.Fits i (K ∪ R)) := by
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
    rw [D.rootBill_step z p x m,D.target_step x m]
    exact sharp_mix l h (fun k => ⟨k.1,k.2.1,D.mono_unique k.2.2 f⟩)
      o (fun k => y (D.height_pos a z p k.1))

end Hex.Honey.World
