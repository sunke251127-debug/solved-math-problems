import OutgoingEight
import RootDone

/-! Endpoint test with one port reserved for transmission. The
hypotheses are local, so the exceptional node need not be the root. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


structure UnitNode (i : D.Area) : Prop where
  size : (D.zeroPorts i).card+(D.figures i).q=8
  choices : (D.figures i).q=4 ∨ (D.figures i).q=6 ∨ (D.figures i).q=8
  four : (D.figures i).q=4 → 6 ≤ (D.cold i).card
  six : (D.figures i).q=6 → D.ReserveLaw i floorSix
  eight : (D.figures i).q=8 → D.ShortEight i ∨ D.WideEight i
  root : D.CornerLaw i

theorem unit_node (hk : 3≤k) (a : Optimal D.A k) (s : D.Separated)
    (g : D.gap i=1) (m : ∀ t ∈ D.joint i, 0≤D.valence i t)
    (p : (D.joint i).Nonempty) : D.UnitNode i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have w (t) (b : t ∈ D.joint i) : D.debit i t=if D.valence i t=0 then 1 else 0 := by
    have v := D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp b).1)
    have := m t b
    unfold debit at *
    split <;> omega
  have e := D.shared_debit hk l z i
  rw [sum_congr rfl w,← sum_filter,sum_const,nsmul_eq_mul,mul_one,demand,g] at e
  change ((D.zeroPorts i).card:ℤ)=_ at e
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  have D0 : (D.figures i).D=0 := by omega
  have c : (D.figures i).q=4 ∨ (D.figures i).q=6 ∨ (D.figures i).q=8 := by omega
  have f (x : (D.figures i).q=4) := Charge.Menu2A.checked.quiet_hub (by decide +kernel)
    (D.optimal_compact hk a i) s (D.four_cells hk a (D.atHub.mpr ⟨x,D0⟩))
  have u (x : (D.figures i).q=8) := D.eight_rows hk a g x D0 p
  refine ⟨by omega,c,f,fun x => D.reserve_six hk a s x D0,u,
    by omega,fun _ => card_eq_zero.mp (by omega),fun K h => ?_⟩
  rcases c with x|x|x
  · apply D.sharp_fail (by omega)
    rw [show (D.zeroPorts i).card/2=2 by omega]
    exact D.four_strict (f x) (by omega) x h
  · apply D.sharp_fail (by omega)
    rw [show (D.zeroPorts i).card/2=1 by omega]
    exact D.six_strict (D.middle_rows hk a s x D0) (by omega) h
  exact D.eight_bound x (by omega) (u x) h

noncomputable def outgoing (i : D.Area) (t : D.Gate) : Bool :=
  decide (t ∉ D.zeroPorts i)

theorem erased_zero (i : D.Area) (t : D.Gate) :
    ((D.zeroPorts i).erase t).card+1=(D.zeroPorts i).card+(D.outgoing i t).toNat := by
  by_cases b : t ∈ D.zeroPorts i
  · have := card_pos.mpr ⟨t,b⟩
    simp only [outgoing,b,not_true_eq_false,decide_false,Bool.toNat_false,card_erase_of_mem b]
    omega
  simp [outgoing,b]

theorem unit_corner (a : D.UnitNode i) (p : t ∈ D.joint i)
    (h : K ⊆ (D.joint i).erase t) :
    Comparison (D.reply i t (D.faceWeight ((D.zeroPorts i).erase t) K ((D.joint i).erase t)))
      (times 2 (output (D.outgoing i t) K.card ((D.zeroPorts i).card/2)))
      (D.Fits i (insert t K)) := by
  let Z := (D.zeroPorts i).erase t
  let W := (D.joint i).erase t
  have z : Z ⊆ W := erase_subset_erase _ (D.zero_sub i)
  have v := (card_le_card (show D.joint i ⊆ D.split.neighbors i from filter_subset ..))
  change (D.joint i).card≤(D.figures i).q at v
  have sz := a.size
  have r := D.erased_zero i t
  have b : (D.outgoing i t).toNat ≤ 1 := by cases D.outgoing i t <;> decide
  rcases a.choices with f|f|f
  · have j : D.zeroPorts i=D.joint i :=
      eq_of_subset_of_card_le (D.zero_sub _) (by omega)
    have o : D.outgoing i t=false := by simp [outgoing,j,p]
    have e : D.ReserveLaw i (fun _ => 6) :=
      fun _ g => (a.four f).trans (card_le_card (D.reserve_anti _ g))
    apply D.strict_reserve e z h (erase_subset ..) p (notMem_erase _ _) _ (fun q => by
      have := q.1;omega)
    have n : Z.card=3 := by unfold Z;rw [o] at r;simp only [Bool.toNat_false] at r;omega
    have l : K ⊆ Z := by unfold Z;rw [j];exact h
    have w := card_le_card l
    rw [o,show (D.zeroPorts i).card/2=2 by omega,
      n,sdiff_eq_empty_iff_subset.mpr l,card_empty,inter_eq_left.mpr l]
    exact price_four (by omega)
  · apply D.strict_reserve (a.six f) z h (erase_subset ..) p (notMem_erase _ _) _
      (fun q => by have := q.1;omega)
    have l := card_le_card (show (K \ Z) ∪ Z ⊆ W from union_subset (sdiff_subset.trans h) z)
    rw [card_union_of_disjoint sdiff_disjoint,show W=(D.joint i).erase t from rfl,
      card_erase_of_mem p] at l
    rw [show (D.zeroPorts i).card/2=1 by omega]
    refine price_six _ ?_ ?_ (card_le_card inter_subset_right)
    · unfold Z;omega
    omega
  have m := a.root.eight f
  have o : D.outgoing i t=true := by simp [outgoing,m]
  have x := D.eight_outgoing (a.eight f) m p (h.trans (erase_subset ..))
    (fun y => notMem_erase _ _ (h y))
  rw [m,erase_empty,D.face_empty h,o,Fits,and_iff_right f,card_empty]
  exact x

end Hex.Honey.World
