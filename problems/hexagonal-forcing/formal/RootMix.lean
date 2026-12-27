import RootCorner

/-! Linear expansion of one factor at the exceptional region.
The coefficient of the upper corner may vanish on odd branches. -/
namespace Hex.Honey.Branch

theorem Mark.expand (w : Mark) :
    w.vec=mix (coeff w.height).off (coeff w.height).on
      (face w.odd false) (face w.odd true) := by
  by_cases n : w.odd=true
  · rw [Mark.vec,if_pos n,n]
    simpa only [Nat.zero_add] using Y_expand 0 0 w.height
  have g := Bool.eq_false_iff.mpr n
  rw [Mark.vec,if_neg n,g]
  simpa only [Nat.zero_add] using Branch.expand 0 0 w.height

theorem sharp_mix {x y u v a b : ℕ} {p q : Prop}
    (h : y ≤ x ∧ (x=y ↔ p)) (g : v ≤ u ∧ (u=v ↔ q))
    (f : q → p) (l : 0<a) (r : p → 0<b) :
    a*y+b*v ≤ a*x+b*u ∧ (a*x+b*u=a*y+b*v ↔ q) := by
  have j := Nat.mul_le_mul_left a h.1
  have d := Nat.mul_le_mul_left b g.1
  refine ⟨Nat.add_le_add j d,⟨fun e => ?_,fun m => by rw [g.2.mpr m,h.2.mpr (f m)]⟩⟩
  have m := h.2.mp (Nat.eq_of_mul_eq_mul_left l (by omega))
  exact g.2.mp (Nat.eq_of_mul_eq_mul_left (r m) (by omega))

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}
variable {R : Finset D.Gate} {n : ℕ}

noncomputable def entry (i : D.Area) (d : D.Gate → Mark) (K R : Finset D.Gate)
    (u : D.Gate) := if u ∈ R then (d u).vec else D.factor i K u

noncomputable def chargeRow (i : D.Area) (d : D.Gate → Mark) (K R : Finset D.Gate) :
    D.WeightFn := fun s => ∏ t ∈ D.joint i, D.receive t (D.entry i d K R t) s

noncomputable def rootBill (i : D.Area) (d : D.Gate → Mark) (K R : Finset D.Gate) :=
  ∑ s ∈ D.rows i, D.chargeRow i d K R s

theorem odd_iff (z : D.AlignedEnds {i} d₀) (p : t ∈ D.joint i) :
    (d₀ t).odd=decide (t ∈ D.zeroPorts i) := by
  rw [Bool.eq_iff_iff,decide_eq_true_iff,zeroPorts,mem_filter,and_iff_right p]
  exact (z _ (mem_singleton_self i) _ p ((D.last_ends i).symm ▸ p)).2.symm

theorem charge_step (z : D.AlignedEnds {i} d₀) (p : t ∈ D.joint i)
    (b : t ∉ K) (c : t ∉ R) (s) :
    D.chargeRow i d₀ K (insert t R) s =
      (coeff (d₀ t).height).off*D.chargeRow i d₀ K R s+
      (coeff (d₀ t).height).on*D.chargeRow i d₀ (insert t K) R s := by
  let L (A B) := ∏ u ∈ (D.joint i).erase t, D.receive u (D.entry i d₀ A B u) s
  have f (A B) : D.chargeRow i d₀ A B s=D.receive t (D.entry i d₀ A B t) s*L A B :=
    (mul_prod_erase _ _ p).symm
  have g : L K (insert t R)=L K R := by
    refine prod_congr rfl fun u m => ?_
    simp only [entry,mem_insert,(mem_erase.mp m).1,false_or]
  have h : L (insert t K) R=L K R := by
    refine prod_congr rfl fun u m => ?_
    simp only [entry,factor,mem_insert,(mem_erase.mp m).1,false_or]
  rw [f,f,f,g,h]
  simp only [entry,mem_insert_self,if_true,c,if_false,factor,b,decide_false,decide_true]
  rw [Mark.expand,D.odd_iff z p]
  unfold receive
  cases D.activeAt t s <;> simp only [Vec.get,Bool.false_eq_true,if_false,if_true,Branch.mix] <;> ring

theorem rootBill_step (z : D.AlignedEnds {i} d₀) (p : t ∈ D.joint i)
    (b : t ∉ K) (c : t ∉ R) :
    D.rootBill i d₀ K (insert t R) =
      (coeff (d₀ t).height).off*D.rootBill i d₀ K R+
      (coeff (d₀ t).height).on*D.rootBill i d₀ (insert t K) R := by
  rw [rootBill,rootBill,rootBill,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun s _ => D.charge_step z p b c s

end Hex.Honey.World
