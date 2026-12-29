import BlankProduct
import EightBounds

/-! A common scale factor for compared messages. -/
namespace Hex.Honey.Branch
variable {x y : Vec} {P : Prop} {a b : ℕ}

def times (m : ℕ) (x : Vec) : Vec := ⟨m*x.off,m*x.on⟩

theorem times_sum (m : ℕ) (v : Vec) : (times m v).sum=m*v.sum := by
  simp [times,Vec.sum,mul_add]

theorem times_get (m : ℕ) (v : Vec) (c : Bool) : (times m v).get c=m*v.get c := by
  cases c <;> rfl

theorem times_mix (m a b : ℕ) (u v : Vec) :
    times m (mix a b u v)=mix a b (times m u) (times m v) := by
  apply ext <;> simp only [mix,times] <;> ring

theorem output_zero (h : ℕ) (b : Bool) :
    output b 0 h=(Mark.mk b h).vec := by cases b <;> rfl

theorem output_expand (k n d : ℕ) (b : Bool) :
    output b k (n+d)=mix (coeff d).off (coeff d).on (output b k n) (output b (k+1) n) := by
  cases b
  · exact expand k n d
  exact Y_expand k n d

theorem Comparison.twice (u : 2*y.off ≤ x.off) (v : 2*y.sum ≤ x.sum)
    (w : x.off=2*y.off ∧ x.sum=2*y.sum ↔ P) : Comparison x (times 2 y) P :=
  ⟨⟨u,by rw [times_sum];exact v⟩,by rw [← exact_eq,Exact,times_sum];exact w⟩

theorem Comparison.above (u : 2*y.off < x.off) (v : 2*y.sum < x.sum)
    (w : ¬P) : Comparison x (times 2 y) P :=
  Comparison.twice u.le v.le (iff_of_false (fun h => u.ne' h.1) w)

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem strict_reserve {f : ℕ → ℕ} {Z : Finset D.Gate} {b : Bool} {j : ℕ} {P : Prop}
    (law : D.ReserveLaw i f) (z : Z ⊆ W) (h : K ⊆ W) (u : W ⊆ D.joint i)
    (p : t ∈ D.joint i) (r : t ∉ W)
    (cost : reserveCost f b j Z.card (K \ Z).card (K ∩ Z).card) (e : ¬P) :
    Comparison (D.reply i t (D.faceWeight Z K W)) (times 2 (output b K.card j)) P := by
  have a := D.face_off law z h u p r
  have c := D.face_sum law z h u
  unfold reserveCost at cost
  rw [card_sdiff_add_card_inter] at cost
  apply Comparison.above (cost.1.trans_le a) _ e
  rw [D.reply_sum]
  exact cost.2.trans_le c

end Hex.Honey.World
