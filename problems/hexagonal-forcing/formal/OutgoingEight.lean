import ReplyEight
import QuietTypes

/-! The larger eight-end tables cannot be extremal. At most one
discount is handled by a separate first-marginal estimate. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem wide_outgoing (a : D.WideEight i) (z : D.zeroPorts i=∅) (p : t ∈ D.joint i)
    (q : K ⊆ D.joint i) : D.EightThrough i t K := by
  have total := D.wide_strict a z q
  obtain ⟨m,e,l,h⟩ := a
  rw [D.no_odd q z,← (D.reply_ends i t K).1] at total
  refine Comparison.above ?_ total (fun b => by have := b.1.1;omega)
  by_cases b : K.card=0
  · rw [card_eq_zero.mp b,card_empty]
    obtain ⟨x,y⟩ := D.reply_ends i t ∅
    rw [D.cash] at x y
    specialize h _ p
    change 112 < _
    unfold Vec.sum at x
    omega
  have j := insert_subset p q
  have sub : D.cold i ⊆ D.asleep i (insert t K) := by
    intro s u
    obtain ⟨x,y⟩ := mem_filter.mp u
    exact D.in_asleep.mpr ⟨x,fun _ b => y _ (j b)⟩
  apply lt_of_lt_of_le _ ((Nat.mul_le_mul_right _ (m.trans (card_le_card sub))).trans
    (D.reply_min i t K))
  by_cases n : K.card=1
  · rw [n]
    decide
  have r := wide_price K.card (by omega)
  unfold Vec.sum at r
  omega

theorem eight_outgoing (a : D.ShortEight i ∨ D.WideEight i) (z : D.zeroPorts i=∅)
    (p : t ∈ D.joint i) (q : K ⊆ D.joint i) (n : t ∉ K) :
    Comparison (D.reply i t (D.lowWeight K)) (times 2 (Y K.card 0))
      ((D.rows i).card=128 ∧ D.UniqueOn (insert t K)) := by
  have b : D.EightThrough i t K := a.elim (fun g => g.through p q n)
    (fun g => D.wide_outgoing g z p q)
  have e : (D.rows i).card=128 ↔ D.ShortEight i :=
    ⟨fun x => a.resolve_right (fun y => by obtain ⟨_,_,w,_⟩ := y;omega),fun x => x.1⟩
  refine ⟨b.lower,b.equal.trans ?_⟩
  rw [e,PassedEight,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨s,g⟩ x u y v d
    rcases mem_insert.mp u with rfl|m <;> rcases mem_insert.mp v with rfl|l
    · rfl
    · exact (g _ l d).elim
    · exact (g _ m d.symm).elim
    exact card_le_one.mp s _ m _ l
  intro g
  have h := D.two_unique g
  rw [card_insert_of_notMem n] at h
  exact ⟨by omega,fun x y e => n ((g _ (mem_insert_self ..) _
    (mem_insert_of_mem y) e).symm ▸ y)⟩

theorem face_empty (q : K ⊆ W) :
    D.faceWeight ∅ K W=D.lowWeight K := by
  funext s
  unfold faceWeight lowWeight
  symm
  refine (prod_congr rfl (g:=fun u => D.receive u (Branch.face (decide (u ∈
    (∅ : Finset D.Gate))) (decide (u ∈ K))) s) ?_).trans (prod_subset q ?_)
  · intro t m
    simp only [notMem_empty,decide_false,m,decide_true]
    rfl
  intro t _ n
  simp [receive,n,Branch.face,Z,X,e,Vec.get]

end Hex.Honey.World
