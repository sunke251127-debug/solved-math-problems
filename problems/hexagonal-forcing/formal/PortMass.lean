import PortDrop

/-! Strict comparison of weighted messages in the (off, total) order. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

noncomputable def margin (S : Finset D.Area) (t : D.Gate) (w : D.WeightFn) (b : Bool) :=
  ∑ s ∈ (D.forms S).filter (fun g => D.activeAt t g=b), w s

theorem margin_gap (a : D.Separated) (m : t ∈ D.freeEnds S)
    (w : D.WeightFn) (p : ∀ s, 0 < w s)
    (e : ∀ s, w (reverseAt t.val s)=w s) :
    0 < D.margin S t w true ∧ D.margin S t w true < D.margin S t w false := by
  let A := (D.forms S).filter (fun g => D.activeAt t g=true)
  let B := (D.forms S).filter (fun g => D.activeAt t g=false)
  let f := reverseAt t.val
  have inv : Function.Involutive f := D.reverse_twice _
  have v := D.end_label m
  obtain ⟨s,h,b⟩ := D.both_bits v true
  refine ⟨sum_pos (fun _ _ => p _) ⟨s,mem_filter.mpr ⟨h,b⟩⟩,?_⟩
  have l : A.image f ⊆ B := by
    intro g hg
    obtain ⟨r,rh,rfl⟩ := mem_image.mp hg
    exact mem_filter.mpr (D.turn_off a v (mem_filter.mp rh).1 (mem_filter.mp rh).2)
  obtain ⟨g,u,y,n⟩ := D.missed_off a m
  have sub : (B \ A.image f).Nonempty := by
    refine ⟨g,mem_sdiff.mpr ⟨mem_filter.mpr ⟨u,y⟩,?_⟩⟩
    rintro z
    obtain ⟨r,rh,rfl⟩ := mem_image.mp z
    exact n (show f (f r) ∈ D.forms S by rw [inv r];exact (mem_filter.mp rh).1)
  have he : (∑ r ∈ A.image f, w r)=D.margin S t w true := by
    rw [sum_image inv.injective.injOn]
    exact sum_congr rfl fun _ _ => e _
  rw [← he]
  exact (Nat.lt_add_of_pos_left (sum_pos (fun _ _ => p _) sub)).trans_eq
    (sum_sdiff l)

noncomputable def receiveSum (S : Finset D.Area) (t : D.Gate) (w : D.WeightFn) (x : Vec) :=
  ∑ s ∈ D.forms S, w s*D.receive t x s

theorem receive_split (S : Finset D.Area) (t : D.Gate) (w : D.WeightFn) (x : Vec) :
    D.receiveSum S t w x=D.margin S t w false*x.off + D.margin S t w true*x.on := by
  rw [receiveSum,margin,margin,sum_filter,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold receive
  cases D.activeAt t s <;> simp [Vec.get]

theorem strict_collect (a : D.Separated) (m : t ∈ D.freeEnds S)
    (w : D.WeightFn) (p : ∀ s, 0 < w s)
    (e : ∀ s, w (reverseAt t.val s)=w s) (l : Beats x y) :
    D.receiveSum S t w y ≤ D.receiveSum S t w x ∧
    (D.receiveSum S t w x=D.receiveSum S t w y ↔ x=y) := by
  obtain ⟨u,h⟩ := D.margin_gap a m w p e
  obtain ⟨d,hz⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have g (z : Vec) :
      D.receiveSum S t w z=(d+1)*z.off + D.margin S t w true*z.sum := by
    rw [D.receive_split,hz,Nat.succ_eq_add_one,Vec.sum]
    ring
  rw [g,g]
  have j := Nat.mul_le_mul_left (d+1) l.1
  have k := Nat.mul_le_mul_left (D.margin S t w true) l.2
  refine ⟨Nat.add_le_add j k,⟨fun r => exact_eq.mp ?_,fun r => by rw [r]⟩⟩
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<d+1) (by omega),
    Nat.eq_of_mul_eq_mul_left u (by omega)⟩

end Hex.Honey.World
