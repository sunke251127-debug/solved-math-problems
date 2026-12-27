import BranchWeights
import MenuResult

/-! One shared bit determines which of the two input counts is used.
The four-port patch transmits the same matrix in either orientation. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}
variable {d : D.Gate → ℕ}

noncomputable def receive (t : D.Gate) (v : Vec) : D.WeightFn :=
  fun s => v.get (D.activeAt t s)

theorem receive_here (h : t ∈ D.joint i) (y : Vec) :
    D.LocalAt (D.sites i) (D.receive t y) := by
  intro s g e
  exact congrArg y.get (D.same_active.mpr (e _ ((D.near ..).mpr (D.at_joint.mp h).1)))

theorem one_input (i : D.Area) (t : D.Gate) (x : Vec) :
    (∑ s ∈ D.rows i, D.receive t x s)=
      ((D.rows i).card-(D.hot i t).card)*x.off+(D.hot i t).card*x.on := by
  have sub : D.hot i t ⊆ D.rows i := filter_subset ..
  rw [← sum_sdiff sub]
  have f (s) (m : s ∈ D.rows i \ D.hot i t) : D.receive t x s=x.off := by
    obtain ⟨b,n⟩ := mem_sdiff.mp m
    have c : ¬ D.lit t s := fun h => n (mem_filter.mpr ⟨b,h⟩)
    rw [receive,D.when_cold.mpr c]
    rfl
  have g (s) (m : s ∈ D.hot i t) : D.receive t x s=x.on := by
    rw [receive,D.when_active.mpr (mem_filter.mp m).2]
    rfl
  rw [sum_congr rfl f,sum_congr rfl g,sum_const,sum_const,card_sdiff_of_subset sub]
  simp

theorem hub_reply (p : D.HubRows i) (a : t ∈ D.joint i) (b : u ∈ D.joint i)
    (d : D.hue t.val ≠ D.hue u.val) (x : Vec) :
    D.reply i u (D.receive t x)=Branch.H x := by
  have s := D.reply_sum i u (D.receive t x)
  rw [D.one_input,p.1,p.2.1 t a] at s
  have g : (D.reply i u (D.receive t x)).on=2*x.off := by
    rw [reply,D.yield_hot]
    have f (s) (m : s ∈ D.hot i u) : D.receive t x s=x.off := by
      have n : ¬ D.lit t s := by
        intro h
        have z : s ∈ D.hot i t ∩ D.hot i u :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp m).1,h⟩,m⟩
        rw [card_eq_zero.mp (p.2.2 _ a _ b d)] at z
        exact notMem_empty _ z
      rw [receive,D.when_cold.mpr n]
      rfl
    rw [sum_congr rfl f,sum_const,p.2.1 _ b,nsmul_eq_mul,Nat.cast_id]
  apply Branch.ext _ g
  unfold Vec.sum at s
  change _=8*x.off+2*x.on
  omega

theorem feed_sep (b : Disjoint K R) (d : D.Gate → ℕ) (s) :
    D.feed d (K ∪ R) s=D.feed d K s*D.feed d R s := prod_union b

theorem feed_insert (p : u ∉ K) (d : D.Gate → ℕ) (s) :
    D.feed d (insert u K) s=D.feed d K s*D.receive u (X (d u)) s := by
  rw [feed,prod_insert p,mul_comm]
  rfl

end Hex.Honey.World
