import StrictMargin
import HubResponse
import PatchProduct

/-! A leaf sends its two counts to the common terminal.
A three-region system can then be counted by a single two-input sum. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate}
set_option maxHeartbeats 1200000

noncomputable def signal (i : D.Area) (t : D.Gate) := D.reply i t (fun _ => 1)

theorem signal_hot (i : D.Area) (t : D.Gate) :
    (D.signal i t).on=(D.hot i t).card := by
  rw [signal,reply]
  simp [D.yield_hot]

theorem signal_total (i : D.Area) (t : D.Gate) :
    (D.signal i t).off+(D.signal i t).on=(D.rows i).card := by
  simpa [signal,Vec.sum] using D.reply_sum i t (fun _ => 1)

theorem signal_margin (i : D.Area) (t : D.Gate) :
    (D.signal i t).on=(D.statesAt {i} t true).card ∧
    (D.signal i t).off=(D.statesAt {i} t false).card := by
  have a : (D.signal i t).on=(D.statesAt {i} t true).card := by
    simp only [D.signal_hot, D.when_active, statesAt, hot, rows]
  refine ⟨a,?_⟩
  have b := D.signal_total i t
  have c := D.margins {i} t
  unfold rows at b
  omega

theorem signal_order (w : t ∈ D.joint i) :
    1 ≤ (D.signal i t).on ∧ (D.signal i t).on < (D.signal i t).off := by
  have b := (D.near i t).mpr (D.at_joint.mp w).1
  constructor
  · rw [D.signal_hot]
    let f := fun a => if a ∈ D.sites i then D.hue t.val else false
    have z (a) (v : a ∈ D.sites i) : f a=D.hue t.val := if_pos v
    have p : f ∈ D.rows i := by
      refine D.in_rows.mpr ⟨?_,fun _ h => if_neg h⟩
      intro x d y v _
      rw [z _ d,z _ v]
      exact id
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨p,z _ b⟩⟩
  rw [(D.signal_margin i t).1,(D.signal_margin i t).2]
  exact D.strict_margin (by simpa [scope] using b)

theorem signal_diff (i : D.Area) (t : D.Gate) :
    D.bias {i} t=(D.signal i t).off-(D.signal i t).on := by
  rw [bias,(D.signal_margin i t).1,(D.signal_margin i t).2]

theorem leaves_exact (C : Fintype.card D.Area=2) (n : i≠j) (w : D.joint i={t}) :
    (D.rows j).card*(D.rows i).card+D.bias {j} t*D.bias {i} t =
      2*(maxima D.A).card := by
  letI : Nonempty D.Area := ⟨i⟩
  have h := D.contact_exact (mem_univ i) ((D.ties_all i).trans w)
  have e : ({i,j} : Finset D.Area) = univ := eq_univ_of_card _ (by simp [n,C])
  have z : univ.erase i=({j} : Finset D.Area) := by rw [← e];simp [n]
  rw [z] at h
  rw [D.global_mass]
  exact h

theorem inject_reply (j : D.Area) (t u : D.Gate) (x y : Vec) :
    (∑ s ∈ D.rows j, D.receive t x s * D.receive u y s) =
    (D.reply j u (D.receive t x)).off*y.off+(D.reply j u (D.receive t x)).on*y.on := by
  simp only [reply,yieldAt,sum_mul,← sum_add_distrib]
  refine sum_congr rfl (fun s _ => ?_)
  cases e : D.activeAt u s <;> simp [receive,e,Vec.get]

theorem three_exact (C : Fintype.card D.Area=3) (x : D.JoinAt j i t)
    (y : D.JoinAt j r u) (d : i≠r) :
    (maxima D.A).card =
      (D.reply j u (D.receive t (D.signal i t))).off*(D.signal r u).off+
      (D.reply j u (D.receive t (D.signal i t))).on*(D.signal r u).on := by
  letI : Nonempty D.Area := ⟨i⟩
  have e : ({i,r,j} : Finset D.Area)=univ := eq_univ_of_card _ (by simp [d,x.sep,y.sep,C])
  have z : univ.erase i=({r,j} : Finset D.Area) := by rw [← e];simp [d,x.sep]
  have h := D.leaf_sum (mem_univ i) ((D.ties_all i).trans x.own)
    (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [z] at h
  have w : D.ties {r,j} r={u} := by
    apply Subset.antisymm
    · exact (D.ties_mono (subset_univ _) _).trans ((D.ties_all r).trans y.own).le
    exact singleton_subset_iff.mpr (D.in_ties.mpr ⟨by simp [y.own],j,by simp,y.sep.symm,y.joint⟩)
  have l : ({r,j} : Finset D.Area).erase r={j} := by simp [y.sep]
  have k := D.leaf_sum (show r ∈ ({r,j} : Finset D.Area) by simp) w
    (D.receive t (D.signal i t)) (fun _ => 1)
    (by rw [l];simpa [scope] using D.receive_here x.joint (D.signal i t)) (fun _ _ _ => rfl)
  rw [l] at k
  rw [D.global_mass,← D.inject_reply]
  have p : (D.forms univ).card=∑ s ∈ D.forms {r,j}, D.receive t (D.signal i t) s := by
    simpa [receive,signal,D.reply_get] using h
  rw [p]
  simpa [receive,signal,D.reply_get,rows] using k

end Hex.Honey.World
