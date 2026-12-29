import FrozenArm
import FrozenSum
import FrozenWeight

/-! A single leaf deletion. When the leaf meets the root, a complete
arm is absorbed. Otherwise a message is passed to the parent. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


def PaidStep (r i : D.Area) (S : Finset D.Area) (d : D.Gate → Mark) :=
  ∃ d', D.AlignedAway r (S.erase i) d' ∧
    ∃ a o b h : ℕ, D.fee i=a+b ∧ D.toRoot r i+(b:ℤ)=(o:ℤ) ∧
      D.spanAway r S d=D.spanAway r (S.erase i) d'+2*h+o+b ∧
      invoice a o b h*D.frozenSum r (S.erase i) d' ≤ D.frozenSum r S d

theorem absorb_step (a : D.FrozenFrame r) (p : r ∈ S) (m : i ∈ S) (y : i≠r)
    (l : D.ties S i={t}) (z : D.AlignedAway r S d) (j : t ∈ D.joint r)
    (b : Disjoint W (D.joint i)) (f : D.surface r S=W ∪ (D.joint i).erase t)
    (g : D.surface r (S.erase i)=W) :
    D.PaidStep r i S d := by
  have x := (D.in_ties.mp (l.symm ▸ mem_singleton_self t)).1
  have v : D.InOrder i t d := fun u h => z _ m _ (mem_erase.mp h).2
    (f.symm ▸ mem_union_right W h)
  obtain ⟨c,o,e,h,k,u,w,q⟩ := D.make_packet a y x v (fun _ => D.outside_weights a p y l)
  have b' : r ∈ S.erase i := mem_erase.mpr ⟨y.symm,p⟩
  refine ⟨d,?_,c,o,e,h,k,by rw [D.incoming_value p y l,if_pos j];exact u,?_,?_⟩
  · intro i' n t' l' g'
    apply z _ (mem_erase.mp n).2 _ l'
    rw [g] at g'
    exact f.symm ▸ mem_union_left _ g'
  · rw [spanAway,spanAway,g,f,sum_union (b.mono_right (erase_subset ..)),card_erase_of_mem m]
    have := card_pos.mpr ⟨i,m⟩
    omega
  rw [D.frozen_peel b' m l b f (by rw [g]) d,D.frozen_absorb j,frozenSum,g]
  exact Nat.mul_le_mul_right _ q

theorem transmit_step (a : D.FrozenFrame r) (p : r ∈ S) (m : i ∈ S) (y : i≠r)
    (l : D.ties S i={t}) (z : D.AlignedAway r S d) (j : t ∉ D.joint r)
    (b : Disjoint W (D.joint i)) (f : D.surface r S=W ∪ (D.joint i).erase t)
    (g : D.surface r (S.erase i)=insert t W) :
    D.PaidStep r i S d := by
  have x := (D.in_ties.mp (l.symm ▸ mem_singleton_self t)).1
  have v : D.InOrder i t d := fun u h => z _ m _ (mem_erase.mp h).2
    (f.symm ▸ mem_union_right W h)
  have lo (u) (h : u ∈ D.joint i) : 0≤D.valence i u :=
    a.nonneg i u h (fun b => j (D.shared_root p y l h b ▸ b))
  obtain ⟨w,e,q,h⟩ := a.pass i y lo t x d v
  have c : t ∉ W := fun u => disjoint_left.mp b u x
  have len : 0<w.length := by unfold Sends at e;omega
  have b' : r ∈ S.erase i := mem_erase.mpr ⟨y.symm,p⟩
  refine ⟨_,D.away_update a z j x g f len q,D.fee i,0,0,0,rfl,?_,?_,?_⟩
  · simp [D.incoming_value p y l,j]
  · have w' : (∑ u ∈ W, (Function.update d t w u).length)=∑ u ∈ W, (d u).length := by
      refine sum_congr rfl fun u r => ?_
      rw [Function.update_of_ne (show u ≠ t from fun h => c (h ▸ r))]
    rw [spanAway,spanAway,card_erase_of_mem m,g,sum_insert c,Function.update_self,
      w',f,sum_union (b.mono_right (erase_subset ..))]
    unfold Sends at e
    have := card_pos.mpr ⟨i,m⟩
    omega
  have w' : W ⊆ D.surface r (S.erase i) := by rw [g];exact subset_insert ..
  have s : t ∈ D.freeEnds (S.erase i) := (mem_sdiff.mp
    (show t ∈ D.surface r (S.erase i) from g.symm ▸ mem_insert_self t W)).1
  rw [D.frozen_peel b' m l b f w' d,D.frozen_insert c g,
    show invoice (D.fee i) 0 0 0=2^D.fee i by simp [invoice,X,Branch.e],← D.scale_receive]
  exact D.weak_collect a.sep s _ (D.freeze_other j d c) h.lower

theorem paid_step (a : D.FrozenFrame r) (p : r ∈ S) (m : i ∈ S) (y : i≠r)
    (l : D.ties S i={t}) (z : D.AlignedAway r S d) : D.PaidStep r i S d := by
  obtain ⟨W,b,f,g,v⟩ := D.surface_cut a p m y l
  by_cases j : t ∈ D.joint r
  · exact D.absorb_step a p m y l z j b f (g j)
  exact D.transmit_step a p m y l z j b f (v j)

end Hex.Honey.World
