import RatesBySize
import ReadBoth

/-! Reading the frequency table along an arbitrary traversal, with
all units of slack retained. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

namespace World
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {L M : List D.Area}

def readRest : List ℕ → Bool → Rate → ℕ
  | [], _, _ => 0
  | [b], h, F => ((endPacket b h).map fun a => F a.1 a.2.2).sum
  | b::c::Z, h, F => readRest (c::Z) (!h) (foldBill (innerPacket b h) F)

def readFull : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b::Z, k => readRest Z true (foldBill (endPacket b false) fun _ m => if m=k then 1 else 0)

theorem fee_tail (a : D.TwoKinds) (v : D.SizeRates) (q : ∀ i, D.DistinctHues i)
    (h : (i::L).IsChain D.nextRegion) (d : (i::L).Nodup) (p : t ∈ D.joint i)
    (w : t ∉ D.ties (i::L).toFinset i) (F : Rate) :
    D.payout (i::L).toFinset t F=readRest ((i::L).map D.fee) (D.isHub i) F := by
  induction L generalizing i t F with
  | nil =>
    have b := v i t p t p
    rw [if_pos rfl] at b
    rw [List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact b (fun a => F a.1 a.2.2)
  | cons j L ih =>
    obtain ⟨n,u,x,y⟩ := h.rel_head
    have m : i ∈ (i::j::L).toFinset := by simp
    obtain ⟨b,f⟩ := D.trim_tie (q i) p w (by simp : j ∈ (i::j::L).toFinset) n x y
    have g := v i t p u x
    rw [if_neg f] at g
    have e := D.tip_removed a.binary d (List.mem_cons_self : j ∈ j::L) x y
    rw [D.payout_step m b p F (Or.inl f) g,D.drop_region d,
        ih (List.isChain_cons_cons.mp h).2 (List.nodup_cons.mp d).2 y e,D.alternate_flag a h.rel_head]
    rfl


theorem first_block (hk : 7≤k) (a : Optimal D.A k) (q : ∀ i, D.PathSite i)
    (b : D.Traversal n (i::L)) : ∃ t, D.joint i={t} ∧ D.isHub i=false := by
  have h : 3≤k := by omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have tree := D.balanced_start (by omega) l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have y := D.area_count_flat h a (fun i => (q i).flat)
  obtain ⟨t,m⟩ := D.head_leaf (D.path_kinds h a q).binary tree (by omega)
    b.linear b.simple b.full
  exact ⟨t,m,decide_eq_false (D.path_big_end h a (q i) m)⟩

theorem read_cost (hk : 7≤k) (a : Optimal D.A k) (q : ∀ i, D.PathSite i)
    (v : D.SizeRates) (p : 0<n) (b : D.Traversal n L) :
    frequency D.A=readFull (L.map D.fee) := by
  have z := b.size
  match L with
  | [] => simp at z
  | [i] => simp at z;omega
  | i::j::V =>
    haveI : Nonempty D.Area := ⟨i⟩
    obtain ⟨t,l,yi⟩ := D.first_block hk a q b
    have kinds := D.path_kinds (by omega) a q
    have zj : D.isHub j=true := by rw [D.alternate_flag kinds b.linear.rel_head,yi];rfl
    obtain ⟨_,t',x,w⟩ := b.linear.rel_head
    rw [l,mem_singleton] at x
    subst t'
    have m : i ∈ (i::j::V).toFinset := by simp
    have e : t ∈ D.joint i := l.symm ▸ mem_singleton_self t
    have f := D.tip_removed kinds.binary b.simple (List.mem_cons_self : j ∈ j::V) e w
    have r₀ := v i t e t e
    rw [if_pos rfl,yi] at r₀
    have a₀ : D.ties (i::j::V).toFinset i={t} := by rw [b.full,D.ties_all,l]
    funext d
    let F : Rate := fun _ n => if n=d then 1 else 0
    have eq : frequency D.A d=D.payout univ t F := D.exact_frequency d
    rw [eq,← b.full,D.payout_step m a₀ e F (Or.inr (fun _ _ _ => rfl)) r₀,
      D.drop_region b.simple,D.fee_tail kinds v (fun i => (q i).unique)
        (List.isChain_cons_cons.mp b.linear).2 (List.nodup_cons.mp b.simple).2 w f,zj]
    rfl

end World
end Hex.Honey
