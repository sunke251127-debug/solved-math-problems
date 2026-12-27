import PathSites
import LinearRoute

/-! The optimum has a spanning path with alternating vertex kinds and
contact colours. Both outermost regions are large. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem path_hubs (hk : 3≤k) (a : Optimal D.A k) (w : ∀ i, D.PathSite i) :
    D.hubs.card=(k-3)/4 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h (i) (_ : i ∈ univ) :
      (D.figures i).q+2*(if i ∈ D.hubs then 1 else 0)=6+2*D.fee i := by
    have y := (w i).kind
    split
    next e =>
      rw [if_pos e] at y
      rw [(D.atHub.mp e).1,y]
    next e =>
      rw [if_neg e] at y
      rw [y.1,mul_zero,add_zero]
  have j := sum_congr rfl h
  have e : univ.filter (fun i => i ∈ D.hubs)=D.hubs := by ext;simp
  rw [sum_add_distrib,← mul_sum,← sum_filter,e,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,D.sum_fee hk a] at j
  have v := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have u := D.total_ends
  have := D.area_count_flat hk a (fun i => (w i).flat)
  omega

theorem path_kinds (hk : 3≤k) (a : Optimal D.A k) (w : ∀ i, D.PathSite i) : D.TwoKinds := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have v := D.separated (by omega) l
  have b := D.binary_if_flat hk a (fun j => (w j).flat)
  have side {i t} (p : t ∈ D.joint i) :
      D.valence i t=if i ∈ D.hubs then 0 else 1 := by
    have c := (w i).kind
    split
    next h =>
      rw [if_pos h] at c
      exact (D.standard_slot v (D.standard_connector hk a h c) p).1
    next h =>
      rw [if_neg h] at c
      have u := D.zero_count hk a (i:=i) (fun _ => D.binary_nonneg hk a b)
      rw [demand,(w i).flat] at u
      have y := D.fee_cast hk a i
      have q : (D.zeroPorts i).card=0 := by omega
      have n : D.valence i t≠0 := fun f =>
        notMem_empty t (card_eq_zero.mp q ▸ (show t ∈ D.zeroPorts i from mem_filter.mpr ⟨p,f⟩))
      have m := D.binary_nonneg hk a b p
      have o := (D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp p).1)).1
      unfold debit at o
      omega
  refine ⟨b,?_⟩
  intro i j t m h y
  obtain ⟨_,p,q⟩ := D.side_totals hk l z
  have g := D.valence_total v p q t
  rw [D.neighbours_of b m h y,sum_pair y,side m,side h] at g
  split_ifs at g <;> first | omega | tauto

theorem path_big_end (hk : 3≤k) (a : Optimal D.A k) (w : D.PathSite i)
    (g : D.joint i={t}) : i ∉ D.hubs := by
  intro e
  have b := w.kind
  rw [if_pos e] at b
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨u,v,h⟩ := D.standard_pair (D.separated (by omega) l) (D.standard_connector hk a e b)
    (g.symm ▸ mem_singleton_self t : t ∈ D.joint i)
  have m : u ∈ D.joint i := by rw [h];simp
  rw [g,mem_singleton] at m
  exact v (m ▸ rfl)

def OrderedPath (n : ℕ) :=
  D.TwoKinds ∧ D.hubs.card=n ∧
    ∃ b, ∃ i j : D.Area, ∃ L : List D.Area,
      i ∉ D.hubs ∧ j ∉ D.hubs ∧ i≠j ∧ (i::L).getLast?=some j ∧ (i::L).Nodup ∧
      (i::L).toFinset=(univ : Finset D.Area) ∧ L.length=2*n ∧ D.Route b (i::L)

theorem ordered_path (hk : 7≤k) (a : Optimal D.A k) (w : ∀ i, D.PathSite i) :
    D.OrderedPath ((k-3)/4) := by
  have k' : 3≤k := by omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have y := D.path_kinds k' a w
  have n := D.area_count_flat k' a (fun j => (w j).flat)
  have tree := D.balanced_start (by omega) l (D.clean_min a.2.2.1 a.2.2.2).2.1
  have p : 1 < (univ : Finset D.Area).card := by rw [card_univ];omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.Area by omega)
  obtain ⟨i,m,_,t,e⟩ := D.pick_except tree p r
  obtain ⟨j,_,h,u,g⟩ := D.pick_except tree p i
  obtain ⟨L,b,f,v⟩ := D.trace_binary y.binary (fun i => (w i).unique)
    tree.linked m (D.hue t.val) (by rw [e];simp)
  rw [D.ties_all] at e g
  have a' : j ∈ i::L := List.mem_toFinset.mp (by rw [f];exact mem_univ _)
  have last := D.leaf_last y.binary (D.route_chain v) b ((List.mem_cons.mp a').resolve_left h) g
  refine ⟨y,D.path_hubs k' a w,_,i,j,L,D.path_big_end k' a (w i) e,
    D.path_big_end k' a (w j) g,h.symm,last,b,f,?_,v⟩
  have c := List.toFinset_card_of_nodup b
  rw [f,card_univ,List.length_cons] at c
  omega

end Hex.Honey.World
