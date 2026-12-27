import BoundaryPorts

/-! A leaf may be removed with the exceptional region kept to the end.
The degree sum bound persists under single deletions. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ}

structure BalTree (S : Finset D.Area) : Prop where
  linked : D.LinkedOn S
  size : (∑ i ∈ S, (D.ties S i).card)+2 ≤ 2*S.card

theorem balanced_start {k : ℕ} (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) : D.BalTree univ := by
  refine ⟨D.all_linked,?_⟩
  simp only [D.ties_all,card_univ]
  have := (D.centre_charge hk l z).2.2
  omega

theorem pick_except (w : D.BalTree S) (p : 1<S.card) (r : D.Area) :
    ∃ i ∈ S, i ≠ r ∧ ∃ t, D.ties S i={t} := by
  by_contra! e
  have low (i) (m : i ∈ S) : 2 ≤ (D.ties S i).card + if i=r then 1 else 0 := by
    have y := card_pos.mpr (D.ties_nonempty w.linked p m)
    by_cases h : i=r
    · rw [if_pos h]
      omega
    have z : (D.ties S i).card ≠ 1 := fun k =>
      let ⟨t,s⟩ := card_eq_one.mp k
      e i m h t s
    omega
  have b := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← count_sum] at b
  have l : (S.filter fun i => i=r).card ≤ 1 := by
    exact card_le_one.mpr fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm
  have := w.size
  omega

theorem balanced_delete (a : D.Binary) (w : D.BalTree S)
    (m : i ∈ S) (l : D.ties S i={t}) : D.BalTree (S.erase i) := by
  refine ⟨D.keep_linked w.linked l,?_⟩
  obtain ⟨p,j,y,b,q⟩ := D.in_ties.mp (l.symm ▸ mem_singleton_self t)
  have r : j ∈ S.erase i := mem_erase.mpr ⟨b,y⟩
  have c : t ∈ D.ties S j := D.in_ties.mpr ⟨q,i,m,b.symm,p⟩
  have g : t ∉ D.ties (S.erase i) j := by
    obtain ⟨W,_,_,e⟩ := D.cut_binary a m l
    exact (D.end_here r q).mp (e.symm ▸ mem_insert_self t W)
  have h := sum_lt_sum (s:=S.erase i) (fun j _ => card_le_card (D.ties_mono (erase_subset i S) j))
    ⟨j,r,card_lt_card (show D.ties (S.erase i) j ⊂ D.ties S j from ⟨D.ties_mono (erase_subset ..) j,fun h => g (h c)⟩)⟩
  have z := w.size
  rw [← add_sum_erase S _ m,l,card_singleton] at z
  rw [card_erase_of_mem m]
  omega

end Hex.Honey.World
