import DeltaNarrow

/-! When the two central ports pay the entire remainder the missing pair is forced. Full size measurements ensure uniqueness below order 38. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {D} {E : World} {l : ℕ} {s : D.Gate} {r v : E.Gate}

noncomputable def forkSizes (D : World) : Multiset (Multiset ℕ) :=
  (D.forks 3).val.map D.widths

theorem SameSizes.four (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l) (w : Shores.Delta.variation D.A=4)
    (z : k<38 ∨ ∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22)
    (i : t≠s) (j : r≠v) (p : D.forks 3={t,s}) (q : E.forks 3={r,v}) :
    (D.widths t=E.widths r ∧ D.widths s=E.widths v) ∨
    (D.widths t=E.widths v ∧ D.widths s=E.widths r) := by
  have mt : t ∈ D.forks 3 := by rw [p]; simp
  have mr : r ∈ E.forks 3 := by rw [q]; simp
  obtain ⟨x,o,_⟩ := D.ternary_root d a mt
  obtain ⟨y,u,_⟩ := E.ternary_root e b mr
  obtain ⟨Z,h,f⟩ := D.widths_repair d a w i p o
  obtain ⟨U,n,m⟩ := E.widths_repair e b (g.shift.symm.trans w) j q u
  rw [← (h.shift g.1 g.2).unique n,← g.1] at m
  have c := E.widths_triple e b mr
  have t' := E.widths_triple e b (show v ∈ E.forks 3 by rw [q]; simp)
  rw [← g.1] at c t'
  apply ordered (D.widths_triple d a mt) c t'
  by_cases H : ∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22
  · apply f.unique m
    exact .inl ((D.center_type d a (by rw [p];simp [i]) o).trans (if_pos H))
  exact g.narrow a b d e w (z.resolve_right H) H i j p q

theorem SameSizes.signature (g : SameSizes D E) (a : Optimal D.A k) (b : Optimal E.A l)
    (d : 3≤k) (e : 3≤l)
    (z : Shores.Delta.variation D.A=4 → k<38 ∨ ∃ m, 0<Shores.Delta.excess D.A m ∧ m%35=22) :
    D.forkSizes=E.forkSizes := by
  have c := g.number a b d e
  rcases D.fork_readout d a with ⟨h,_⟩|⟨h,_⟩|⟨h,w⟩
  · simp [forkSizes,card_eq_zero.mp h,card_eq_zero.mp (c.symm.trans h)]
  · obtain ⟨t,p⟩ := card_eq_one.mp h
    obtain ⟨r,q⟩ := card_eq_one.mp (c.symm.trans h)
    simp [forkSizes,p,q,g.one a b d e p q]
  obtain ⟨t,s,i,p⟩ := card_eq_two.mp h
  obtain ⟨r,v,j,q⟩ := card_eq_two.mp (c.symm.trans h)
  have f := w.elim (fun w => g.four a b d e w (z w) i j p q)
      (fun w => g.six a b d e w i j p q)
  rw [forkSizes,forkSizes,p,q,insert_val_of_notMem (show t ∉ ({s} : Finset D.Gate) by simp [i]),
      insert_val_of_notMem (show r ∉ ({v} : Finset E.Gate) by simp [j]),
      singleton_val,singleton_val,Multiset.map_cons,Multiset.map_cons,Multiset.map_singleton,Multiset.map_singleton]
  rcases f with ⟨f,y⟩|⟨f,y⟩
  · rw [f,y]
  rw [f,y]
  exact Multiset.pair_comm _ _

end World
end Hex.Honey
