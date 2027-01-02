import DeltaColumn

/-! Three distinct witnesses specify all entries in a degree-three multiset. Two different degree-three gates exhaust the available budget. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World
variable {A B C X : Finset Pt} {x y p o : Pt} {k : ℕ} {D : World} {t : D.Gate}
theorem named {Z : Multiset ℕ} {x y z : ℕ}
    (n : Z.card=3) (a : x ∈ Z) (b : y ∈ Z) (c : z ∈ Z)
    (f : x≠y) (g : x≠z) (h : y≠z) : Z={x,y,z} := by
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem a
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp b).resolve_left f.symm)
  have v := (Multiset.mem_cons.mp ((Multiset.mem_cons.mp c).resolve_left g.symm)).resolve_left h.symm
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem v
  simp only [Multiset.card_cons] at n
  rw [Multiset.card_eq_zero.mp (show W.card=0 by omega)]
  rfl

theorem pair_of {s : D.Gate} (d : 3≤k) (a : Optimal D.A k)
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (b : t≠s) : D.forks 3={t,s} := by
  have p := (D.limited_triples trine_tables d a).1
  have m : ({t,s} : Finset D.Gate) ⊆ D.forks 3 := insert_subset f (singleton_subset_iff.mpr g)
  exact (eq_of_subset_of_card_le m (by simpa [b] using p)).symm

theorem seen_six {s : D.Gate} (d : 3≤k) (a : Optimal D.A k)
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (b : t≠s)
    (u : ∀ x ∈ D.widths t, ∀ y ∈ D.widths s, x+y ≠ D.A.card) :
    variation D.A=6 := by
  have v := D.peaks_echo d a
  rw [peaks,pair_of d a f g b,sum_pair b] at v
  have n := D.widths_triple d a f
  have m := D.widths_triple d a g
  exact (v.reveal (n.clear.join m.clear u)).total.trans
    (by rw [Multiset.card_add,n.size,m.size])

theorem seen_four {s : D.Gate} {x y : ℕ} (d : 3≤k) (a : Optimal D.A k)
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (b : t≠s)
    (u : x ∈ D.widths t) (v : y ∈ D.widths s) (w : x+y=D.A.card) :
    variation D.A=4 := by
  rcases D.twin_peaks d a b (pair_of d a f g b) with ⟨_,r⟩|z
  · have m : x ∈ D.widths t+D.widths s := Multiset.mem_add.mpr (.inl u)
    have n : y ∈ D.widths t+D.widths s := Multiset.mem_add.mpr (.inr v)
    have e := r x
    have h := r y
    have i := mt Multiset.count_eq_zero.mp (not_not.mpr m)
    have j := mt Multiset.count_eq_zero.mp (not_not.mpr n)
    have l := D.widths_mem d a u
    have q := D.widths_mem d a v
    simp only [excess,if_pos (show 0<x ∧ x<D.A.card by omega),
      if_pos (show 0<y ∧ y<D.A.card by omega),
      show D.A.card-x=y by omega,show D.A.card-y=x by omega] at e h
    omega
  exact z.1

end Shores.Delta
end Hex.Honey
