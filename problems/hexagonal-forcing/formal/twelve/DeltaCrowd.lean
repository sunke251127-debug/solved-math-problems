import DeltaRepair

/-! Two different repairs single out two different noncentral entries in the visible four. Their sum forces the remaining noncentral entry, with no distinctness hypothesis on repeated values. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {M N Z : Multiset ℕ} {x y z : ℕ}

theorem shown_four (v : Z.card=4) (s : Z.sum=3*h)
    (l : ∀ m ∈ Z, m<h) (r : b ∈ Z) (p : x ∈ Z) (q : y ∈ Z)
    (i : b≠x) (j : b≠y) (n : x≠y) :
    ∃ w, w<h ∧ b+x+y+w=3*h ∧ Z={b,x,y,w} := by
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem r
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp p).resolve_left i.symm)
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp ((Multiset.mem_cons.mp q).resolve_left j.symm)).resolve_left n.symm)
  simp only [Multiset.card_cons] at v
  obtain ⟨w,rfl⟩ := Multiset.card_eq_one.mp (show W.card=1 by omega)
  simp only [Multiset.sum_cons,Multiset.sum_singleton] at s
  exact ⟨w,l w (by simp),by omega,rfl⟩

structure Band (h a b : ℕ) (M Z : Multiset ℕ) : Prop extends Remnant h 0 M Z a b where
  min : 70≤a
  grid : a%35=0
  size : Z.card=4
  total : Z.sum=3*h
  range : ∀ m ∈ Z, m<h

theorem Band.distinct (f : Band h a b M Z) (r : h%35=14) :
    b≠h-(b-a) := by
  have := f.lt
  have := f.grid
  have := f.mark
  have := f.range _ f.live
  omega

theorem Band.wider (f : Band h a b M Z) (g : Band h c b N Z)
    (r : h%35=14) (u : a<c) :
    c ∉ M ∧ ∀ z ∈ M, ¬Central z → h<c+z := by
  have p := f.grid
  have q := g.grid
  have v := g.lt
  have k := g.mark
  have l := f.range b f.live
  constructor
  · rw [f.restore]
    intro m
    have y : c ∈ Z := (Multiset.mem_cons.mp ((Multiset.mem_cons.mp m).resolve_left (by omega))).resolve_left (by omega)
    have := f.single _ y (.inr q)
    omega
  obtain ⟨w,m,e,t⟩ := shown_four f.size f.total f.range f.live f.last g.last
    (f.distinct r) (g.distinct r) (by omega)
  intro x y n
  simp [f.restore,t] at y
  unfold Central at n
  omega

end Shores.Delta
end Hex.Honey
