import GableRead
import DeltaBook

/-! The two positive observations in one row suffice to recover all three shifted widths. The sum of those widths is twice the area. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

def list (i : Fin 5) : Multiset ℕ :=
  match i.val with
  | 0 => 0
  | 1 => {40,49,79}
  | 2 => {27,62,79}
  | 3 => {70,49,49}
  | _ => {57,49,62}

def book (i : Fin 5) : Multiset (Multiset ℕ) := if i=0 then 0 else {list i}

def Profile (D : World) (i : Fin 5) :=
  Seen D.A (list i) ∧ D.forkSizes=book i

theorem area (h : Optimal A 10) : A.card=84 := by
  rw [h.2.2.2,formula]
  decide

theorem plain (h : Optimal D.A 10) (e : D.forks 3=∅) : Profile D 0 := by
  have v := D.peaks_echo (by decide) h
  rw [peaks,e,sum_empty] at v
  exact ⟨Shores.Delta.empty v,by simp [forkSizes,e,book]⟩

theorem reconstruct (p : Shores.Delta.Triple 84 X) (a : 0<X.count x)
    (b : 0<X.count y) (d : x≠y) (s : (x+y)+z=168) : X={x,y,z} := by
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp a)
  have m := (Multiset.mem_cons.mp (Multiset.count_pos.mp b)).resolve_left d.symm
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem m
  have c := p.size
  simp only [Multiset.card_cons] at c
  obtain ⟨w,rfl⟩ := Multiset.card_eq_one.mp (show V.card=1 by omega)
  have u := p.total
  simp at u
  rw [show w=z by omega]
  rfl

theorem observed (h : Optimal D.A 10) (a : 0<excess D.A x) (b : 0<excess D.A y)
    (d : x≠y) (s : (x+y)+z=168) (v : i≠0) (e : list i={x,y,z}) :
    Profile D i := by
  have p := upper (by decide : 3≤10) h
  have c := D.forks_value (by decide) h
  unfold Rule at p
  have f : (D.forks 3).card=1 := by
    by_contra l
    have w : D.forks 3=∅ := card_eq_zero.mp (by omega)
    have g := (plain h w).1 x
    change excess D.A x=(0 : Multiset ℕ).count x at g
    simp at g
    omega
  obtain ⟨t,r⟩ := card_eq_one.mp f
  have m := (D.lone_peaks (by decide) h r).2
  have q := D.widths_triple (by decide) h (t:=t) (by rw [r];simp)
  rw [area h] at q
  rw [m x] at a
  rw [m y] at b
  have u : D.widths t=list i := (reconstruct q a b d s).trans e.symm
  exact ⟨u ▸ m,by simp [forkSizes,r,book,v,u]⟩

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
