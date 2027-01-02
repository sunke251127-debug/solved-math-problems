import Patterns.AxisFlowRowGridDegree

/-!
# Finite checks for the two-length comparison

First cover the portion where both lengths are short.
When only the smaller length is short, check differences
in one variable. On the last quadrant use the shorter
length and the separation as the two variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Conv.Differences Grid

variable {p h s n t i j a b d k : ℕ} {u v : Grid.Corner} {us : List Grid.Corner}

namespace RowGrid

def one_test (c d : ℕ) (f : ℕ → ℤ) :=
  ((List.range c).all fun i => decide (0 ≤ f i)) &&
    line d (sample (fun a => f (c+a)) (d+1))

def curve_test (p h s : ℕ) (u v : Corner) :=
  let c := cut p h
  let d := 4*h+1
  let f := curve p h s u v
  ((List.range c).all fun i =>
    ((List.range c).all fun j => Nat.blt j i || decide (0 ≤ f i j)) &&
      line d (sample (fun a => f i (c+a)) (d+1))) &&
    signs d d (fun a b => f (c+a) (c+a+b))

def verify (p h s : ℕ) (u v : Corner) :=
  one_test (cut p h) (2*(h+h-1)) (Grid.turn h h u v p) && curve_test p h s u v

def Pass (p h s : ℕ) (u v : Corner) : Prop :=
  (∀ i, 0 ≤ Grid.turn h h u v p i) ∧ ∀ i j, i ≤ j → 0 ≤ curve p h s u v i j

theorem one_ok {f : ℕ → ℤ} (ht : one_test t d f=true)
    (hd : Degree d (fun a => f (t+a))) (i : ℕ) : 0 ≤ f i := by
  simp only [one_test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  rcases le_or_gt t i with hi|hi
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact line_nonneg hd ht.2 a
  exact ht.1 i hi

theorem curve_ok (hh : 2 ≤ h) (ht : curve_test p h s u v=true) (hij : i ≤ j) :
    0 ≤ curve p h s u v i j := by
  simp only [curve_test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  rcases le_or_gt (cut p h) i with hi|hi
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact signs_nonneg (final_degree p s hh u v) ht.2 a b
  obtain ⟨h0,h1⟩ := ht.1 i hi
  rcases le_or_gt (cut p h) j with hj|hj
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hl := final_line (p:=p) (h:=h)
      (show Affine (fun n => cut p h+n) from ⟨1,cut p h,fun n => by ring⟩) (fun n => by omega)
    exact line_nonneg (curve_degree p s hh u v (constant_line p h i) hl) h1 a
  have hu := h0 j hj
  simpa [Nat.blt, Nat.ble_eq,show ¬ j+1 ≤ i by omega] using hu

theorem verify_ok (hh : 2 ≤ h) (ht : verify p h s u v=true) : Pass p h s u v := by
  have hl := final_line (p:=p) (h:=h)
    (show Affine (fun n => cut p h+n) from ⟨1,cut p h,fun n => by ring⟩) (fun n => by omega)
  rw [verify,Bool.and_eq_true] at ht
  exact ⟨one_ok ht.1 (turn_degree hh h u v _ _ hl),fun _ _ hij => curve_ok hh ht.2 hij⟩

end RowGrid

end Patterns.Weighted.AxisFlow
