import GroveFold

/-! Four residues distinguish the four contributions, even in the presence of zero child slots. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
def Bands (n : ℕ) (U V : Multiset ℕ) :=
  (∀ i ∈ U, 1≤i ∧ i≤n) ∧ (∀ i ∈ V, 1≤i ∧ i≤n)

theorem mark_hit {f : ℕ → ℕ} (e : ∀ i ∈ M, x=f i ↔ y=i) :
    (M.map f).count x=M.count y := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons i M ih =>
    have s := e i (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons,Multiset.count_cons,Multiset.count_cons,
        ih (fun _ b => e _ (Multiset.mem_cons_of_mem b))]
    simp only [s]

theorem mark_skip {f : ℕ → ℕ} (e : ∀ i ∈ M, x≠f i) :
    (M.map f).count x=0 := by
  rw [Multiset.count_eq_zero]
  intro m
  obtain ⟨i,h,g⟩ := Multiset.mem_map.mp m
  exact e _ h g.symm

theorem band_steps {U : Multiset ℕ} {K : Rows}
    (m : RangeOK (cells n) U K) : Bands n U (K.map node) := by
  constructor
  · intro i e
    obtain ⟨x,y⟩ := m.1 _ e
    unfold times cells at y
    omega
  intro i e
  obtain ⟨C,h,rfl⟩ := Multiset.mem_map.mp e
  have y := (m.2 _ h).2
  unfold unitWidth cells node at y
  unfold node
  omega

theorem Bands.time {L U V : Multiset ℕ}
    (c : Bands n U V) (s : 1≤x ∧ x≤n) :
    (columns (cells n) L U V).count (times x)=L.count x := by
  have t := c.1
  have u := c.2
  have m0 : (L.map times).count (times x)=L.count x := by
    apply mark_hit
    intro v h
    unfold times
    omega
  have m1 : (U.map unitWidth).count (times x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold unitWidth times
    omega
  have m2 : (U.map (high (cells n))).count (times x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold high times cells
    omega
  have m3 : (V.map (gapWidth (cells n))).count (times x)=0 := by
    apply mark_skip
    intro v h
    have := u v h
    unfold gapWidth unitWidth times cells
    omega
  simp only [columns,Multiset.count_add,m0,m1,m2,m3]
  omega

theorem Bands.unit {L U V : Multiset ℕ}
    (c : Bands n U V) (s : 1≤x ∧ x≤n) :
    (columns (cells n) L U V).count (unitWidth x)=U.count x := by
  have t := c.1
  have u := c.2
  have m0 : (L.map times).count (unitWidth x)=0 := by
    apply mark_skip
    intro v h
    unfold unitWidth times
    omega
  have m1 : (U.map unitWidth).count (unitWidth x)=U.count x := by
    apply mark_hit
    intro v h
    have := t v h
    unfold unitWidth
    omega
  have m2 : (U.map (high (cells n))).count (unitWidth x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold high times unitWidth cells
    omega
  have m3 : (V.map (gapWidth (cells n))).count (unitWidth x)=0 := by
    apply mark_skip
    intro v h
    have := u v h
    unfold gapWidth unitWidth cells
    omega
  simp only [columns,Multiset.count_add,m0,m1,m2,m3]
  omega

theorem Bands.reverse_time {L U V : Multiset ℕ}
    (c : Bands n U V) (s : 1≤x ∧ x≤n) :
    (columns (cells n) L U V).count (high (cells n) x)=U.count x := by
  have t := c.1
  have u := c.2
  have m0 : (L.map times).count (high (cells n) x)=0 := by
    apply mark_skip
    intro v h
    unfold high times cells
    omega
  have m1 : (U.map unitWidth).count (high (cells n) x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold high times unitWidth cells
    omega
  have m2 : (U.map (high (cells n))).count (high (cells n) x)=U.count x := by
    apply mark_hit
    intro v h
    have := t v h
    unfold high times cells
    omega
  have m3 : (V.map (gapWidth (cells n))).count (high (cells n) x)=0 := by
    apply mark_skip
    intro v h
    have := u v h
    unfold gapWidth unitWidth high times cells
    omega
  simp only [columns,Multiset.count_add,m0,m1,m2,m3]
  omega

theorem Bands.gap {L U V : Multiset ℕ}
    (c : Bands n U V) (s : 1≤x ∧ x≤n) :
    (columns (cells n) L U V).count (gapWidth (cells n) x)=V.count x := by
  have t := c.1
  have u := c.2
  have m0 : (L.map times).count (gapWidth (cells n) x)=0 := by
    apply mark_skip
    intro v h
    unfold gapWidth unitWidth times cells
    omega
  have m1 : (U.map unitWidth).count (gapWidth (cells n) x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold gapWidth unitWidth cells
    omega
  have m2 : (U.map (high (cells n))).count (gapWidth (cells n) x)=0 := by
    apply mark_skip
    intro v h
    have := t v h
    unfold gapWidth unitWidth high times cells
    omega
  have m3 : (V.map (gapWidth (cells n))).count (gapWidth (cells n) x)=V.count x := by
    apply mark_hit
    intro v h
    have := u v h
    unfold gapWidth unitWidth cells
    omega
  simp only [columns,Multiset.count_add,m0,m1,m2,m3]
  omega

end Forests
end Hex.Honey
