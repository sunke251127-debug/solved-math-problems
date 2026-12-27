import StepPair

/-! Count closest pairs. A second pair occurs precisely at mass three with odd n. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}
open Low
open scoped Classical
variable {a b x y u v d : ℕ}

noncomputable def edgeView (k n d : ℕ) := viewed k (edgeWord n d (slot n)) (edgeWord n d (slot n+1))
noncomputable def rearView (k n : ℕ) := viewed k (rearWord n (slot n)) (rearWord n (slot n+1))

theorem unique_one (k n : ℕ) :
    shortest k n 1={viewed k (central n 1) (neighbour n)} := by
  ext w
  constructor
  · rintro ⟨X,Y,p,h⟩
    cases p
    exact h
  intro h
  exact ⟨_,_,.middle,h⟩

theorem unique_two (k n : ℕ) : shortest k n 2={edgeView k n 1} := by
  ext w
  constructor
  · rintro ⟨X,Y,p,h⟩
    cases p
    exact h
  intro h
  exact ⟨_,_,.split,h⟩

theorem unique_even (p : n%2≠1) (k : ℕ) : shortest k n 3={edgeView k n 2} := by
  ext w
  constructor
  · rintro ⟨X,Y,u,h⟩
    cases u with
    | double => exact h
    | rear z => exact (p z).elim
  intro h
  exact ⟨_,_,.double,h⟩

theorem both_odd (p : n%2=1) (k : ℕ) : shortest k n 3={edgeView k n 2,rearView k n} := by
  ext w
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨X,Y,u,h⟩
    cases u with
    | double => exact .inl h
    | rear z => exact .inr h
  rintro (h|h)
  · exact ⟨_,_,.double,h⟩
  exact ⟨_,_,.rear p,h⟩

theorem different_edge (p : 3≤n) (h : slot n≤a) (g : a≤slot n+1)
    (z : slot n≤b) (w : b≤slot n+1) (k : ℕ) :
    readout k (edgeWord n 2 a) k≠readout k (rearWord n b) k := by
  have c := edge_pos p
  have l : edgeWord n 2 a ∈ words (n+1) 3 :=
    words_iff.mpr ⟨edge_size (by omega) (by omega) _,by simp [edgeWord,duo,solo,run_sum]⟩
  have t : rearWord n b ∈ words (n+1) 3 :=
    words_iff.mpr ⟨rear_size (by omega) (by omega),by simp [rearWord,duo,solo,run_sum]⟩
  exact fun e => split_spectra p h g z w k ((reads_eq l t le_rfl).mp e)

theorem different_views (p : 3≤n) (k : ℕ) : edgeView k n 2≠rearView k n := by
  intro e
  have z := congrArg Prod.fst e
  have d (a b) (x : slot n≤a) (y : a≤slot n+1) (u : slot n≤b) (v : b≤slot n+1) :=
    different_edge p x y u v k
  simp only [edgeView,rearView,viewed,arrange] at z
  rcases min_choice (readout k (edgeWord n 2 (slot n)) k)
    (readout k (edgeWord n 2 (slot n+1)) k) with t|t <;>
    rcases min_choice (readout k (rearWord n (slot n)) k)
      (readout k (rearWord n (slot n+1)) k) with v|v <;>
      rw [t,v] at z <;> exact d _ _ (by omega) (by omega) (by omega) (by omega) z

theorem shortest_count (k : ℕ) (p : 3≤n) (h : 1≤r) (s : r≤3) :
    (shortest k n r).ncard=if r=3 ∧ n%2=1 then 2 else 1 := by
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl
  · simp [unique_one]
  · simp [unique_two]
  by_cases x : n%2=1
  · rw [both_odd x,Set.ncard_pair (different_views p k),if_pos ⟨rfl,x⟩]
  simp [unique_even x,x]

end Hex.Honey.Radial
