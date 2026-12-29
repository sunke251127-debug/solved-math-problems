import TrineCore
import TrineRays
import TrineW5x2Mode
import TrineW6x2Mode
import TrineW9x2Mode
import TrineW10x2Mode
import TrineW10x2bMode
import TrineW10x4Mode
import TrineW10x7Mode
import TrineW13x5Mode
import TrineW14x2Mode
import TrineW14x5Mode
import TrineW14x5bMode
import TrineW18x4Mode

/-! The exact spectrum of three-way terminals and negative incidences
of minimum hexagonal systems, for every forcing number. -/
namespace Hex.Honey
open Grow Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k v n q : ℕ}

theorem trine_rays : JunctionRays where
  emptyFive := TrineW5x2.profile_ray trine_tables
  emptySix := TrineW6x2.profile_ray trine_tables
  singleNine := TrineW9x2.profile_ray trine_tables
  lossTen := TrineW10x2.profile_ray trine_tables
  regularTen := TrineW10x2b.profile_ray trine_tables
  fourTen := TrineW10x4.profile_ray trine_tables
  sevenTen := TrineW10x7.profile_ray trine_tables
  fiveThirteen := TrineW13x5.profile_ray trine_tables
  doubleFourteen := TrineW14x2.profile_ray trine_tables
  lossFourteen := TrineW14x5.profile_ray trine_tables
  regularFourteen := TrineW14x5b.profile_ray trine_tables
  doubleEighteen := TrineW18x4.profile_ray trine_tables

/-- Both directions refer to the original, embedded graph problem. -/
theorem junction_exact (hk : 1≤k) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q) ↔ JunctionRule k v n q :=
  mode_classification trine_tables trine_rays hk

theorem junction_list (hk : 1≤k) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q) ↔ (v,n,q) ∈ modeList k :=
  (junction_exact hk).trans mode_listed.symm

theorem junction_number (hk : 1≤k) :
    ∃ S : Finset JunctionData, S.card=modeCount k ∧
      ∀ v n q, (v,n,q) ∈ S ↔ ∃ A, Optimal A k ∧ ShowsMode A v n q := by
  exact ⟨(modeList k).toFinset,mode_list_count k,fun _ _ _ =>
    List.mem_toFinset.trans (junction_list hk).symm⟩

theorem junction_period (hk : 15≤k) :
    (∃ A, Optimal A (k+4) ∧ ShowsMode A v n q) ↔
      ∃ A, Optimal A k ∧ ShowsMode A v n q := by
  rw [junction_exact (by omega : 1≤k+4),junction_exact (by omega : 1≤k)]
  exact mode_period hk

theorem junction_period_iff {s p : ℕ} (hs : 1≤s) (hp : 0<p) :
    (∀ k, s≤k → ∀ v n q,
      (∃ A, Optimal A (k+p) ∧ ShowsMode A v n q) ↔
      ∃ A, Optimal A k ∧ ShowsMode A v n q) ↔ 15≤s ∧ p%4=0 := by
  rw [← mode_period_iff hp]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro b
  simp only [junction_exact (hs.trans b),junction_exact (by omega : 1≤k+p)]

theorem junction_statistics (hk : 1≤k) :
    (∃ D : World, Optimal D.A k ∧ (D.forks 3).card=v ∧ D.losses.card=n) ↔
      TrineStatistics k v n :=
  trine_spectrum trine_tables trine_rays hk

theorem maximum_triples (hk : 1≤k) :
    (∀ D : World, Optimal D.A k → (D.forks 3).card ≤ trineCapacity k) ∧
    (∃ D : World, Optimal D.A k ∧ (D.forks 3).card=trineCapacity k ∧ D.losses=∅) := by
  obtain ⟨D,a,b,c⟩ := (junction_statistics hk).mpr (trine_attains k)
  exact ⟨fun E w => (E.trine_bound trine_tables hk w).1,D,a,b,card_eq_zero.mp c⟩

theorem negative_iff (hk : 1≤k) :
    (∃ D : World, Optimal D.A k ∧ D.losses.Nonempty) ↔ 10≤k ∧ k%4=2 := by
  constructor
  · rintro ⟨D,a,c⟩
    have e := (D.trine_bound trine_tables hk a).2
    have := card_pos.mpr c
    omega
  intro e
  have w : TrineStatistics k 1 1 := by
    unfold TrineStatistics trineCapacity
    split_ifs <;> omega
  obtain ⟨D,a,_,c⟩ := (junction_statistics hk).mpr w
  exact ⟨D,a,card_pos.mp (by rw [c];decide)⟩

theorem two_first_areas (D : World) (a : Optimal D.A 14) (h : 2≤(D.forks 3).card) :
    ∃ r, D.DoubleTrineType r 14 2 1 0 ∧ (D.figures r).D=2 ∧
      Fintype.card D.Area=7 ∧ D.losses=∅ ∧
      ∀ i, i≠r → D.StandardHub i ∨ D.StandardSix i :=
  D.two_first_form trine_tables a h

end Hex.Honey
