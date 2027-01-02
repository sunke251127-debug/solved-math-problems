import SkeletonLedger
import TideTwo

/-! An arbitrary isomorphism of labelled region graphs preserves the complete side histogram. The result does not require any classification table. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


namespace Iso
variable {s : Iso D E} {U : Finset D.Gate} {V : Finset D.Area}

noncomputable def readingsAt (D : World) (m : ℕ) (t : D.Gate) :=
  ∑ i ∈ D.adjacentAreas t, if Holds D i t m then 1 else 0

theorem Along.readings (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (m : ℕ) : readingsAt D m t=readingsAt E m u := by
  rw [readingsAt,readingsAt,← h.areas,sum_image s.f.injective.injOn]
  exact sum_congr rfl fun i x => by simp only [h.sides hk a hn b x]

theorem lone (hk : 3≤k) (a : Optimal D.A k) (d : t ∉ both D) (m : ℕ) :
    readingsAt D m t=if m=2 then 1 else 0 := by
  letI := Estuary.areas hk a
  have h : D.numRegion t=1 := by
    have := mt (shared_iff hk a).mpr d
    have := D.area_pos t
    omega
  have v (i) (x : i ∈ D.adjacentAreas t) : Holds D i t m ↔ m=2 := by
    have p := (Shores.two_iff hk a x).mpr h
    exact ⟨fun y => Shores.one_volume hk a x y p,fun y => y.symm ▸ p⟩
  calc
    _ = ∑ _i ∈ D.adjacentAreas t, if m=2 then 1 else (0:ℕ) :=
      sum_congr rfl fun i x => by simp only [v i x]
    _ = _ := by rw [sum_const,nsmul_eq_mul,D.area_card,h,Nat.cast_one,one_mul]

theorem adding (hk : 3≤k) (a : Optimal D.A k) (m : ℕ) :
    tally D m=(2*k-(both D).card)*(if m=2 then 1 else 0)+∑ t ∈ both D, readingsAt D m t := by
  change ∑ t, readingsAt D m t=_
  rw [← sum_sdiff (subset_univ (both D))]
  congr 1
  rw [← end_total hk a,← card_univ,← card_sdiff_of_subset (subset_univ (both D)),
    ← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun t x => lone hk a (mem_sdiff.mp x).2 m

theorem measured (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) : tally D=tally E := by
  obtain ⟨g,r,v,e⟩ := s.gates hk a hn b
  have z := equal_order hk a hn b s.f s.cells
  funext m
  rw [adding hk a,adding hn b,← e,card_image_of_injOn v,sum_image v,z]
  exact congrArg (_+·) (sum_congr rfl fun t x => (r _ x).readings hk a hn b m)

theorem invariant (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (c : CommonTree D E) :
    k=n ∧ ∀ m, (Shores.read D.A m).card=(Shores.read E.A m).card := by
  obtain ⟨s⟩ := forget hk a hn b c
  refine ⟨equal_order hk a hn b s.f s.cells,fun m => ?_⟩
  rw [Shores.exact_count hk a,Shores.exact_count hn b,s.measured hk a hn b]

end Iso

end Skeleton

end Hex.Honey.Books
