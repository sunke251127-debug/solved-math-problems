import PositiveMass
import ExtraPath

/-! Matching-independent local criterion in terms of the number of
terminals and the actual clipped row count. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


structure PathSite (i : D.Area) : Prop where
  flat : (D.figures i).D=0
  unique : D.DistinctHues i
  kind : if i ∈ D.hubs then D.fee i=0 else
    (D.figures i).q=6+2*D.fee i ∧ (D.rows i).card=64*2^D.fee i

theorem standard_away (hk : 3≤k) (a : Optimal D.A k)
    (v : D.fee i=0) : D.StandardHub i ∨ D.StandardSix i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have y := D.fee_cast hk a i
  exact (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).2.2 (by omega)

theorem standard_connector (hk : 3≤k) (a : Optimal D.A k)
    (y : i ∈ D.hubs) (v : D.fee i=0) : D.StandardHub i :=
  (D.standard_away hk a v).resolve_right (fun s => by
    have := s.1
    have := (D.atHub.mp y).1
    omega)

theorem ordinary_site (hk : 3≤k) (a : Optimal D.A k)
    (v : D.gap i=0) : D.BestSite i ↔ D.PathSite i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have d := D.next_flat hk a (by rw [v];decide)
  have f : D.fee i=0 := by rw [fee,v];rfl
  rw [BestSite,if_pos (show D.gap i≤1 by omega),BestLight,if_pos v]
  by_cases h : i ∈ D.hubs
  · refine ⟨fun _ => ⟨d,?_,by rw [if_pos h,f]⟩,fun _ => ⟨d,fun b => (b h).elim⟩⟩
    exact fun _ p => (D.standard_slot (D.separated (by omega) l)
      (D.standard_connector hk a h f) p).2
  have q := ((D.standard_away hk a f).resolve_left (fun s => h s.1)).1
  constructor
  · intro x
    exact ⟨d,(x.2 h).2,by rw [if_neg h,f];exact ⟨q,(x.2 h).1⟩⟩
  intro u
  have t := u.kind
  rw [if_neg h,f] at t
  exact ⟨d,fun _ => ⟨t.2,u.unique⟩⟩

theorem charged_site (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary)
    (d : (D.figures i).D=0) (v : 1≤D.gap i) : D.BestSite i ↔ D.PathSite i := by
  have e := D.fee_cast hk a i
  have w := D.zero_count hk a (i:=i) (fun _ => D.binary_nonneg hk a b)
  rw [demand,d] at w
  have z : D.zeroPorts i=∅ ↔ (D.figures i).q=6+2*D.fee i := by
    rw [← card_eq_zero]
    omega
  have m : D.BestSite i ↔ (D.figures i).q=6+2*D.fee i ∧
      (D.rows i).card=64*2^D.fee i ∧ D.DistinctHues i := by
    rw [BestSite,and_iff_right d]
    by_cases u : D.gap i≤1
    · have f : D.fee i=1 := by omega
      rw [if_pos u,BestLight,if_neg (show D.gap i≠0 by omega),Fits,f]
      rfl
    rw [if_neg u,Crown,z]
    rfl
  rw [m]
  constructor
  · rintro ⟨q,l,t⟩
    have n : i ∉ D.hubs := fun h => by have := (D.atHub.mp h).1;omega
    exact ⟨d,t,by rw [if_neg n];exact ⟨q,l⟩⟩
  intro r
  have l := r.kind
  split at l
  · omega
  exact ⟨l.1,l.2,r.unique⟩

theorem path_sites (hk : 3≤k) (a : Optimal D.A k) :
    (∀ i, D.BestSite i) ↔ (∀ i, D.PathSite i) := by
  have q (f : ∀ i, (D.figures i).D=0) (i) : D.BestSite i ↔ D.PathSite i := by
    by_cases h : D.gap i=0
    · exact D.ordinary_site hk a h
    have := D.fee_cast hk a i
    exact D.charged_site hk a (D.binary_if_flat hk a f) (f i) (by omega)
  exact ⟨fun h i => (q (fun u => (h u).1) i).mp (h i),
    fun h i => (q (fun u => (h u).flat) i).mpr (h i)⟩

end Hex.Honey.World
