import DeltaProof
import DeltaDivide
import DeltaCross

/-! A four-port center in a picture with one cancelled pair yields a located omission with respect to the entire measured histogram. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {r : D.Area} {s : D.Gate} {Z : Multiset ℕ}

noncomputable def observed (D : World) (m : ℕ) := (Shores.read D.A m).card

theorem read_positive (hk : 3≤k) (a : Optimal D.A k) {m : ℕ} (w : m ∈ D.widths t) :
    0<D.observed (m+2) := by
  rw [observed,D.widths_read hk a]
  have z := single_le_sum (f:=fun x => (D.widths x).count m) (fun _ _ => Nat.zero_le _) (mem_univ t)
  exact (Multiset.count_pos.mpr w).trans_le z

theorem located (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (q : (D.figures r).q=4) (f : t ∈ D.forks 3) (g : s ∈ D.forks 3)
    (n : t≠s) (v : Torn D.A.card (D.widths t) (D.widths s) Z) :
    Located D.A.card D.observed (D.widths t+D.widths s) Z := by
  obtain ⟨_,_,_,_,d,w,_,_,m⟩ := D.double_profile trine_tables hk a p
    (one_lt_card.mpr ⟨t,f,s,g,n⟩)
  have u := (m.resolve_left (fun j => by have := j.1;omega)).2
  have h := (D.duo_rule hk a p f g n).1
  have c := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p f)).1
  have e := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p g)).1
  have z := D.core_mass hk a d
  have K : D.massAt r=14 := by omega
  have L : D.breadth t r + D.breadth s r < D.A.card := by
    have := (D.breadth_pair hk a c e n).1
    omega
  have x := D.fork_strip hk a h w f c (z:=0) (by have := (u.2.2 _ f).2;omega) (.inr rfl)
  have y := D.fork_strip hk a h w g e (z:=0) (by have := (u.2.2 _ g).2;omega) (.inr rfl)
  have A := x.min_four
  have B := y.min_four
  have F := D.widths_triple hk a f
  have G := D.widths_triple hk a g
  rcases remnant h (.inr rfl) L x y v with j|j
  · refine ⟨_,_,band_of_restore j F G A.1 A.2,
      D.read_positive hk a (t:=t) (Multiset.mem_map.mpr ⟨r,c,rfl⟩),?_⟩
    intro m i b l o
    rw [← K]
    exact D.fits_outside hk a w c e n i b l o
  refine ⟨_,_,band_of_restore j F G B.1 B.2,
    D.read_positive hk a (t:=s) (Multiset.mem_map.mpr ⟨r,e,rfl⟩),?_⟩
  intro m i b l o
  rw [← K,add_comm (D.breadth s r) _]
  exact D.fits_outside hk a w c e n i b l o

end World
end Hex.Honey
