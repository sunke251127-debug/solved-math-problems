import RadialGarden
import TwigReserve

/-! One simultaneous reading identity for an arbitrary collection of geometric reservations. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}

def dues (V : List ℕ) (t : Gauge) := (V.map fun n => t {2+35*n}).sum
def notices (G : List Pose) (V : List ℕ) := reserve (G.zip V)

theorem notices_charges (L : List Limb) :
    notices (L.map Limb.port) (L.map Limb.nodes)=charges L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change (tip e.port,35*e.nodes)::notices (L.map Limb.port) (L.map Limb.nodes)=
      (tip e.port,35*e.nodes)::charges L
    rw [ih]

theorem dues_eq (L : List Limb) (t : Gauge) :
    dues (L.map Limb.nodes) t=feesAt L t := by
  rw [dues,List.map_map]
  rfl

variable {J : List Bay}

theorem Request.perform (r : Request J V R) (s : Grid A J)
    (p : Park A (J.map Bay.port) k) :
    ∃ B, Optimal B (k+4*V.sum) ∧ ∀ t, LinearPair t →
      value B [] t + dues V t =
      value A (notices (J.map Bay.port) V) t + V.length*t {2} +
      ink (A.card+35*V.sum) R t := by
  obtain ⟨L,b⟩ := r.book s.split
  have f := b.field p s
  have z := p.stand
  rw [← b.ports,List.map_map] at z
  have a := f.all p.low p.size z
  have q := a.opt (fun e m => (b.placed e m).1.pipe)
  rw [← b.counts,← b.ports,← b.sizes]
  refine ⟨_,q,?_⟩
  intro t lt
  have v : Off A L [] := by simp [Off,OnBoard]
  have w := f.evaluate p.low a (fun _ m => (b.placed _ m).1) v t lt
  rw [dues_eq,notices_charges,List.length_map]
  simpa only [List.append_nil,show loadSize []=0 from rfl,add_zero] using w

end Radial
end Hex.Honey
