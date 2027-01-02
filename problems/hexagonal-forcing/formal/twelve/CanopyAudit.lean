import CanopyCover
import EstuaryCatalog
import SurfLookup

/-! A short list of directed sides is checked against one cell mask. The verified lower bounds isolate a unique row of the full menu. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}


open Harbors Grow.Rooms Shores Sections

def ready (n : ℕ) (v : Estuary.View) :=
  v.tile ∈ patterns ∧ (∀ x ∈ v.room, present n x) ∧
    ringIn n v.room=v.tile.2.toFinset.image v.pose.map ∧ v.pin ∈ ringIn n v.room ∧
    PathTest n v.pin v.body ∧ ∀ x ∈ v.room, x ∈ v.body

instance (n v) : Decidable (ready n v) := by unfold ready;infer_instance

theorem pass {U : List Pt} {n : ℕ} {V : List Estuary.View} (h : Indexed U n)
    (c : ∀ v ∈ V, ready n v) : ∀ v ∈ V, Estuary.View.Test U.toFinset n v := by
  intro v b
  obtain ⟨p,q,u,t,d,l⟩ := c v b
  rw [ring_eq h] at u t
  exact ⟨p,fun x m => (at_index h).mp (q x m),u,t,d.pass,
    fun x m => List.mem_toFinset.mpr (l x m)⟩

theorem found {U : List Pt} {V : List Estuary.View} {n h : ℕ} {C : List Capsule} {b : Capsule}
    (hk : 3≤k) (u : H k=h) (z : Covers k (C.map Prod.fst))
    (g : ∀ c ∈ C, Sound k h c) (a : Optimal U.toFinset k)
    (i : Indexed U n) (f : ∀ v ∈ V, ready n v)
    (p : (V.map Estuary.View.anchor).Nodup) (e : Isolates C b (Estuary.View.sizes V)) :
    Occurs k b :=
  occurrence hk a fun _ v => identify hk u z g a i (pass i f) p e v

end Canopy

end Hex.Honey.Books
