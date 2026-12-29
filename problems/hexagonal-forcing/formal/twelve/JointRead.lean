import JointNames
import BookKey

/-! A repeated label in two distinct areas denotes a shared terminal, and all shared terminals are detected. Count them once per area, even at a triple. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}

variable {G : Patches n m} {z : Fin n ≃ D.Area} {Y : Readers n m}
variable {φ : D.Block → Fin m}

theorem joint_name (e : ∀ i, (z i).val=(cells G i).toFinset)
    (k : Function.Injective φ) (a : ∀ v ∈ D.U, φ (D.lab v)=f v)
    (b : SharedCheck G f Y) (i : Fin n) (x : Fin m) :
    x ∈ Y i ↔ ∃ t ∈ D.joint (z i), φ t.val=x := by
  constructor
  · intro m
    obtain ⟨u,j,d,v⟩ := (b.2 i).1 x m
    obtain ⟨r,h,rfl⟩ := (reads e a).mp u
    obtain ⟨l,y,q⟩ := (reads e a).mp v
    obtain rfl := k q
    obtain ⟨t,g,_,rfl⟩ := D.shared_label h y (z.injective.ne d)
    exact ⟨t,g,rfl⟩
  rintro ⟨t,u,rfl⟩
  obtain ⟨v,d,w⟩ := D.pair_regions u
  obtain ⟨j,rfl⟩ := z.surjective v
  apply (b.2 i).2 j (fun h => d (congrArg z h)) _
  · exact (reads e a).mpr ⟨_,(D.near ..).mpr (D.at_joint.mp u).1,rfl⟩
  exact (reads e a).mpr ⟨_,(D.near ..).mpr (D.at_joint.mp w).1,rfl⟩

structure Decoded (z : Fin n ≃ D.Area) (Y : Readers n m) (φ : D.Block → Fin m) : Prop where
  inj : Function.Injective φ
  names : ∀ i x, x ∈ Y i ↔ ∃ t ∈ D.joint (z i), φ t.val=x
  unique : ∀ i, (Y i).Nodup

namespace Decoded
variable (q : Decoded z Y φ)
include q

theorem count (i : Fin n) : (Y i).length=(D.joint (z i)).card := by
  have h : (Y i).toFinset=(D.joint (z i)).image (fun t => φ t.val) := by
    ext x
    rw [List.mem_toFinset,q.names,mem_image]
  rw [← List.toFinset_card_of_nodup (q.unique i),h,card_image_of_injective]
  exact fun _ _ e => Subtype.ext (q.inj e)

theorem meets {i j : Fin n} (d : j≠i) :
    (∃ x ∈ Y i, x ∈ Y j) ↔ D.AdjArea (z i) (z j) := by
  constructor
  · rintro ⟨x,v,w⟩
    obtain ⟨t,u,rfl⟩ := (q.names ..).mp v
    obtain ⟨s,g,e⟩ := (q.names ..).mp w
    have eq : s=t := Subtype.ext (q.inj e)
    subst s
    exact ⟨z.injective.ne d,t,u,g⟩
  rintro ⟨_,t,g,h⟩
  exact ⟨_,(q.names ..).mpr ⟨t,g,rfl⟩,(q.names ..).mpr ⟨t,h,rfl⟩⟩

end Decoded

end Hex.Honey.Books
