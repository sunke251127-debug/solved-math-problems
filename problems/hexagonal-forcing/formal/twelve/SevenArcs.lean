import SevenGroups

/-! Each claimed link is witnessed by one occurrence of the same quotient label in both regions. Twelve distinct directed incidences exhaust the available budget. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

namespace Census16
variable {D : World} {L : List Pt} {R : Matrix m} {f : V → Fin m}

abbrev Contact := Seven × (Pt × I) × (Pt × I)
abbrev Sheet := Seven → List Contact
def neighbours (Y : Sheet) (i : Seven) := (Y i).map Prod.fst
def degree (Y : Sheet) (i : Seven) := (neighbours Y i).length
def faceVertex (a : Pt × I) := Honey.corner a.1 a.2

def ContactCheck (G : Groups m) (Y : Sheet) (f : V → Fin m) :=
  (ids.map (degree Y)).sum=12 ∧
  (∀ i, (neighbours Y i).Nodup) ∧
  ∀ i, ∀ e ∈ Y i, e.1≠i ∧ e.2.1.1 ∈ pts G i ∧ e.2.2.1 ∈ pts G e.1 ∧
    f (faceVertex e.2.1)=f (faceVertex e.2.2)

variable {G : Groups m} {Y : Sheet} {z : Seven ≃ D.Area}

def Occurs (z : Seven ≃ D.Area) (Y : Sheet) :=
  ∀ i j, j ∈ neighbours Y i → D.AdjArea (z i) (z j)

theorem neighbours_read (C : Coding D.A (Fin m) R.rel) (d : C.label=f)
    (h : ∀ i, (z i).val=(pts G i).toFinset) (w : ContactCheck G Y f) :
    Occurs z Y := by
  intro i j e
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp e
  obtain ⟨n,u,v,k⟩ := w.2.2 i x b
  apply World.detected_gate C (z.injective.ne n) (u:=faceVertex x.2.1) (v:=faceVertex x.2.2)
  · rw [h]
    exact has_vertex (List.mem_toFinset.mpr u) _
  · rw [h]
    exact has_vertex (List.mem_toFinset.mpr v) _
  rw [d,k]

noncomputable def actual (D : World) (i : D.Area) :=
  (D.joint i).image (D.otherArea i)

theorem actual_degree (D : World) (i : D.Area) :
    (actual D i).card=(D.joint i).card := card_image_of_injOn (D.other_inj i)

theorem actual_iff (b : D.Binary) (i j : D.Area) :
    j ∈ actual D i ↔ D.AdjArea i j := by
  constructor
  · intro v
    obtain ⟨t,m,rfl⟩ := mem_image.mp v
    exact ⟨(D.other_joint m).1,t,m,(D.other_joint m).2⟩
  rintro ⟨e,t,u,v⟩
  exact mem_image.mpr ⟨t,u,D.other_unique b u v e⟩

theorem Occurs.bound (c : Occurs z Y) (n : ∀ i, (neighbours Y i).Nodup)
    (b : D.Binary) (i : Seven) : degree Y i ≤ (D.joint (z i)).card := by
  rw [← actual_degree]
  have e : ((neighbours Y i).toFinset.image z).card=degree Y i :=
    (card_image_of_injective _ z.injective).trans (List.toFinset_card_of_nodup (n i))
  rw [← e]
  apply card_le_card
  intro _ m
  obtain ⟨j,v,rfl⟩ := mem_image.mp m
  exact (actual_iff b _ _).mpr (c i j (List.mem_toFinset.mp v))

end Census16

end Hex.Honey
