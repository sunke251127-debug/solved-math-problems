import SpotTable

/-! Both the room and all of its occupied neighbours move by the same lattice isometry. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {X P : Finset Pt} {c : Bool} {t : D.Gate}

theorem spots_image (F : Chart c) (A X : Finset Pt) :
    spots (A.image F.f) (X.image F.f)=(spots A X).image F.f := by
  ext z
  obtain ⟨p,rfl⟩ := F.onto z
  have a (S : Finset Pt) : F.f p ∈ S.image F.f ↔ p ∈ S := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro r
    obtain ⟨q,m,n⟩ := mem_image.mp r
    exact F.inj n ▸ m
  rw [a]
  simp only [spots,mem_inter,in_halo,a]
  refine and_congr_right (fun _ => and_congr_left (fun _ => ?_))
  constructor
  · rintro ⟨_,w,v⟩
    obtain ⟨q,n,rfl⟩ := mem_image.mp w
    exact ⟨_,n,F.reflect v⟩
  rintro ⟨q,h,r⟩
  exact ⟨_,mem_image_of_mem F.f h,F.adj r⟩

theorem by_pattern (hk : 2≤k) (a : Optimal D.A k) (t : D.Gate) :
    ∃ u ∈ patterns, Congruent u.1.toFinset (D.room t.val) := by
  have v : Within Rooms.forms (D.room t.val) := by
    by_cases h : 3≤k
    · exact D.room_choices h a t
    obtain ⟨_,F,y⟩ := initial_end a hk (by omega) t
    exact within_of_reads (F:=F) read_one y
  obtain ⟨L,m,b⟩ := v
  rw [← names] at m
  obtain ⟨u,r,rfl⟩ := List.mem_map.mp m
  exact ⟨_,r,b⟩

theorem size_cases (hk : 2≤k) (a : Optimal D.A k) (t : D.Gate) :
    (D.room t.val).card=2 ∨ (D.room t.val).card=4 ∨ (D.room t.val).card=6 := by
  obtain ⟨u,g,_,F,b⟩ := by_pattern hk a t
  rw [b,card_image_of_injective _ F.inj]
  exact (show ∀ u ∈ patterns, u.1.toFinset.card=2 ∨ u.1.toFinset.card=4 ∨
    u.1.toFinset.card=6 by decide +kernel) _ g

theorem spots_exact (z : D.Trim t) {u : Piece} (g : u ∈ patterns)
    (b : D.room t.val=u.1.toFinset) :
    ∃ v ∈ turns, u.1.toFinset=u.1.toFinset.image v.map ∧
      spots D.A u.1.toFinset=u.2.toFinset.image v.map := by
  have d := spots_table u g (D.hue t.val)
  obtain ⟨x,y⟩ := spots_allowed z
  have a := spots_lower z
  rw [b] at x y a
  have q := card_le_card x
  have l := d.1
  have r := eq_of_subset_of_card_le x (by omega)
  rw [r] at y ⊢
  exact d.2 (by omega) y

end Grow.Rooms

end Hex.Honey
