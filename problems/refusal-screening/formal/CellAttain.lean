import CellStairs

/-! The staircase realizes the numerical upper bound with nested
rows, so in particular the general degree criterion is sharp. -/
namespace Screening.Cells
open Finset Layers Layers.Seat
set_option synthInstance.maxSize 2048

variable {a b K : ℕ}

def lead : Stairs a b K → Stairs a b K
  | .inr (.inl z) => L z.1
  | x => x

def finishAt : Stairs a b K → Stairs a b K
  | .inr (.inl z) => R z.2.1
  | x => x

theorem stairs_vote (z : Crowd a b K) : M z ∈ centers (stairs a b K) K := by
  obtain ⟨T,s,t,l,r⟩ := stairs_cut z
  exact mem_centers.mpr ⟨pivotal_of (stairs_route z) t s (.inr l) (.inl rfl) (.inr r),rfl⟩

theorem stair_center (x : Stairs a b K) :
    x ∈ centers (stairs a b K) K ↔ ∃ z, M z = x := by
  constructor
  · intro p
    have v := (mem_centers.mp p).2
    rcases x with i|z|j
    · cases v
    · exact ⟨z,rfl⟩
    cases v
  rintro ⟨z,rfl⟩
  exact stairs_vote z

theorem stair_count (a b K : ℕ) : (centers (stairs a b K) K).card = grid a b K := by
  have eq : centers (stairs a b K) K =
      (univ : Finset (Crowd a b K)).image M := by
    ext x
    simp only [stair_center,mem_image,mem_univ,true_and]
  have inj : Function.Injective (M : Crowd a b K → Stairs a b K) := by
    intro x y e
    simpa [M] using e
  rw [eq,card_image_of_injective _ inj,card_univ,crowd_size]

theorem stair_left (a b K : ℕ) :
    layer (stairs a b K) left = (univ : Finset (Fin a)).image L := by
  ext x
  rcases x with i|z|j <;> simp [layer,stairs,weave,L]

theorem stair_right (a b K : ℕ) :
    layer (stairs a b K) right = (univ : Finset (Fin b)).image R := by
  ext x
  rcases x with i|z|j <;> simp [layer,stairs,weave,R]

theorem stair_sizes (a b K : ℕ) :
    (layer (stairs a b K) left).card = a ∧ (layer (stairs a b K) right).card = b := by
  have il : Function.Injective (L : Fin a → Stairs a b K) := by
    intro x y e
    simpa [L] using e
  have ir : Function.Injective (R : Fin b → Stairs a b K) := by
    intro x y e
    simpa [R] using e
  rw [stair_left,stair_right,card_image_of_injective _ il,card_image_of_injective _ ir]
  simp

theorem stair_selection (a b K : ℕ) :
    Chosen (stairs a b K) (centers (stairs a b K) K) K lead finishAt := by
  intro x hx
  obtain ⟨z,rfl⟩ := (stair_center x).mp hx
  exact ⟨stairs_route z,stairs_cut z⟩

noncomputable def stairRows (a b K : ℕ) :=
  support (centers (stairs a b K) K) lead finishAt

theorem stair_nesting {i x : Fin a} (h : i.val ≤ x.val) :
    stairRows a b K (L x) ⊆ stairRows a b K (L i) := by
  intro y hy
  obtain ⟨w,m,p,rfl⟩ := support_iff.mp hy
  obtain ⟨z,rfl⟩ := (stair_center w).mp m
  have e : z.1 = x := by simpa [lead,L,M] using p
  have q := stairs_active z
  rw [← e] at h
  have v : 0 < mass a b K i.val z.2.1.val := (mass_pos _ _ _ _ _).mpr (by omega)
  let z' : Crowd a b K := ⟨i,z.2.1,⟨0,v⟩⟩
  exact support_iff.mpr ⟨M z',stairs_vote z',rfl,rfl⟩

theorem stair_condition (a b K : ℕ) :
    rowCondition (layer (stairs a b K) left) (stairRows a b K) := by
  intro i hi
  rw [stair_left] at hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp hi
  have eq : other (layer (stairs a b K) left) (stairRows a b K)
      (stairRows a b K (L l)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,p,q⟩ := mem_filter.mp hx
    rw [stair_left] at m
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    rcases le_total l.val u.val with v|v
    · have sub := stair_nesting (b := b) (K := K) v
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at q
      omega
    have sub := stair_nesting (b := b) (K := K) v
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at p
    omega
  rw [eq]
  intro u v _ _
  simp

end Screening.Cells
