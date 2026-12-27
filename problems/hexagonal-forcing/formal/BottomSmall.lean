import BottomAtlas

/-! Short lengths and the first two-way mean collision. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}

theorem bottom_single (t : T k=1) (a : JointOptimal A k) (x : frequency A k=z) :
    bottoms k={z} := by
  obtain ⟨w,p⟩ := Set.ncard_eq_one.mp t
  have u : frequency A ∈ jointSpectra k := ⟨A,a,rfl⟩
  rw [p,Set.mem_singleton_iff] at u
  rw [bottoms_image,p,Set.image_singleton,← u,x]

theorem bottom_one : bottoms 1={2} := by
  obtain ⟨A,a,e⟩ := J_spec (k:=1) le_rfl
  exact bottom_single T_initial.1 ⟨a,e⟩ ((size_one a).2 1)

theorem bottom_two : bottoms 2={8} := by
  have h : JointOptimal best2_0.toFinset 2 :=
    double2.2.2.1 _ (by simp [jointBests2])
  exact bottom_single T_initial.2.1 h ((best2_0_checked.bins 2).trans (by decide +kernel))

theorem bottom_three : bottoms 3={24} := by
  have h : JointOptimal best3_2.toFinset 3 :=
    double3.2.2.1 _ (by simp [jointBests3])
  exact bottom_single T_initial.2.2.1 h ((best3_2_checked.bins 3).trans (by decide +kernel))

theorem bottom_four : bottoms 4={30,64} := by
  have h : frequency best4_0.toFinset 4=30 :=
    (best4_0_checked.bins 4).trans (by decide +kernel)
  have u : frequency best4_3.toFinset 4=64 :=
    (best4_3_checked.bins 4).trans (by decide +kernel)
  rw [bottoms_image,four_spectra,Set.image_insert_eq,Set.image_singleton,h,u]

theorem bottom_five (j : J 5=256) : bottoms 5={62} := by
  obtain ⟨A,a,p,e⟩ := word_example (W:=[2]) (n:=0) (k:=5) rfl (by decide) rfl
  have h : JointOptimal A 5 := ⟨a,by rw [p,j];decide +kernel⟩
  apply bottom_single T_initial.2.2.2.2 h
  rw [e,word_bottom]
  decide +kernel

theorem bottom_six (j : J 6=512) (t : T 6=1) : bottoms 6={126} := by
  obtain ⟨A,a,p,e⟩ := word_example (W:=[3]) (n:=0) (k:=6) rfl (by decide) rfl
  have h : JointOptimal A 6 := ⟨a,by rw [p,j];decide +kernel⟩
  apply bottom_single t h
  rw [e,word_bottom]
  decide +kernel

end Hex.Honey.Radial
