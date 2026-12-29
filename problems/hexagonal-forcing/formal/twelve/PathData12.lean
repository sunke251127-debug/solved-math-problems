import SymTwelve
import DirectDouble
import PathPage0
import PathPage1
import PathPage3
import AllInnerA
import AllInnerB
import AllInnerC
import AllInnerD
import AllInnerE
import AllInnerH

/-! Both asymmetric paths, classified at the same central clip. Only the locations of the exceptional area differ. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


open Saddle
namespace Offset12

def pages : List PathPage := [PathPage0.page,PathPage1.page,PathPage3.page]

theorem verified : ∀ p ∈ pages, PageProof OuterPath6.stock OuterPath8.stock p := by
  intro p m
  simp only [pages,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact PathPage0.verified
  · exact PathPage1.verified
  exact PathPage3.verified

theorem cover : PathCover pages := by
  have i : PathPage0.page ∈ pages := List.mem_cons_self ..
  have j : PathPage1.page ∈ pages := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have k : PathPage3.page ∈ pages :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  intro b A h
  obtain ⟨a,D,rfl,r,g⟩ := h
  cases b
  · obtain ⟨l,⟨x⟩⟩ := D.path_six12 a g
    exact x.cover a g.rooted.binary
      (x.right.six_body a x.tag innerA_cover innerB_cover innerC_cover innerD_cover innerE_cover)
      OuterPath6.checked (PathPage0.verified.extend i false) (PathPage1.verified.extend j false)
      (PathPage3.verified.extend k false)
  obtain ⟨l,⟨x⟩⟩ := D.path_end12 a g
  exact x.cover a g.rooted.binary (x.right.hub_body a x.tag inner8_cover)
    OuterPath8.checked (PathPage0.verified.extend i true) (PathPage1.verified.extend j true)
    (PathPage3.verified.extend k true)

theorem count : CountsClasses (Class12 .path6) 380491 ∧
    CountsClasses (Class12 .end8) 265436 := by
  refine both_paths verified ?_ rfl rfl cover
  change [best3_0,best3_1,best3_3].Nodup
  decide +kernel

theorem oriented : DirectCount (Class12 .path6) 760982 ∧
    DirectCount (Class12 .end8) 530872 :=
  ⟨count.1.doubled (fun e x => e.class12 x) (fun _ x => (x.rigid (.inl rfl)).no_flip),
   count.2.doubled (fun e x => e.class12 x) (fun _ x => (x.rigid (.inr (.inr rfl))).no_flip)⟩

end Offset12

end Hex.Honey.Grow
