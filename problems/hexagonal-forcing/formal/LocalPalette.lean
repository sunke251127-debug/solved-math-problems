import LowJoint
import Complete5
import RootTables
import ClipMass

/-! An unmarked catalogue on cell sets alone. There are exactly
nineteen distinct entries up to congruence. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace Grow
variable {A B : Finset Pt} {S : Stock} {p n : ℕ}

def tenBank := stock (slice bank5 256)
def dozenBank := stock (slice bank6 512)
def tileBank : Stock := [best2_0,best3_0,best4_0,best4_2] ++ tenBank ++ dozenBank

theorem tile_count : tileBank.length=19 := by
  have a : tenBank.length=4 := complete5.2.2.1
  have b : dozenBank.length=11 := by rw [dozenBank,stock,List.length_map,first_six.size]
  rw [tileBank,List.length_append,List.length_append,a,b]
  rfl

theorem same_area (e : Congruent A B) : B.card=A.card := by
  obtain ⟨_,F,rfl⟩ := e
  exact card_image_of_injective _ F.inj

theorem JointCatalogue.covers (u : JointCatalogue S p n) :
    Within S A ↔ JointOptimal A p := by
  constructor
  · rintro ⟨_,m,e⟩
    exact convey_joint e (u.2.1 _ m)
  intro a
  obtain ⟨i,e,_⟩ := (u.2.2 A).mp a
  exact ⟨_,List.get_mem S i,e⟩

theorem within_union {U : Stock} :
    Within (S++U) A ↔ Within S A ∨ Within U A := by
  constructor
  · rintro ⟨B,m,g⟩
    exact (List.mem_append.mp m).imp (fun v => ⟨B,v,g⟩) (fun v => ⟨B,v,g⟩)
  rintro (⟨B,m,g⟩|⟨B,m,g⟩)
  · exact ⟨B,List.mem_append_left _ m,g⟩
  exact ⟨B,List.mem_append_right _ m,g⟩

theorem tile_cases :
    Within tileBank A ↔
      Congruent best2_0.toFinset A ∨ Congruent best3_0.toFinset A ∨
      (Congruent best4_0.toFinset A ∨ Congruent best4_2.toFinset A) ∨
      Within tenBank A ∨ Within dozenBank A := by
  rw [tileBank,within_union,within_union]
  have w : Within [best2_0,best3_0,best4_0,best4_2] A ↔
      Congruent best2_0.toFinset A ∨ Congruent best3_0.toFinset A ∨
      Congruent best4_0.toFinset A ∨ Congruent best4_2.toFinset A := by
    simp only [Within,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left]
  simp only [w,or_assoc]

theorem tile_sized (s : SingleSix) :
    Within tileBank A ↔
      A.card=13 ∧ Congruent best2_0.toFinset A ∨
      A.card=22 ∧ Congruent best3_0.toFinset A ∨
      A.card=31 ∧ (Congruent best4_0.toFinset A ∨ Congruent best4_2.toFinset A) ∨
      A.card=40 ∧ JointOptimal A 5 ∨ A.card=49 ∧ JointOptimal A 6 := by
  rw [tile_cases,tenBank,dozenBank,complete5.2.2.covers,(joint_six_of s).covers]
  refine ⟨?_,Or.imp And.right (Or.imp And.right (Or.imp And.right (Or.imp And.right And.right)))⟩
  rintro (b|b|b|b|b)
  · exact .inl ⟨(same_area b).trans (by decide +kernel),b⟩
  · exact .inr (.inl ⟨(same_area b).trans (by decide +kernel),b⟩)
  · refine .inr (.inr (.inl ⟨?_,b⟩))
    rcases b with h|h <;> exact (same_area h).trans (by decide +kernel)
  · exact .inr (.inr (.inr (.inl ⟨b.1.2.2.2.trans (by rw [formula];decide),b⟩)))
  exact .inr (.inr (.inr (.inr ⟨b.1.2.2.2.trans (by rw [formula];decide),b⟩)))

end Grow

namespace World
variable (D : World) {k : ℕ} {i : D.Area}

theorem card_to_flat (hk : 3≤k) (a : Optimal D.A k)
    (v : (D.clip i).card=13 ∨ (D.clip i).card=22 ∨ (D.clip i).card=31 ∨
      (D.clip i).card=40 ∨ (D.clip i).card=49) : (D.figures i).D=0 := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  have w := (D.clip_card (D.optimal_compact hk a i)).2
  unfold Region.listed at z
  omega

theorem tile_flat (s : SingleSix) (hk : 3≤k) (a : Optimal D.A k)
    (v : Within tileBank (D.clip i)) : (D.figures i).D=0 :=
  D.card_to_flat hk a ((tile_sized s).mp v |>.imp And.left
    (Or.imp And.left (Or.imp And.left (Or.imp And.left And.left))))

end World
end Hex.Honey
