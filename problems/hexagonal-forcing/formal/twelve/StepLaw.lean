import BottomLaw
import StepRead

/-! Exact distance, all closest pairs and recovery from an approximate count. -/
namespace Hex.Honey
open Finset Charge Radial Low
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {k z : ℕ} {A B : Finset Pt} {W L : List ℕ}

theorem joint_gap_empty (p : 1≤k) :
    bottomSteps k=∅ ↔ k=1 ∨ k=2 ∨ k=3 ∨ k=5 ∨ k=6 ∨ k=8 ∨ (7≤k ∧ k%4=3) :=
  (steps_iff word_law T_six p).trans (step_zero p)

theorem joint_gap (p : 1≤k) (s : smallestStep k≠0) :
    IsLeast (bottomSteps k) (smallestStep k) :=
  (least_step word_law p s).1

theorem joint_gap_number (p : 1≤k) :
    (bottomPairs k (smallestStep k)).ncard=closestCount k :=
  closest_total word_law T_six p

theorem joint_gap_classification (h : 15≤k) (r : 1≤(k-3)%4) :
    bottomPairs k (smallestStep k)=shortest k ((k-3)/4) ((k-3)%4) := by
  rw [smallestStep,if_pos h]
  exact (word_law k (by omega)).shortest_eq (by omega) r

theorem joint_closest (h : 15≤k) (r : 1≤(k-3)%4)
    (a : JointOptimal A k) (b : JointOptimal B k) :
    apart (frequency A k) (frequency B k)=smallestStep k ↔
    Winners ((k-3)/4) ((k-3)%4) (readout k) (frequency A) (frequency B) := by
  have w := word_law k (by omega)
  obtain ⟨W,x,e⟩ := w.member a
  obtain ⟨L,y,f⟩ := w.member b
  obtain ⟨l,s⟩ := words_iff.mp x
  obtain ⟨t,v⟩ := words_iff.mp y
  rw [e,f,smallestStep,if_pos h]
  refine ⟨fun p => ?_,win_dist (by omega)⟩
  have z : readout k W≠readout k L := by
    have d := step_pos ((k-3)/4) r w.small
    rw [← p,apart_pos] at d
    exact fun g => d (congrFun g k)
  exact (distance_words (by omega) r w.small l t s v z).2.mp p

theorem joint_robust (p : 1≤k) (b : ℕ) :
    Radial.Stable k b ↔ smallestStep k=0 ∨ 2*b<smallestStep k :=
  robust word_law T_six p b

theorem joint_approximate (D : World) (p : 7≤k) (a : JointOptimal D.A k) (b : ℕ)
    (s : smallestStep k=0 ∨ 2*b<smallestStep k) (w : apart z (frequency D.A k)≤b) :
    W ∈ guessWithin k b z ↔ D.Reading ((k-3)/4) W := by
  rw [recover_near word_law T_six p a b s w]
  exact joint_bottom_decode D p a

theorem gap17_sharp :
    IsLeast (bottomSteps 17) 128 ∧ Radial.Stable 17 63 ∧ ¬Radial.Stable 17 64 := by
  refine ⟨joint_gap (k:=17) (by decide) (by decide),?_,?_⟩ <;>
    rw [joint_robust (by decide)] <;> decide +kernel

theorem closest18 :
    bottomPairs 18 384={(5883008,5883392),(5899136,5899520)} := by
  have v := joint_gap_classification (k:=18) (by decide) (by decide)
  change bottomPairs 18 384=shortest 18 3 3 at v
  rw [v,both_odd (by decide)]
  have e : edgeView 18 3 2=(5899136,5899520) := by
    simp only [edgeView,viewed,word_bottom]
    decide +kernel
  have r : rearView 18 3=(5883008,5883392) := by
    simp only [rearView,viewed,word_bottom]
    decide +kernel
  rw [e,r,Set.pair_comm]

end Hex.Honey
