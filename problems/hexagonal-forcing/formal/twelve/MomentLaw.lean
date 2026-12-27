import GeneralJoint
import AcrossOrders
import MeanHistogram
import GapGraph

/-! Uniform inverse theorem, sharp multiplicities and exact counting.
The witnesses for failure at seventeen are given by their cells. -/
namespace Hex.Honey
open Finset Grow Charge Radial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {A B : Finset Pt} {k n r : ℕ} {W L : List ℕ}

theorem word_law : CompleteLaw := fun _ => family_of heavy_tables defect_tables single_six

theorem joint_words (h : 7≤k) (a : JointOptimal A k) :
    ∃ W ∈ words ((k-3)/4+1) ((k-3)%4), ∀ D : World, D.A=A →
      ∀ L, D.Reading ((k-3)/4) L ↔ L=W ∨ L=W.reverse :=
  (word_law k h).all_readings a

theorem joint_realization (h : 7≤k) (u : W ∈ words ((k-3)/4+1) ((k-3)%4)) :
    ∃ A, JointOptimal A k ∧ ∀ D : World, D.A=A → D.Reading ((k-3)/4) W :=
  (word_law k h).all_words u

theorem joint_decode (D : World) (h : 7≤k) (a : JointOptimal D.A k) :
    D.Reading ((k-3)/4) W ↔
      W ∈ words ((k-3)/4+1) ((k-3)%4) ∧ frequency D.A=readout k W :=
  (word_law k h).read_iff D a

theorem joint_classify (D E : World) (h : 7≤k)
    (a : JointOptimal D.A k) (b : JointOptimal E.A k)
    (x : D.Reading ((k-3)/4) W) (y : E.Reading ((k-3)/4) L) :
    (frequency D.A=frequency E.A ↔ W=L ∨ W=L.reverse) ∧
    (costSum D.A id=costSum E.A id ↔ parallel ((k-3)/4) W L) :=
  (word_law k h).classify D E a b x y

theorem joint_labels (D E : World) (h : 7≤k)
    (a : JointOptimal D.A k) (b : JointOptimal E.A k) :
    frequency D.A=frequency E.A ↔ ∀ W, D.Reading ((k-3)/4) W ↔ E.Reading ((k-3)/4) W :=
  (word_law k h).class_invariant D E a b

theorem joint_moments (h : 1≤k) (a : JointOptimal A k) (b : JointOptimal B k) :
    (costSum A id=costSum B id ∧
      costSum A (fun j => j*(j-1))=costSum B (fun j => j*(j-1))) ↔ frequency A=frequency B :=
  across_moments word_law T_six h a b

theorem joint_support (h : 7≤k) (a : JointOptimal A k) (j : ℕ) :
    0<frequency A j ↔ k≤j ∧ j≤k+3+5*((k-3)/4) :=
  (word_law k h).support a j

theorem joint_top (h : 7≤k) (a : JointOptimal A k) :
    frequency A (k+3+5*((k-3)/4))=2*4^((k-3)/4) :=
  (word_law k h).top a

theorem joint_enlarge (h : 7≤k) (a : JointOptimal A k) (t : ℕ) :
    ∃ B : Finset Pt, B.card=H k+t ∧ Hexagonal B ∧ HasPerfect B ∧ forcing B=k ∧
      (maxima B).card=(maxima A).card ∧ frequency B=frequency A :=
  higher a h (word_law k h) (J_all (by omega)) t

theorem joint_spectral_range (h : 7≤k) :
    jointSpectra k=↑((words ((k-3)/4+1) ((k-3)%4)).image (readout k)) :=
  (word_law k h).range_eq

theorem T_all (h : 7≤k) : T k=spectraCount ((k-3)/4) ((k-3)%4) :=
  (word_law k h).number

theorem T_formula :
    T 1=1 ∧ T 2=1 ∧ T 3=1 ∧ T 4=2 ∧ T 5=1 ∧ T 6=1 ∧
    ∀ n r : ℕ, 0<n → r≤3 →
      T (4*n+3+r)=((n+r).choose r+fixedWords (n+1) r)/2 := by
  obtain ⟨a,b,c,d,e⟩ := T_initial
  refine ⟨a,b,c,d,e,T_six,?_⟩
  intro n r p q
  rw [T_all (by omega),show (4*n+3+r-3)/4=n by omega,show (4*n+3+r-3)%4=r by omega]
  rfl

theorem T_nine_to_eighteen :
    T 9=2 ∧ T 10=2 ∧ T 11=1 ∧ T 12=2 ∧ T 13=4 ∧ T 14=6 ∧
    T 15=1 ∧ T 16=2 ∧ T 17=6 ∧ T 18=10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [T_all (by decide)] <;> decide +kernel

theorem joint_mean_count (h : 7≤k) :
    (firstSet k).ncard=meanCount ((k-3)/4+1) ((k-3)%4) := (word_law k h).first_number

theorem joint_fibre (D : World) (h : 7≤k) (a : JointOptimal D.A k)
    (x : D.Reading ((k-3)/4) W) :
    (slice k (costSum D.A id)).ncard=2^(asym W-1) := by
  obtain ⟨u,e⟩ := (joint_decode D h a).mp x
  exact (word_law k h).fibre a u e

theorem joint_fibre_values (h : 7≤k) (s : ℕ) :
    (∃ A, JointOptimal A k ∧ (slice k (costSum A id)).ncard=s) ↔
      ∃ d, d≤min ((k-3)%4) (((k-3)/4+1)/2) ∧ s=2^(d-1) :=
  (word_law k h).fibre_values (by omega) s

theorem joint_fibre_max (h : 7≤k) :
    (∀ A, JointOptimal A k → (slice k (costSum A id)).ncard≤breadth ((k-3)/4) ((k-3)%4)) ∧
    ∃ A, JointOptimal A k ∧ (slice k (costSum A id)).ncard=breadth ((k-3)/4) ((k-3)%4) :=
  ⟨fun _ => (word_law k h).fibre_bound,(word_law k h).fibre_attained⟩

theorem mean_fails_iff (h : 1≤k) : meanFails k ↔ 17≤k ∧ 2≤(k-3)%4 :=
  failures word_law T_six h

theorem four_way_iff (h : 1≤k) : fourWay k ↔ 26≤k ∧ (k-3)%4=3 :=
  quadruples word_law T_six h

theorem first_failures :
    (meanFails 17 ∧ ∀ k, 1≤k → meanFails k → 17≤k) ∧
    (fourWay 26 ∧ ∀ k, 1≤k → fourWay k → 26≤k) :=
  ⟨⟨(mean_fails_iff (by decide)).mpr (by decide),fun _ p q => ((mean_fails_iff p).mp q).1⟩,
    ⟨(four_way_iff (by decide)).mpr (by decide),fun _ p q => ((four_way_iff p).mp q).1⟩⟩

theorem joint_pair17 :
    ∃ A B, JointOptimal A 17 ∧ JointOptimal B 17 ∧ A.card=145 ∧ B.card=145 ∧
      costSum A id=443107901440 ∧ costSum B id=443107901440 ∧
      costSum A (fun j => j*(j-1))=10214964592640 ∧
      costSum B (fun j => j*(j-1))=10214964854784 ∧
      frequency A 17=2864256 ∧ frequency B 17=2864384 ∧ ¬ Congruent A B := by
  obtain ⟨A,B,a,b,x,y,c,d,z,w⟩ := pair17
  have j : J 17=18552193024 := by rw [J_all (by decide)];decide +kernel
  exact ⟨A,B,⟨a,c.trans j.symm⟩,⟨b,d.trans j.symm⟩,x,y,z,w⟩

theorem joint_mean_histogram (h : 7≤k) :
    (firstWith k 4).ncard=fourCount ((k-3)/4) ((k-3)%4) ∧
    T k=(firstSet k).ncard+(firstWith k 2).ncard+3*(firstWith k 4).ncard ∧
    (firstSet k).ncard=(firstWith k 1).ncard+(firstWith k 2).ncard+(firstWith k 4).ncard :=
  (word_law k h).histogram

theorem joint_gaps (D E : World) (h : 7≤k) (a : JointOptimal D.A k) (b : JointOptimal E.A k)
    (x : D.Reading ((k-3)/4) W) (y : E.Reading ((k-3)/4) L) :
    moment₁ D.A-moment₁ E.A=
      2^(k-3)*(lowScore ((k-3)/4) (code L)-lowScore ((k-3)/4) (code W)) ∧
    (moment₁ D.A=moment₁ E.A → moment₂ D.A-moment₂ E.A=
      2^(k-3)*(halfScore ((k-3)/4) (code W)-halfScore ((k-3)/4) (code L))) := by
  obtain ⟨u,v⟩ := (joint_decode D h a).mp x
  obtain ⟨p,q⟩ := (joint_decode E h b).mp y
  exact scores a b u p v q (by omega) (by omega)

theorem second_moment_separation (h : 17≤k) (p : 2≤(k-3)%4) :
    IsLeast (spread k) (2^(k-3)*leastGap ((k-3)/4) ((k-3)%4)) :=
  sharp_spread (word_law k (by omega)) (by omega) (by omega) p

theorem minimum_gap_17 : IsLeast (spread 17) 262144 := by
  exact second_moment_separation (k:=17) (by decide) (by decide)

theorem twenty_six_histogram :
    T 26=28 ∧ (firstSet 26).ncard=19 ∧ (firstWith 26 1).ncard=12 ∧
    (firstWith 26 2).ncard=6 ∧ (firstWith 26 4).ncard=1 := by
  obtain ⟨x,y,z⟩ := joint_mean_histogram (k:=26) (by decide)
  have a : T 26=28 := by rw [T_all (by decide)];decide +kernel
  have b : (firstSet 26).ncard=19 := by rw [joint_mean_count (by decide)];decide +kernel
  have e : (firstWith 26 4).ncard=1 := x
  exact ⟨a,b,by omega,by omega,e⟩

end Hex.Honey