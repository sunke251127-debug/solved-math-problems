import OrbitMeans
import WordRead
import WordBuild
import JointLawAll
import SpectrumNumber

/-! A two-way bridge between geometric readings and all weak
compositions. Separating the bridge from the counting arguments
also allows their use without the large extremal certificates. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

structure Family (k n r : ℕ) : Prop where
  small : r≤3
  charts : ∀ D : World, JointOptimal D.A k → ∃ W, D.Reading n W
  decode : ∀ D : World, JointOptimal D.A k → ∀ W, D.Reading n W →
    W ∈ words (n+1) r ∧ frequency D.A=readout k W
  realize : ∀ W ∈ words (n+1) r, ∃ A, JointOptimal A k ∧ frequency A=readout k W

theorem family_of (C : World.HeavyTables) (F : World.DefectTables) (s : SingleSix)
    (h : 7≤k) : Family k ((k-3)/4) ((k-3)%4) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro D a
    exact D.has_reading h a.1 ((D.joint_sites_of C F h a.1).mp a)
  · intro D a W w
    exact ⟨words_iff.mpr (w.exact (by omega) a.1),
      D.reading_law s h a.1 ((D.joint_sites_of C F h a.1).mp a) w⟩
  intro W b
  obtain ⟨x,y⟩ := words_iff.mp b
  obtain ⟨A,a,j,e⟩ := word_example x (by omega) (by omega : k=3+4*((k-3)/4)+W.sum)
  exact ⟨A,⟨a,by rw [J_large_of C F h,j,y]⟩,e⟩

namespace Family
variable (g : Family k n r)
include g

theorem member (a : JointOptimal A k) :
    ∃ W ∈ words (n+1) r, frequency A=readout k W := by
  obtain ⟨M,p⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  obtain ⟨W,t⟩ := g.charts D a
  exact ⟨W,g.decode D a W t⟩

theorem range_eq : jointSpectra k=↑((words (n+1) r).image (readout k)) := by
  ext f
  rw [Finset.mem_coe,mem_image]
  constructor
  · rintro ⟨A,w,rfl⟩
    obtain ⟨W,u,e⟩ := g.member w
    exact ⟨W,u,e.symm⟩
  rintro ⟨W,u,rfl⟩
  exact g.realize W u

theorem number : T k=spectraCount n r := by
  rw [T,g.range_eq,Set.ncard_coe_finset,spectrum_count n k g.small]

theorem support (a : JointOptimal A k) (j : ℕ) :
    0<frequency A j ↔ k≤j ∧ j≤k+3+5*n := by
  obtain ⟨W,u,e⟩ := g.member a
  rw [e,word_support (words_iff.mp u).1,add_assoc k]

theorem top (a : JointOptimal A k) : frequency A (k+3+5*n)=2*4^n := by
  obtain ⟨W,u,e⟩ := g.member a
  rw [e,add_assoc k,word_top (words_iff.mp u).1]

theorem classify (D E : World) (a : JointOptimal D.A k) (b : JointOptimal E.A k)
    (x : D.Reading n W) (y : E.Reading n L) :
    (frequency D.A=frequency E.A ↔ W=L ∨ W=L.reverse) ∧
    (costSum D.A id=costSum E.A id ↔ parallel n W L) := by
  obtain ⟨p,e⟩ := g.decode D a W x
  obtain ⟨q,f⟩ := g.decode E b L y
  obtain ⟨v,w⟩ := words_iff.mp p
  obtain ⟨z,t⟩ := words_iff.mp q
  have h := w.le.trans g.small
  exact ⟨by rw [e,f,spectrum_iff k v z h (w.trans t.symm)],
    first_compare D E v z h (w.trans t.symm) e f⟩

theorem moments (a : JointOptimal A k) (b : JointOptimal B k) :
    sameMoments A B ↔ frequency A=frequency B := by
  obtain ⟨M,p⟩ := a.1.2.1
  obtain ⟨N,q⟩ := b.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,q⟩
  obtain ⟨W,u,e⟩ := g.member a
  obtain ⟨L,v,f⟩ := g.member b
  obtain ⟨x,y⟩ := words_iff.mp u
  obtain ⟨z,t⟩ := words_iff.mp v
  exact both_compare D E x z (y.le.trans g.small) (y.trans t.symm) e f

end Family
end Hex.Honey.Radial