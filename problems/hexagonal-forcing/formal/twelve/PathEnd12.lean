import PathPieces

/-! In the other path the exceptional eight-port area is a leaf. One ordinary hub on each side of the three-unit centre fixes the arm orientation. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem path_end12 (a : Optimal D.A 12) (m : D.Tree12 r .end8) :
    ∃ j, Nonempty (D.OffsetPair j true) := by
  obtain ⟨h,l,j,x,u,v,w,f,g⟩ := m.layout
  have s := m.rooted
  have b := s.binary
  have z := D.root_profile (n:=2) (by decide) a m.gap
  change 2*(D.hubSet r).card+(D.zeroPorts r).card=4 ∧
    2*(D.sinkSet r).card=4+(D.zeroPorts r).card ∧ _ at z
  have o : (D.zeroPorts r).card=0 := by rw [← D.downstream_card,w,card_empty]
  have n : l≠h := by
    intro e
    have d : (D.hubSet r).card=2 := by omega
    rw [u,e] at d
    simp at d
  have q : x≠j := by
    intro e
    have d : (D.sinkSet r).card=2 := by omega
    rw [v,e] at d
    simp at d
  have mh : h ∈ D.hubSet r := by rw [u];simp
  have ml : l ∈ D.hubSet r := by rw [u];simp
  have mj : j ∈ D.sinkSet r := by rw [v];simp
  have mx : x ∈ D.sinkSet r := by rw [v];simp
  have p := s.single_parent (h:=l) mx (by
    intro i t
    have k := (s.on_arrow t).1
    rw [u,mem_insert,mem_singleton] at k
    rcases k with k|k|k
    · rw [k,w] at t
      contradiction
    · rw [k,f,mem_insert,mem_singleton] at t
      exact (t.elim q (D.in_sinkSet.mp mx).1).elim
    exact k)
  obtain ⟨t,⟨L⟩,ht,nt⟩ := D.long_choice a s ml g mx p
  have hb := D.in_hubSet.mp mh
  have hh := s.hub hb.1 hb.2
  have d : (D.joint h).card=2 := by
    obtain ⟨r,v⟩ := s.hub_out (by rw [m.size];decide) mh
    rw [← (D.joint_degree h).1,v,r,card_empty]
  have y : (D.joint r).card=1 := (congrArg Prod.snd m.code).symm
  have j₀ := D.in_sinkSet.mp mj
  obtain ⟨u',R,e,i,_,_⟩ := D.far_choice b f j₀.1.symm d y.le
  have q₀ : (D.figures r).q=8 := (congrArg Prod.fst m.code).symm
  have q₁ := (D.one_root (n:=2) (by decide) a m.gap).2.2.2.2.1
  obtain ⟨_,y₀⟩ := D.optimal_eight (by decide) a m.gap q₀ q₁
  refine ⟨j,⟨⟨t,u',L,R,D.arms_distinct b L R ht nt (by rw [e];exact n),
    s.six j₀.1 j₀.2,?_,?_⟩⟩⟩
  · rw [e,i,(D.clip_counts (by decide) a h).2.1 hb.2,y₀.2.2.2,formula]
    decide
  refine ⟨by rw [e];exact hb.2,?_,by rw [i];exact m.gap,by rw [i];exact q₀,by rw [i];exact q₁⟩
  obtain ⟨v,p,l⟩ := D.standard_pair s.sep hh (show u' ∈ D.joint h by rw [← e];exact R.inner)
  have y : R.post ∈ D.joint h := by rw [← e];exact R.edge.joint
  rw [l,mem_insert,mem_singleton] at y
  rw [y.resolve_left R.distinct.symm]
  exact p

end Hex.Honey.World
