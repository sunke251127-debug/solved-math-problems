import PathPieces

/-! In a path with an exceptional six-port tile the two sources share exactly the centre. Both private neighbours are leaves. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem path_six12 (a : Optimal D.A 12) (m : D.Tree12 r .path6) :
    ∃ j, Nonempty (D.OffsetPair j false) := by
  obtain ⟨h,j,x,y,u,v,w,f⟩ := m.layout
  have s := m.rooted
  have b := s.binary
  have l : (D.sinkSet r).card=3 := by
    have z := D.root_profile (n:=2) (by decide) a m.gap
    change 2*(D.hubSet r).card+(D.zeroPorts r).card=4 ∧
      2*(D.sinkSet r).card=4+(D.zeroPorts r).card ∧ _ at z
    rw [u,card_singleton] at z
    omega
  obtain ⟨n,q,d⟩ := D.triple_ne (i:=j) (j:=x) (h:=y) (by rwa [← v])
  have mh : h ∈ D.hubSet r := by rw [u];simp
  have mj : j ∈ D.sinkSet r := by rw [v];simp
  have mx : x ∈ D.sinkSet r := by rw [v];simp
  have my : y ∈ D.sinkSet r := by rw [v];simp
  have p := s.single_parent (h:=h) my (by
    intro i t
    have g := (s.on_arrow t).1
    rw [u,mem_singleton] at g
    exact g.resolve_left (by rintro rfl;rw [w,mem_insert,mem_singleton] at t;exact t.elim q d.symm))
  have o := s.single_parent (h:=r) mx (by
    intro i t
    have g := (s.on_arrow t).1
    rw [u,mem_singleton] at g
    exact g.resolve_right (by intro e;rw [e,f,mem_insert,mem_singleton] at t;tauto))
  obtain ⟨t,⟨L⟩,ht,nt⟩ := D.long_choice a s mh f my p
  have k : (D.joint r).card=2 := (congrArg Prod.snd m.code).symm
  obtain ⟨z,R,e,g,c₁,c₂⟩ := D.far_choice b w n k o
  have q₀ : (D.figures r).q=6 := (congrArg Prod.fst m.code).symm
  have q₁ := (D.one_root (n:=2) (by decide) a m.gap).2.2.2.2.1
  have j₀ := D.in_sinkSet.mp mj
  have x₀ := D.in_sinkSet.mp mx
  have x₁ := s.six x₀.1 x₀.2
  refine ⟨j,⟨⟨t,z,L,R,D.arms_distinct b L R ht nt (by rw [e];exact (D.in_hubSet.mp mh).1),
    s.six j₀.1 j₀.2,?_,?_⟩⟩⟩
  · rw [e,g,(D.clip_counts (by decide) a r).2.2.2 q₀,
      (D.clip_counts (by decide) a x).2.2.2 x₁.1]
  refine ⟨?_,by rw [e];exact q₀,by rw [e];exact q₁,c₁,c₂,by rw [g];exact x₁⟩
  rw [e]
  have z := m.gap
  unfold gap at z
  omega

end Hex.Honey.World
