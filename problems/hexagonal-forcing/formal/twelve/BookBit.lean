import BookKey

/-! The extra bit tests for an ordinary six-port leaf adjacent to a zero-defect four-port region. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

variable {L : Ledger} {s : Strip}

theorem locate (e : stripKey s=record P t) (p : Entry) (m : p ∈ s) :
    ∃ i ∈ D.adjacentAreas t, P.idx i=p.1 := by
  have k : p ∈ record P t := e ▸ (show p ∈ stripKey s from Multiset.mem_coe.mpr m)
  obtain ⟨i,w,rfl⟩ := (record_mem P).mp k
  exact ⟨i,w,rfl⟩

theorem flag_read (a : Optimal D.A 10) (b : stack L=actualBook P) :
    flag w L=true ↔ HasLeaf D := by
  simp only [flag,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,m,⟨x,u,h⟩,y,v,r,d⟩
    obtain ⟨t,z,e⟩ := from_strip P b m
    obtain ⟨i,p,f⟩ := locate P e x u
    obtain ⟨j,q,g⟩ := locate P e y v
    rw [← f,P.cell] at h
    rw [← g,P.cell] at r
    rw [← g,degree_read P a b] at d
    have w := (mem_both a).mp z
    exact ⟨i,j,⟨by rintro rfl;omega,t,D.at_joint.mpr ⟨D.at_area.mp p,w⟩,
      D.at_joint.mpr ⟨D.at_area.mp q,w⟩⟩,h,r,d⟩
  rintro ⟨i,j,⟨_,t,p,q⟩,h,x,d⟩
  obtain ⟨s,m,e⟩ := from_gate P b ((mem_both a).mpr (D.at_joint.mp p).2)
  obtain ⟨u,v,f⟩ := List.mem_map.mp ((hit_iff P e i).mpr (touches p))
  obtain ⟨y,z,g⟩ := List.mem_map.mp ((hit_iff P e j).mpr (touches q))
  exact ⟨s,m,⟨u,v,by rw [f,P.cell,h]⟩,y,z,by rw [g,P.cell,x],by rw [g,degree_read P a b,d]⟩

theorem key_read {x : Frame} (a : Optimal D.A 10) (r : Realizes D x) :
    key x=intrinsic D := by
  obtain ⟨Q,e⟩ := r
  apply Prod.ext
  · exact (profiles_read Q a e).symm
  apply Bool.eq_iff_iff.mpr
  change flag _ _=true ↔ decide (HasLeaf D)=true
  rw [flag_read Q a e,decide_eq_true_iff]

end Hex.Honey.Books
