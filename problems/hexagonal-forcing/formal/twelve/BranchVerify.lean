import BranchRank

/-! The ordered codes are read from the actual directed incidences, without assuming the signature of a candidate. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
theorem FrameSix.labels (m : FrameSix r a b h x i y p q) :
    a ∈ D.downstream r ∧ b ∈ D.downstream r ∧ x ∉ D.downstream r ∧
    r ∉ D.downstream r ∧ a ∈ D.sinkSet r ∧ b ∈ D.sinkSet r ∧ x ∈ D.sinkSet r ∧
    r ∉ D.sinkSet r ∧ a≠r ∧ b≠r ∧ x≠r ∧ b≠a ∧ x≠a := by
  have ga : a ∈ D.downstream r := by rw [m.initial];simp
  have gb : b ∈ D.downstream r := by rw [m.initial];simp
  have f := m.root.root_out ga
  have g := m.root.root_out gb
  have u : r ∉ D.sinkSet r := fun v => (D.in_sinkSet.mp v).1 rfl
  have v : x ∉ D.downstream r := m.initial.symm ▸ m.one.fresh
  exact ⟨ga,gb,v,fun z => u (m.root.root_out z),f,g,m.one.tip,u,(D.in_sinkSet.mp f).1,
    (D.in_sinkSet.mp g).1,(D.in_sinkSet.mp m.one.tip).1,m.sep.symm,fun t => v (t.symm ▸ ga)⟩

theorem FrameEight.labels (m : FrameEight r h x i y j z p q) :
    x ∈ D.sinkSet r ∧ y ∈ D.sinkSet r ∧ r ∉ D.sinkSet r ∧ x≠r ∧ y≠r ∧ y≠x := by
  exact ⟨m.one.tip,m.two.tip,fun v => (D.in_sinkSet.mp v).1 rfl,
    (D.in_sinkSet.mp m.one.tip).1,(D.in_sinkSet.mp m.two.tip).1,
    fun e => m.two.fresh (mem_singleton.mpr e)⟩

theorem Formation16.signature {t : Branch16} (b : Formation16 r t) :
    D.rootData r=t.code := by
  cases t
  · obtain ⟨_,_,_,v⟩ := b
    exact v.rank
  case evenSix | chainSix | forkSix | directSix | indirectSix | starSix =>
    obtain ⟨a,c,h,x,i,y,w⟩ := b
    obtain ⟨u,v,d,l,e,f,g,k,z,y',o,m,n⟩ := w.labels
    rw [w.rank]
    simp only [Branch16.code,filter_insert,filter_singleton,List.count_cons,
      List.count_nil,beq_iff_eq,u,v,d,l,e,f,g,k,z,y',o,
      ↓reduceIte,card_singleton,card_empty,insert_empty_eq]
    <;> simp_all
  case chainEight | forkEight | pairEight | starEight =>
    obtain ⟨h,x,i,y,j,z,w⟩ := b
    obtain ⟨f,g,k,l,o,m⟩ := w.labels
    rw [w.rank]
    simp only [Branch16.code,filter_insert,filter_singleton,List.count_cons,
      List.count_nil,beq_iff_eq,f,g,k,l,o,
      ↓reduceIte,card_singleton,card_empty]
    <;> simp_all

end Hex.Honey.World
