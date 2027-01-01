import GroveLines

/-! The two peaks divisible by 35 are incident to the center. The two remaining contacts have the entire residual width and zero. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
def middle (a b c : ℕ) : Multiset ℕ := a ::ₘ b ::ₘ c ::ₘ 0 ::ₘ 0

theorem Core.axial (p : Core D r k) (v : t ∈ D.forks 3)
    (m : x ∈ D.widths t) (o : x%35=0) :
    D.breadth t r=x := by
  have q := D.at_area.mpr (D.at_joint.mp (D.root_near p.lo p.opt p.four.pos v)).1
  obtain ⟨i,j,g,y,z⟩ := D.fork_form p.lo p.opt p.data.1 v q
  rw [g] at m
  change x ∈ D.breadth t r ::ₘ i ::ₘ j ::ₘ 0 at m
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at m
  omega

theorem Core.central_gate (p : Core D r k) (m : x ∈ D.peaks) (o : x%35=0) :
    ∃ t ∈ D.forks 3, D.breadth t r=x := by
  obtain ⟨t,u,n,v⟩ := card_eq_two.mp p.four.rank
  rw [peaks,v,sum_pair n] at m
  rcases Multiset.mem_add.mp m with l|l
  · have e : t ∈ D.forks 3 := by rw [v];simp
    exact ⟨t,e,p.axial e l o⟩
  have e : u ∈ D.forks 3 := by rw [v];simp
  exact ⟨u,e,p.axial e l o⟩

theorem Core.center_pair (p : Core D r k) (u : t ∈ D.forks 3)
    (v : s ∈ D.forks 3) (m : t≠s) (e : D.A.card=D.breadth t r+D.breadth s r+c+14) :
    line D r=middle (D.breadth t r) (D.breadth s r) c := by
  have n : D.forks 3={t,s} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr v))
    rw [p.four.rank]
    simp [m]
  have f := (D.at_joint.mp (D.root_near p.lo p.opt p.four.pos u)).1
  have g := (D.at_joint.mp (D.root_near p.lo p.opt p.four.pos v)).1
  have sg : s ∈ (D.split.neighbors r).erase t := mem_erase.mpr ⟨m.symm,g⟩
  have l : (D.split.neighbors r).card=4 := p.four.size
  obtain ⟨a,b,d,w⟩ := card_eq_two.mp
    (show (((D.split.neighbors r).erase t).erase s).card=2 by
      rw [card_erase_of_mem sg,card_erase_of_mem f,l])
  have facts (x) (h : x ∈ ({a,b} : Finset D.Gate)) :
      x≠s ∧ x≠t ∧ x ∈ D.split.neighbors r := by
    rw [← w,mem_erase,mem_erase] at h
    exact h
  obtain ⟨as_,at_,aj⟩ := facts a (by simp)
  obtain ⟨bs,bt,bj⟩ := facts b (by simp)
  have free : D.breadth a r=0 ∨ D.breadth b r=0 := by
    by_contra! z
    exact d (D.spare_unique p.lo p.opt p.four n m (D.positive_joint p.lo p.opt aj z.1)
      (D.positive_joint p.lo p.opt bj z.2) at_ as_ bt bs)
  have y := D.breadth_row p.lo p.opt f
  rw [← add_sum_erase _ _ f,← add_sum_erase _ _ sg,w,sum_pair d,p.data.2.2.1] at y
  change portsAt D r (D.split.neighbors r)=_
  rw [ports_take f,ports_take sg,w,portsAt,
    insert_val_of_notMem (show a ∉ ({b} : Finset D.Gate) by simp [d]),singleton_val,
    Multiset.map_cons,Multiset.map_singleton,middle]
  rw [show ({D.breadth b r} : Multiset ℕ)=D.breadth b r ::ₘ 0 by rfl]
  rcases free with z|z
  · rw [z,show D.breadth b r=c by omega,Multiset.cons_swap (0:ℕ) c (0:Multiset ℕ)]
  rw [z,show D.breadth a r=c by omega]

theorem Core.center_rail (p : Core D r k)
    (f : Rail D.A.card a b D.observed D.peaks Z) (e : a+b+c+14=D.A.card) :
    line D r=middle a b c := by
  have bmem : b ∈ D.peaks := by
    rw [f.restore]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem f.live)
  obtain ⟨t,m,h⟩ := p.central_gate (show a ∈ D.peaks by rw [f.restore];simp) f.grid
  obtain ⟨s,w,g⟩ := p.central_gate bmem f.mark
  have z := f.lt
  rw [← h,← g]
  exact p.center_pair m w (fun q => by subst s;omega) (by omega)

end Forests
end Hex.Honey
