import HarborBanks

/-! Deleting all windows separates the two remaining sets completely. Their component statistics add, even when deletion removes an entire bank. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

noncomputable def remain (A X : Finset Pt) (o : Pt) :=
  A.filter fun x => x ∉ X ∧ ∀ U ∈ away A o, x ∉ U

theorem Good.rest (a : Good A) (h : X ∈ windows A) (e : o ∈ X) :
    ground A=remain A X o := by
  ext x
  simp only [ground,remain,mem_filter,← win]
  apply and_congr_right
  intro _
  constructor
  · exact fun u => ⟨fun m => u ⟨X,m,h⟩,fun U v m => u ⟨U,m,(mem_filter.mp v).1⟩⟩
  rintro ⟨r,t⟩ ⟨Y,w,s⟩
  by_cases b : o ∈ Y
  · exact r ((a.unique s h b e) ▸ w)
  exact t _ (mem_filter.mpr ⟨s,b⟩) w

theorem Dock.remain (b : Dock A B o) (a : Good (A ∪ B)) (e : o ∈ X) (m : x ∈ A) :
    x ∈ Harbors.remain (A ∪ B) X o ↔ x ∈ Harbors.remain A X o := by
  rw [Harbors.remain,Harbors.remain,mem_filter,mem_filter]
  constructor
  · exact fun h => ⟨m,h.2.1,fun U f => h.2.2 U (b.up f)⟩
  rintro ⟨_,n,t⟩
  refine ⟨mem_union_left _ m,n,?_⟩
  rw [(b.split a).1]
  intro U g f
  rcases mem_union.mp g with j|j
  · exact t U j f
  exact n ((b.overlap x m (inside (mem_filter.mp j).1 f)).symm ▸ e)

def Apart (A B : Finset Pt) := Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬Adj x y

theorem Dock.rest (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ windows (A ∪ B)) (e : o ∈ X) :
    ground (A ∪ B)=Harbors.remain A X o ∪ Harbors.remain B X o ∧
      Apart (Harbors.remain A X o) (Harbors.remain B X o) := by
  constructor
  · rw [a.rest h e]
    ext x
    have v := b.swap.remain (x:=x) (by rwa [union_comm]) e
    rw [union_comm B] at v
    rw [mem_union]
    constructor
    · intro w
      rcases mem_union.mp (mem_filter.mp w).1 with m|m
      · exact .inl ((b.remain a e m).mp w)
      exact .inr ((v m).mp w)
    exact fun w => w.elim (fun t => (b.remain a e (mem_filter.mp t).1).mpr t)
      (fun t => (v (mem_filter.mp t).1).mpr t)
  constructor
  · refine disjoint_left.mpr ?_
    intro x m n
    obtain ⟨u,k,_⟩ := mem_filter.mp m
    exact k ((b.overlap x u (mem_filter.mp n).1).symm ▸ e)
  intro x m y n d
  obtain ⟨u,k,_⟩ := mem_filter.mp m
  obtain ⟨v,g,_⟩ := mem_filter.mp n
  rcases b.edge x u y v d with z|z
  · exact k (z.symm ▸ e)
  exact g (z.symm ▸ e)

theorem same_remain (h : X ∩ A=Y) (o : Pt) : remain A X o=remain A Y o := by
  subst Y
  ext x
  simp only [remain,mem_filter,mem_inter]
  exact and_congr_right (fun m => by simp only [m,and_true])

end Harbors

end Hex.Honey
