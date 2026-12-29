import WindowExit
import SinkBound

/-! Three separated boundary pairs force three distinct shared gates. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {S T U X Y Z : Finset Pt}
theorem any_side_exit (hk : 3≤k) (a : Optimal D.A k) (e : D.A=D.clip i ∪ X ∪ Y)
    (f : Apart (D.clip i \ S) X) (h : Apart X Y)
    (c : Disjoint (D.clip i) X) (l : 0<X.card) (q₀ : X.card≤44) (b : D.A.card=101) :
    ∃ t ∈ D.joint i, ∃ x ∈ S, x ∈ (D.sector i).sight t := by
  have s : X ⊆ D.A := by rw [e];exact subset_union_right.trans subset_union_left
  obtain ⟨p,v,w,q,m,d⟩ := Grow.frontier_cell (card_pos.mp (by omega : 0<X.card))
    D.flat.linked s (by omega)
  have z : p ∈ D.clip i := by
    rcases mem_union.mp (show p ∈ D.clip i ∪ X ∪ Y by rwa [← e]) with g|g
    · exact (mem_union.mp g).resolve_right w
    exact (h q m p g (.inr d)).elim
  obtain ⟨t,u,o⟩ := D.clip_exit hk a z (s m) (disjoint_right.mp c m) d.symm
  exact ⟨t,u,p,Classical.byContradiction (fun n => f _ (mem_sdiff.mpr ⟨z,n⟩) _ m (.inr d.symm)),o⟩


def Draws (i : D.Area) (S : Finset Pt) (s : D.Gate) :=
  s ∈ D.joint i ∧ ∃ p ∈ S, p ∈ (D.sector i).sight s

theorem draws_ne (a : Optimal D.A 12) (z : Apart S T)
    (h : D.Draws i S t) (f : D.Draws i T u) : t≠u := by
  obtain ⟨m,p,y,u₀⟩ := h
  obtain ⟨_,q,w,v₀⟩ := f
  rintro rfl
  obtain ⟨x,a₁,a₂⟩ := (D.sector i).chosen (D.at_joint.mp m).1
  obtain ⟨j,eq,_⟩ := (D.sector i).sight_dir (D.optimal_compact (by decide) a i) a₁ a₂
  rw [eq,mem_insert,mem_singleton] at u₀ v₀
  apply z p y q w
  rcases u₀ with rfl|rfl <;> rcases v₀ with rfl|rfl
  · exact .inl rfl
  · exact .inr (next_adj x j)
  · exact .inr (next_adj x j).symm
  exact .inl rfl


theorem fork_exits (a : Optimal D.A 12) (e : D.A=D.clip i ∪ X ∪ Y ∪ Z)
    (r : (D.clip i).card=22)
    (f : Apart (D.clip i \ S) X) (g : Apart (D.clip i \ T) Y) (h : Apart (D.clip i \ U) Z)
    (l : Apart X Y) (m : Apart X Z) (n : Apart Y Z)
    (x : Apart S T) (y : Apart S U) (z : Apart T U)
    (c : Disjoint (D.clip i) X) (d : Disjoint (D.clip i) Y) (j₀ : Disjoint (D.clip i) Z)
    (i₁ : X.card=35) (i₂ : Y.card=22) (i₃ : Z.card=22) : D.Tree12 i .fork6 := by
  have b : D.A.card=101 := a.2.2.2.trans (by rw [formula];decide)
  have e₁ : D.A=D.clip i ∪ X ∪ (Y ∪ Z) := by rw [e,union_assoc]
  have e₂ : D.A=D.clip i ∪ Y ∪ (X ∪ Z) := by rw [e];ac_rfl
  have e₃ : D.A=D.clip i ∪ Z ∪ (X ∪ Y) := by rw [e];ac_rfl
  obtain ⟨s,t⟩ := D.any_side_exit (by decide) a e₁ f (l.add m) c (by omega) (by omega) b
  obtain ⟨u,v⟩ := D.any_side_exit (by decide) a e₂ g (l.symm.add n) d (by omega) (by omega) b
  obtain ⟨p,q⟩ := D.any_side_exit (by decide) a e₃ h (m.symm.add n.symm) j₀ (by omega) (by omega) b
  have k : ({s,u,p} : Finset D.Gate) ⊆ D.joint i :=
    insert_subset_iff.mpr ⟨t.1,insert_subset_iff.mpr ⟨v.1,singleton_subset_iff.mpr q.1⟩⟩
  have t₀ := D.draws_ne (i:=i) a x t v
  have t₁ := D.draws_ne (i:=i) a y t q
  have t₂ := D.draws_ne (i:=i) a z v q
  apply D.fork_of_degree a r
  simpa [card_insert_of_notMem,t₀,t₁,t₂] using card_le_card k

end Hex.Honey.World
