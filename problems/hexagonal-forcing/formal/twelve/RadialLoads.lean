import RadialScale

/-! Track the membership of every previously marked cell through a gluing. Only the total remaining load is visible from the new piece. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M : Loads}

def OnBoard (A : Finset Pt) (M : Loads) := ∀ r ∈ M, r.1 ∈ A
def loadSize (M : Loads) := (M.map Prod.snd).sum

theorem equal_charge (h : OnBoard A M) (e : ∀ r ∈ A, r ∈ U ↔ r ∈ X) :
    charge U M=charge X M := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    rcases b with ⟨p,n⟩
    have g : p ∈ A := h _ List.mem_cons_self
    simp only [charge,e _ g,ih (fun r m => h r (List.mem_cons_of_mem _ m))]

theorem outside_charge (h : OnBoard B M) (e : ∀ r ∈ B, r ∈ U ↔ o ∈ X) :
    charge U M=if o ∈ X then loadSize M else 0 := by
  induction M with
  | nil => simp [charge,loadSize]
  | cons b M ih =>
    rcases b with ⟨p,n⟩
    have g : p ∈ B := h _ List.mem_cons_self
    simp only [charge,e _ g,ih (fun r m => h r (List.mem_cons_of_mem _ m))]
    split <;> simp [loadSize]

theorem closure_members (c : Dock A B o) (i : x ∈ A) (j : x≠p) (b : p ∈ A) :
    (∀ v ∈ A, v ∈ component ((A ∪ B).erase p) x ↔ v ∈ component (A.erase p) x) ∧
    (∀ v ∈ B, v ∈ component ((A ∪ B).erase p) x ↔ o ∈ component (A.erase p) x) := by
  by_cases t : o ∈ component (A.erase p) x
  · rw [c.take i j b t]
    constructor
    · intro v a
      rw [mem_union]
      exact ⟨fun r => r.elim id (fun r => (c.overlap _ a r).symm ▸ t),Or.inl⟩
    exact fun _ h => ⟨fun _ => t,fun _ => mem_union_right _ h⟩
  rw [c.stay i j t]
  refine ⟨fun _ _ => Iff.rfl,fun v h => ⟨?_,fun r => (t r).elim⟩⟩
  intro a
  have s := (flooded (mem_erase.mpr ⟨j,i⟩)).2.1 a
  exact c.overlap _ (mem_erase.mp s).2 h ▸ a

theorem basin_members (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ away A o)
    (i : p ∈ spots A X) :
    (∀ v ∈ A, v ∈ basin (A ∪ B) X p ↔ v ∈ basin A X p) ∧
    (∀ v ∈ B, v ∈ basin (A ∪ B) X p ↔ o ∈ basin A X p) := by
  have u := (mem_filter.mp (b.up h)).1
  obtain ⟨⟨x,m⟩,g⟩ := a.connected u
  obtain ⟨s,e⟩ := mem_filter.mp h
  have t := inside s
  obtain ⟨v,k⟩ := mem_inter.mp i
  have j := (in_halo.mp k).2
  rw [a.basin u (by rwa [b.close t e]) m,connected_basin t m g j]
  exact closure_members b (t m) (fun r => j (r ▸ m)) v

theorem panel_congr {C : Finset Pt} {N : Loads} (s : spots A X=spots C X)
    (e : ∀ p ∈ spots C X,
      (basin A X p).card+charge (basin A X p) M =
      (basin C X p).card+charge (basin C X p) N) : panel A X M=panel C X N := by
  apply Multiset.ext.mpr
  intro i
  rw [panel,panel,s,count_map,count_map]
  exact sum_congr rfl fun _ j => by rw [e _ j]

theorem same_bank (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ away A o)
    (s : OnBoard A M) : panel (A ∪ B) X M=panel A X ((o,B.card-1)::M) := by
  obtain ⟨v,r⟩ := mem_filter.mp h
  apply panel_congr (b.close (inside v) r)
  intro p i
  rw [b.adjust a h i,equal_charge s (basin_members b a h i).1,charge,add_assoc]

theorem other_bank (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ away A o)
    (s : OnBoard B M) :
    panel (A ∪ B) X M=panel A X [(o,B.card-1+loadSize M)] := by
  obtain ⟨v,r⟩ := mem_filter.mp h
  apply panel_congr (b.close (inside v) r)
  intro p i
  rw [b.adjust a h i,outside_charge s (basin_members b a h i).2,charge,charge]
  split <;> omega

noncomputable def bank (A : Finset Pt) (o : Pt) (M : Loads) (t : Gauge) :=
  ∑ X ∈ away A o, t (panel A X M)

theorem both_banks (b : Dock A B o) (a : Good (A ∪ B)) (s : OnBoard A M) (t : Gauge) :
    bank (A ∪ B) o M t =
      bank A o ((o,B.card-1)::M) t+bank B o [(o,A.card-1+loadSize M)] t := by
  obtain ⟨e,d⟩ := b.split a
  unfold bank
  rw [e,sum_union d]
  congr 1
  · exact sum_congr rfl fun _ i => by rw [same_bank b a i s]
  rw [union_comm] at a ⊢
  exact sum_congr rfl fun _ i => by rw [other_bank b.swap a i s]

end Radial
end Hex.Honey
