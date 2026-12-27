import JointTree

/-! Linear order of all regions from a prescribed leaf. Every shared
gate leads to one neighbour. Gate colours alternate along the path. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

def forward (b : Bool) (i j : D.Area) :=
  i ≠ j ∧ ∃ t ∈ D.joint i, t ∈ D.joint j ∧ D.hue t.val=b

def Route : Bool → List D.Area → Prop
  | b,i::j::L => D.forward b i j ∧ Route (!b) (j::L)
  | _,_ => True

theorem trace_binary (a : D.Binary) (f : ∀ i, D.DistinctHues i)
    (w : D.LinkedOn S) (m : i ∈ S) (b : Bool)
    (l : ∀ t ∈ D.ties S i, D.hue t.val=b) :
    ∃ L : List D.Area, (i::L).Nodup ∧ (i::L).toFinset=S ∧
      D.Route b (i::L) := by
  induction S using Finset.strongInductionOn generalizing i b with
  | _ S ih =>
    by_cases y : 1<S.card
    · obtain ⟨t,z⟩ := D.ties_nonempty w y m
      obtain ⟨p,j,h,n,q⟩ := D.in_ties.mp z
      have e : D.ties S i={t} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr z)
        intro u v
        exact mem_singleton.mpr (f i _ (D.in_ties.mp v).1 _ p ((l _ v).trans (l _ z).symm))
      have v (u) (g : u ∈ D.ties (S.erase i) j) : D.hue u.val=(!b) := by
        obtain ⟨d,x,r,s,k⟩ := D.in_ties.mp g
        have t₀ : u ≠ t := by
          rintro rfl
          have o := D.at_area.mpr (D.at_joint.mp k).1
          rw [D.neighbours_of a p q n.symm,mem_insert,mem_singleton] at o
          exact s (o.resolve_left (mem_erase.mp r).1)
        have x : D.hue u.val ≠ b := fun c => t₀ (f j _ d _ q (c.trans (l _ z).symm))
        exact (show ∀ a b : Bool, a ≠ b → a=(!b) by decide) _ _ x
      obtain ⟨L,u,r,s⟩ := ih _ (erase_ssubset m) (D.keep_linked w e)
        (mem_erase.mpr ⟨n,h⟩) (!b) v
      refine ⟨j::L,List.nodup_cons.mpr ⟨?_,u⟩,?_,?_⟩
      · rw [← List.mem_toFinset,r]
        exact notMem_erase _ _
      · rw [List.toFinset_cons,r,insert_erase m]
      exact ⟨⟨n.symm,t,p,q,l _ z⟩,s⟩
    have e : {i}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [card_singleton];omega)
    exact ⟨[],by simp,by simpa using e,by simp [Route]⟩

theorem trace_line (a : D.Alternates) (f : ∀ i, D.DistinctHues i)
    (w : D.LinkedOn S) (m : i ∈ S) (b : Bool)
    (l : ∀ t ∈ D.ties S i, D.hue t.val=b) :
    ∃ L : List D.Area, (i::L).Nodup ∧ (i::L).toFinset=S ∧
      D.Route b (i::L) :=
  D.trace_binary a.binary f w m b l

end Hex.Honey.World
