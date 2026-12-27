import Alternation
import RegionRows

/-! Connectivity, leaves and separators in the tree of regions.
The statements also apply to a connected subtree of still unprocessed
regions. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {r : D.Area}

noncomputable def ties (S : Finset D.Area) (i : D.Area) :=
  (D.joint i).filter fun t => ∃ j ∈ S, j ≠ i ∧ t ∈ D.joint j

theorem in_ties : t ∈ D.ties S i ↔ t ∈ D.joint i ∧ ∃ j ∈ S, j ≠ i ∧ t ∈ D.joint j :=
  mem_filter

theorem ties_mono (s : S ⊆ T) (i) : D.ties S i ⊆ D.ties T i := by
  intro t m
  obtain ⟨a,j,n,b,c⟩ := D.in_ties.mp m
  exact D.in_ties.mpr ⟨a,j,s n,b,c⟩

theorem ties_all (i : D.Area) : D.ties univ i=D.joint i := by
  refine Subset.antisymm (filter_subset ..) (fun t m => ?_)
  obtain ⟨j,n,d⟩ := D.pair_regions m
  exact D.in_ties.mpr ⟨m,_,mem_univ j,n,d⟩

def LinkedOn (S : Finset D.Area) : Prop :=
  ∀ P : D.Area → Prop, (∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ D.joint i, t ∈ D.joint j → (P i ↔ P j)) →
    ∀ i ∈ S, P i → ∀ j ∈ S, P j

theorem all_linked : D.LinkedOn univ := by
  intro P h i _ y j _
  let Z : D.Area ⊕ D.Gate → Prop := Sum.elim P fun t => ∃ i, t ∈ D.split.neighbors i ∧ P i
  have step (p) (m : p ∈ D.split.incidences) :
      Z ((Partition.bip D.Area D.Gate).left p) ↔ Z ((Partition.bip D.Area D.Gate).right p) := by
    have t := (D.split.at_i ..).mpr ((D.split.inc _).mp m)
    change P p.1 ↔ ∃ i, p.2 ∈ D.split.neighbors i ∧ P i
    refine ⟨fun a => ⟨_,t,a⟩,?_⟩
    rintro ⟨x,l,v⟩
    by_cases n : p.1=x
    · exact n.symm ▸ v
    have q : 2 ≤ D.numRegion p.2 := by
      rw [← D.area_card]
      exact one_lt_card.mpr ⟨_,D.at_area.mpr t,_,D.at_area.mpr l,n⟩
    exact (h _ (mem_univ _) _ (mem_univ _) _ (D.at_joint.mpr ⟨t,q⟩)
      (D.at_joint.mpr ⟨l,q⟩)).mpr v
  exact D.split.connected.conn Z step (.inl i) (mem_univ _) y (.inl j) (mem_univ _)

theorem ties_nonempty (a : D.LinkedOn S) (w : 1<S.card) (m : i ∈ S) :
    (D.ties S i).Nonempty := by
  obtain ⟨j,b,n⟩ := exists_mem_ne w i
  by_contra r
  apply n
  apply a (· = i) _ i m rfl j b
  intro x p y q t u v
  constructor
  · rintro rfl
    exact by_contra fun d => r ⟨_,D.in_ties.mpr ⟨u,y,q,d,v⟩⟩
  rintro rfl
  exact by_contra fun d => r ⟨_,D.in_ties.mpr ⟨v,x,p,d,u⟩⟩

theorem keep_linked (a : D.LinkedOn S) (w : D.ties S i={t}) :
    D.LinkedOn (S.erase i) := by
  have e : t ∈ D.ties S i := w.symm ▸ mem_singleton_self _
  obtain ⟨_,x,h,n,d⟩ := D.in_ties.mp e
  intro P f j m y k l
  let Q := fun u => if u=i then P x else P u
  have g {u} (m : u ∈ S.erase i) : Q u ↔ P u := by simp [Q,(mem_erase.mp m).1]
  have b (u) (p : u ∈ S) (r : u ≠ i) (v) (z : v ∈ D.joint i) (o : v ∈ D.joint u) :
      Q i ↔ Q u := by
    have eq : v=t := mem_singleton.mp (w ▸ D.in_ties.mpr ⟨z,u,p,r,o⟩)
    subst v
    simpa [Q,r] using f x (mem_erase.mpr ⟨n,h⟩) u (mem_erase.mpr ⟨r,p⟩) _ d o
  apply (g l).mp
  refine a Q ?_ j (mem_erase.mp m).2 ((g m).mpr y) k (mem_erase.mp l).2
  intro u p v q z r o
  by_cases s : u=i
  · subst u
    by_cases t : v=i
    · rw [t]
    exact b _ q t _ r o
  by_cases t : v=i
  · subst v
    exact (b _ p s _ o r).symm
  exact (g (mem_erase.mpr ⟨s,p⟩)).trans ((f u (mem_erase.mpr ⟨s,p⟩)
    v (mem_erase.mpr ⟨t,q⟩) z r o).trans (g (mem_erase.mpr ⟨t,q⟩)).symm)

theorem shared_label {b : D.Block} (x : b ∈ D.sites i) (y : b ∈ D.sites j) (d : j ≠ i) :
    ∃ t ∈ D.joint i, t ∈ D.joint j ∧ b=t.val := by
  have w : b ∈ D.tops := by
    by_contra n
    exact d (D.middle_unique (D.atMiddle.mpr ⟨x,n⟩) j y)
  let t : D.Gate := ⟨b,w⟩
  exact ⟨t,(D.near_shared x).mpr fun h => d (h _ y),
    (D.near_shared y).mpr fun h => d (h _ x).symm,rfl⟩

theorem leaf_scope (w : D.ties S i={t}) :
    D.sites i ∩ D.scope (S.erase i)={t.val} := by
  apply Subset.antisymm
  · intro b m
    obtain ⟨l,r⟩ := mem_inter.mp m
    obtain ⟨j,y,x⟩ := D.in_scope.mp r
    obtain ⟨d,n⟩ := mem_erase.mp y
    obtain ⟨u,s,g,rfl⟩ := D.shared_label l x d
    have h : u=t := mem_singleton.mp (w ▸ D.in_ties.mpr ⟨s,j,n,d,g⟩)
    simp [h]
  obtain ⟨s,j,n,d,g⟩ := D.in_ties.mp (w.symm ▸ mem_singleton_self t)
  exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(D.near ..).mpr (D.at_joint.mp s).1,
    D.in_scope.mpr ⟨_,mem_erase.mpr ⟨d,n⟩,(D.near ..).mpr (D.at_joint.mp g).1⟩⟩)

end Hex.Honey.World
