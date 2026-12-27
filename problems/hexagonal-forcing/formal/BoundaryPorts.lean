import TreePeel

/-! Interfaces at the boundary of a partially evaluated tree. A tied
port becomes exposed after the first endpoint is removed. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {r : D.Area}

noncomputable def freeEnds (S : Finset D.Area) :=
  univ.filter fun t => ∃ i ∈ S, t ∈ D.joint i ∧ t ∉ D.ties S i

theorem end_in : t ∈ D.freeEnds S ↔ ∃ i ∈ S, t ∈ D.joint i ∧ t ∉ D.ties S i := by
  simp only [freeEnds,mem_filter,mem_univ,true_and]

theorem end_here (m : i ∈ S) (v : t ∈ D.joint i) :
    t ∈ D.freeEnds S ↔ t ∉ D.ties S i := by
  refine ⟨?_,fun w => D.end_in.mpr ⟨i,m,v,w⟩⟩
  intro g
  obtain ⟨j,_,u,b⟩ := D.end_in.mp g
  by_cases z : i=j
  · subst j
    exact b
  exact (b (D.in_ties.mpr ⟨u,i,m,z,v⟩)).elim

theorem end_label (a : t ∈ D.freeEnds S) : t.val ∈ D.scope S := by
  obtain ⟨i,m,p,_⟩ := D.end_in.mp a
  exact D.in_scope.mpr ⟨i,m,(D.near ..).mpr (D.at_joint.mp p).1⟩

theorem no_ends : D.freeEnds univ=∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,m⟩
  obtain ⟨i,_,y,w⟩ := D.end_in.mp m
  exact w ((D.ties_all i).symm ▸ y)

theorem last_ends (i) : D.freeEnds {i}=D.joint i := by
  ext t
  simp [D.end_in,D.in_ties]

theorem cut_binary (a : D.Binary) (m : i ∈ S) (l : D.ties S i={t}) :
    ∃ W : Finset D.Gate, Disjoint W (D.joint i) ∧
      D.freeEnds S=W ∪ (D.joint i).erase t ∧ D.freeEnds (S.erase i)=insert t W := by
  let W := D.freeEnds S \ D.joint i
  obtain ⟨p,j,r,n,q⟩ := D.in_ties.mp (show t ∈ D.ties S i by simp [l])
  have h : t ∈ D.freeEnds (S.erase i) := by
    apply (D.end_here (mem_erase.mpr ⟨n,r⟩) q).mpr
    intro y
    obtain ⟨_,x,v,d,b⟩ := D.in_ties.mp y
    have z := D.at_area.mpr (D.at_joint.mp b).1
    rw [D.neighbours_of a q p n,mem_insert,mem_singleton] at z
    exact (mem_erase.mp v).1 (z.resolve_left d)
  refine ⟨W,sdiff_disjoint,?_,?_⟩
  · ext u
    by_cases y : u ∈ D.joint i
    · simp only [W,mem_union,mem_sdiff,mem_erase,y,not_true_eq_false,and_false,
        false_or,and_true,D.end_here m y,l,mem_singleton]
    simp [W,y]
  ext u
  rw [mem_insert]
  constructor
  · intro b
    obtain ⟨x,e,w,d⟩ := D.end_in.mp b
    obtain ⟨o,xs⟩ := mem_erase.mp e
    by_cases v : u ∈ D.joint i
    · exact .inl (mem_singleton.mp (l ▸ D.in_ties.mpr ⟨v,x,xs,o,w⟩))
    refine .inr (mem_sdiff.mpr ⟨(D.end_here xs w).mpr ?_,v⟩)
    intro z
    obtain ⟨_,k,y,g,f⟩ := D.in_ties.mp z
    have c : k ≠ i := fun e => v (e ▸ f)
    exact d (D.in_ties.mpr ⟨w,k,mem_erase.mpr ⟨c,y⟩,g,f⟩)
  rintro (rfl|y)
  · exact h
  obtain ⟨b,g⟩ := mem_sdiff.mp y
  obtain ⟨x,s,v,n⟩ := D.end_in.mp b
  exact D.end_in.mpr ⟨_,mem_erase.mpr ⟨fun e => g (e ▸ v),s⟩,v,
    fun d => n (D.ties_mono (erase_subset ..) _ d)⟩

theorem cut_ends (a : D.Alternates) (m : i ∈ S) (l : D.ties S i={t}) :
    ∃ W : Finset D.Gate, Disjoint W (D.joint i) ∧
      D.freeEnds S=W ∪ (D.joint i).erase t ∧ D.freeEnds (S.erase i)=insert t W :=
  D.cut_binary a.binary m l

theorem two_cuts (a : D.Alternates) (p : D.Peel S i j t u) :
    ∃ W : Finset D.Gate, Disjoint W (D.joint i) ∧ Disjoint W (D.joint j) ∧
      D.freeEnds S=W ∪ (D.joint i).erase t ∧ D.freeEnds (D.restTree S i j)=insert u W := by
  obtain ⟨W,b,g,d⟩ := D.cut_ends a p.left p.first
  obtain ⟨V,c,h,l⟩ := D.cut_ends a p.middle p.second
  have x : t ∉ W := fun m => disjoint_left.mp b m p.at_i
  have y : t ∉ V := fun m => disjoint_left.mp c m p.at_j
  have m : W=V := by
    rw [d,p.here,erase_insert_of_ne p.apart,erase_singleton,show insert t (∅ : Finset D.Gate)={t} from rfl,union_singleton] at h
    have r := congrArg (fun A : Finset D.Gate => A.erase t) h
    simpa only [erase_insert x,erase_insert y] using r
  subst V
  exact ⟨W,b,c,g,l⟩

end Hex.Honey.World
