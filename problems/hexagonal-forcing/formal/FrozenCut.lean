import FrozenFrame

/-! Keep the root in the remaining connected set. Its shared
terminals are evaluated at the off state, including ternary contacts. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def surface (r : D.Area) (S : Finset D.Area) :=
  D.freeEnds S \ D.joint r

def AlignedAway (r : D.Area) (S : Finset D.Area) (d : D.Gate → Mark) :=
  ∀ i ∈ S, ∀ t ∈ D.joint i, t ∈ D.surface r S →
    0<(d t).length ∧ (D.valence i t=0 ↔ (d t).odd=true)

noncomputable def spanAway (r : D.Area) (S : Finset D.Area) (d : D.Gate → Mark) :=
  S.card + ∑ t ∈ D.surface r S, (d t).length

theorem shared_root (p : r ∈ S) (y : i ≠ r) (l : D.ties S i={t})
    (a : u ∈ D.joint i) (b : u ∈ D.joint r) : u=t :=
  mem_singleton.mp (l ▸ D.in_ties.mpr ⟨a,r,p,y.symm,b⟩)

theorem near_pair (a : D.FrozenFrame r) (n : t ∉ D.joint r)
    (p : t ∈ D.joint i) (q : t ∈ D.joint j) (g : i ≠ j) :
    D.adjacentAreas t={i,j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset (D.at_area.mpr (D.at_joint.mp p).1)
    (singleton_subset_iff.mpr (D.at_area.mpr (D.at_joint.mp q).1))) (by
      simpa [g] using a.disjoint _ n)

theorem surface_cut (a : D.FrozenFrame r) (p : r ∈ S) (m : i ∈ S) (y : i ≠ r)
    (l : D.ties S i={t}) :
    ∃ W, Disjoint W (D.joint i) ∧ D.surface r S=W ∪ (D.joint i).erase t ∧
      (t ∈ D.joint r → D.surface r (S.erase i)=W) ∧
      (t ∉ D.joint r → D.surface r (S.erase i)=insert t W) := by
  let W := D.surface r S \ D.joint i
  obtain ⟨c,j,h,o,b⟩ := D.in_ties.mp (l.symm ▸ mem_singleton_self t)
  have f : D.surface r S=W ∪ (D.joint i).erase t := by
    ext u
    by_cases g : u ∈ D.joint i
    · have h' : u≠t → u ∉ D.joint r := fun d e => d (D.shared_root p y l g e)
      simp only [W,surface,mem_sdiff,mem_union,mem_erase,g,not_true_eq_false,and_false,
        false_or,and_true,D.end_here m g,l,mem_singleton]
      exact and_iff_left_of_imp h'
    simp [W,g]
  have v : W ⊆ D.surface r (S.erase i) := by
    intro u q
    obtain ⟨z,g⟩ := mem_sdiff.mp q
    obtain ⟨w,s⟩ := mem_sdiff.mp z
    obtain ⟨x,xs,k,n⟩ := D.end_in.mp w
    exact mem_sdiff.mpr ⟨D.end_in.mpr ⟨x,mem_erase.mpr ⟨fun e => g (e ▸ k),xs⟩,k,
      fun d => n (D.ties_mono (erase_subset ..) _ d)⟩,s⟩
  have z : D.surface r (S.erase i) ⊆ insert t W := by
    intro u q
    obtain ⟨d,g⟩ := mem_sdiff.mp q
    obtain ⟨x,e,w,n⟩ := D.end_in.mp d
    obtain ⟨ii,xs⟩ := mem_erase.mp e
    by_cases k : u ∈ D.joint i
    · exact mem_insert.mpr (.inl (mem_singleton.mp (l ▸ D.in_ties.mpr ⟨k,x,xs,ii,w⟩)))
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(D.end_here xs w).mpr ?_,g⟩,k⟩)
    intro tt
    obtain ⟨_,j',r',d',b'⟩ := D.in_ties.mp tt
    exact n (D.in_ties.mpr ⟨w,j',mem_erase.mpr ⟨fun e => k (e ▸ b'),r'⟩,d',b'⟩)
  refine ⟨W,sdiff_disjoint,f,?_,?_⟩
  · intro jt
    refine Subset.antisymm (fun u q => (mem_insert.mp (z q)).resolve_left ?_) v
    exact fun e => (mem_sdiff.mp q).2 (e.symm ▸ jt)
  intro jt
  refine Subset.antisymm z (insert_subset (mem_sdiff.mpr ⟨?_,jt⟩) v)
  apply (D.end_here (mem_erase.mpr ⟨o,h⟩) b).mpr
  intro n
  obtain ⟨_,x,k,d,g⟩ := D.in_ties.mp n
  have u := D.at_area.mpr (D.at_joint.mp g).1
  rw [D.near_pair a jt b c o,mem_insert,mem_singleton] at u
  exact (mem_erase.mp k).1 (u.resolve_left d)

theorem outside_weights (a : D.FrozenFrame r) (p : r ∈ S) (y : i≠r)
    (l : D.ties S i={t}) (v : u ∈ (D.joint i).erase t) :
    0≤D.valence i u ∧ D.valence i u≤1 := by
  obtain ⟨e,h⟩ := mem_erase.mp v
  exact ⟨a.nonneg _ _ h (fun q => e (D.shared_root p y l h q)),a.upper _ _ h⟩

theorem away_update (a : D.FrozenFrame r) (z : D.AlignedAway r S d)
    (n : t ∉ D.joint r) (p : t ∈ D.joint i)
    (g : D.surface r (S.erase i)=insert t W)
    (f : D.surface r S=W ∪ (D.joint i).erase t)
    (l : 0<w.length) (e : D.valence i t=1 ↔ w.odd=true) :
    D.AlignedAway r (S.erase i) (Function.update d t w) := by
  intro j y u q b
  obtain ⟨o,h⟩ := mem_erase.mp y
  rw [g,mem_insert] at b
  by_cases v : u=t
  · subst u
    rw [Function.update_self]
    have v' := a.total t
    rw [D.near_pair a n p q o.symm,sum_pair o.symm] at v'
    rw [← e]
    exact ⟨l,by omega⟩
  rw [Function.update_of_ne v]
  exact z _ h _ q (f.symm ▸ mem_union_left _ (b.resolve_left v))

end Hex.Honey.World
