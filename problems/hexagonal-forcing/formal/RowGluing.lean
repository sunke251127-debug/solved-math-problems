import AreaLinks
import OpenSums

/-! The exact sum-product rule at a leaf. One bit is shared. Neither
marginal counts nor a conditional independence hypothesis are assumed. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b : D.Block} {S T : Finset D.Area}

noncomputable def trimRow (S : Finset D.Area) (s : D.Block → Bool) :=
  fun b => if b ∈ D.scope S then s b else false

theorem trim_agree (S : Finset D.Area) (s) : Agrees (D.scope S) s (D.trimRow S s) :=
  fun _ h => (if_pos h).symm

theorem trim_form (a : s ∈ D.forms S) (w : T ⊆ S) : D.trimRow T s ∈ D.forms T := by
  refine D.in_forms.mpr ⟨?_,fun _ n => if_neg n⟩
  intro i m x p y q
  rw [← D.trim_agree _ _ _ (D.in_scope.mpr ⟨i,m,p⟩),← D.trim_agree _ _ _ (D.in_scope.mpr ⟨i,m,q⟩)]
  exact (D.in_forms.mp a).1 i (w m) _ p _ q

noncomputable def uniteRow (i : D.Area) (x : (D.Block → Bool) × (D.Block → Bool)) :=
  fun b => if b ∈ D.sites i then x.2 b else x.1 b

theorem unite_left (w : D.ties S i={t}) (e : g t.val=s t.val) :
    Agrees (D.scope (S.erase i)) (D.uniteRow i (s,g)) s := by
  intro b h
  by_cases k : b ∈ D.sites i
  · have z : b=t.val := mem_singleton.mp (D.leaf_scope w ▸ mem_inter.mpr ⟨k,h⟩)
    exact (if_pos k).trans (show g b=s b by rw [z,e])
  exact if_neg k

theorem unite_right (i : D.Area) (s g) : Agrees (D.sites i) (D.uniteRow i (s,g)) g :=
  fun _ h => if_pos h

theorem scope_split (m : i ∈ S) : D.scope S=D.sites i ∪ D.scope (S.erase i) := by
  rw [scope,scope,← biUnion_insert,insert_erase m]

theorem unite_form (m : i ∈ S) (w : D.ties S i={t}) (r : s ∈ D.forms (S.erase i))
    (a : g ∈ D.rows i) (e : g t.val=s t.val) : D.uniteRow i (s,g) ∈ D.forms S := by
  rw [D.in_forms,D.scope_split m]
  constructor
  · intro j b x p y q
    by_cases n : j=i
    · subst j
      rw [D.unite_right _ _ _ _ p,D.unite_right _ _ _ _ q]
      exact (D.in_rows.mp a).1 _ p _ q
    have u := mem_erase.mpr ⟨n,b⟩
    rw [D.unite_left w e _ (D.in_scope.mpr ⟨_,u,p⟩),D.unite_left w e _ (D.in_scope.mpr ⟨_,u,q⟩)]
    exact (D.in_forms.mp r).1 _ u _ p _ q
  intro x h
  have p := not_or.mp (mt mem_union.mpr h)
  exact (if_neg p.1).trans ((D.in_forms.mp r).2 _ p.2)

noncomputable def rowPairs (S : Finset D.Area) (i : D.Area) (t : D.Gate) :=
  (D.forms (S.erase i) ×ˢ D.rows i).filter fun x => x.2 t.val=x.1 t.val

theorem at_rowPairs : (s,g) ∈ D.rowPairs S i t ↔
    s ∈ D.forms (S.erase i) ∧ g ∈ D.rows i ∧ g t.val=s t.val := by
  simp only [rowPairs,mem_filter,mem_product,and_assoc]

theorem split_rows (m : i ∈ S) (w : D.ties S i={t}) :
    D.forms S=(D.rowPairs S i t).image (D.uniteRow i) ∧
    Set.InjOn (D.uniteRow i) (↑(D.rowPairs S i t)) := by
  constructor
  · apply Subset.antisymm
    · intro s y
      have h : t.val ∈ D.sites i ∩ D.scope (S.erase i) := by rw [D.leaf_scope w];simp
      obtain ⟨l,r⟩ := mem_inter.mp h
      have u : D.scope {i}=D.sites i := by simp [scope]
      have a := D.trim_form y (erase_subset i S)
      have b := D.trim_form y (singleton_subset_iff.mpr m)
      have q := D.trim_agree {i} s
      rw [u] at q
      have p := D.trim_agree (S.erase i) s
      have e := (q _ l).symm.trans (p _ r)
      refine mem_image.mpr ⟨_,D.at_rowPairs.mpr ⟨a,b,e⟩,
        D.agree_forms (D.unite_form m w a b e) y ?_⟩
      intro v z
      rw [D.scope_split m] at z
      rcases mem_union.mp z with f|f
      · exact (D.unite_right _ _ _ _ f).trans (q _ f).symm
      exact (D.unite_left w e _ f).trans (p _ f).symm
    intro s y
    obtain ⟨⟨x,g⟩,h,rfl⟩ := mem_image.mp y
    obtain ⟨r,b,e⟩ := D.at_rowPairs.mp h
    exact D.unite_form m w r b e
  rintro ⟨s,g⟩ r ⟨x,y⟩ l d
  obtain ⟨a,b,e⟩ := D.at_rowPairs.mp r
  obtain ⟨u,v,f⟩ := D.at_rowPairs.mp l
  exact Prod.ext (D.agree_forms a u fun z h => (D.unite_left w e z h).symm.trans
    ((congrFun d z).trans (D.unite_left w f z h))) (D.agree_rows b v fun z h =>
    (D.unite_right i s g z h).symm.trans ((congrFun d z).trans (D.unite_right i x y z h)))

end Hex.Honey.World
