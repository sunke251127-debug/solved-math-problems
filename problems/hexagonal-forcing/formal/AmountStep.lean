import TreeAmount
import JointTree

/-! Eliminate the leaf and the hub at once. The two scalar inequalities
for a leaf become coordinatewise inequalities after the hub. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

theorem amount_step (a : D.Regular) (p : D.Peel S i j t u)
    (h : ∀ v ∈ D.freeEnds S, 0<d v) :
    ∃ d' : D.Gate → ℕ, (∀ v ∈ D.freeEnds (D.restTree S i j), 0<d' v) ∧
      D.treeIndex (D.restTree S i j) d'=D.treeIndex S d ∧
      D.amount (D.restTree S i j) d' ≤ D.amount S d ∧
      (D.amount S d=D.amount (D.restTree S i j) d' ↔ D.MinimalNode i) := by
  obtain ⟨W,b,c,f,g⟩ := D.two_cuts a.toAlternates p
  let T := D.restTree S i j
  let R := (D.joint i).erase t
  let m := ∑ v ∈ R, d v
  let d' := fun v => if v=u then m+1 else d v
  have n : u ∉ W := fun z => disjoint_left.mp c z p.at_u
  have fixed (v) (q : v ∈ W) : d' v=d v :=
    if_neg (show v ≠ u from fun e => n (e ▸ q))
  have next : d' u=m+1 := if_pos rfl
  have sub : R ⊆ D.freeEnds S := by rw [f];exact subset_union_right
  have l : Disjoint W R := b.mono_right (erase_subset ..)
  refine ⟨d',?_,?_,?_⟩
  · intro v z
    rw [g,mem_insert] at z
    rcases z with rfl|z
    · rw [next];omega
    rw [fixed v z]
    exact h _ (f.symm ▸ mem_union_left _ z)
  · rw [treeIndex,treeIndex,f,g,sum_insert n,sum_congr rfl fixed,next,sum_union l]
    have := p.switches
    change (T ∩ D.hubs).card+(m+1+(∑ v ∈ W,d v))=(S ∩ D.hubs).card+((∑ v ∈ W,d v)+m)
    rw [← p.switches]
    ac_rfl
  have eq : D.amount T d'=D.collect T u W d (X (m+1)) := by
    change D.freeEnds T=insert u W at g
    rw [amount,g,collect]
    apply sum_congr rfl
    intro s _
    rw [D.feed_insert n,next]
    have z : D.feed d' W s=D.feed d W s :=
      prod_congr rfl (fun v q => by rw [fixed v q])
    rw [z]
  have r := D.branch_compare a p.big p.at_i (R:=R) (d:=d) (erase_subset t _) (notMem_erase t _)
    (fun v y => h v (sub y))
  have y : u.val ∈ D.scope T := D.end_label (g.symm ▸ mem_insert_self u W)
  have v := D.collect_compare y W d r.lower.cross
  rw [Branch.H_Y] at v
  change D.amount T d' ≤ _ ∧ (_=D.amount T d' ↔ _)
  rw [eq,D.peel_amount p (a.small _ p.hub) f g b d]
  exact ⟨v.1,v.2.trans (Branch.H_inj.eq_iff.trans
    (r.equal.trans (D.through_iff a p.big p.at_i)))⟩

end Hex.Honey.World
