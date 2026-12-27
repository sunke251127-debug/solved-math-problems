import AmountStep
import LastArea

/-! Induction over the actual incidence tree of the given hexagonal
system. At each step both the total index and the equality test are exact. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}

theorem tree_bound (a : D.Regular) (w : D.Subtree S) (l : D.joint i={t}) (m : i ∈ S)
    (g : i ∉ D.hubs) (h : ∀v ∈ D.freeEnds S, 0<d v) :
    Charge.total (D.treeIndex S d) ≤ D.amount S d ∧
      (D.amount S d=Charge.total (D.treeIndex S d) ↔ D.MinimalOn S) := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    by_cases y : 1<S.card
    · obtain ⟨j,b,z,n,u,e⟩ := a.toAlternates.pick_leaf w y i
      obtain ⟨x,v,p⟩ := D.peel_from a.toAlternates w b z e
      have P : D.restTree S j x ⊂ S :=
        ⟨(erase_subset ..).trans (erase_subset ..),
          fun o => (mem_erase.mp (mem_erase.mp (o b)).2).1 rfl⟩
      have left : i ∈ D.restTree S j x :=
        mem_erase.mpr ⟨fun c => g (c.symm ▸ p.hub),mem_erase.mpr ⟨n.symm,m⟩⟩
      obtain ⟨d',f,q,r,u⟩ := D.amount_step a p h
      obtain ⟨a₁,b₁⟩ := ih _ P (d:=d') (p.subtree a.toAlternates w) left f
      rw [q] at a₁ b₁
      rw [D.minimal_step p,← u,← b₁]
      omega
    have e : {i}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [card_singleton];omega)
    subst S
    exact D.last_area a g l d

theorem mass_regular {n : ℕ} (p : 0<n) (z : Optimal D.A (4*n+3)) :
    Charge.total n ≤ (maxima D.A).card ∧
      ((maxima D.A).card=Charge.total n ↔ D.MinimalOn univ) := by
  obtain ⟨a,h,v⟩ := D.regular p z
  haveI : Nonempty D.Area := Fintype.card_pos_iff.mp (by omega)
  have w := D.start_tree (by omega)
  obtain ⟨r⟩ := ‹Nonempty D.Area›
  obtain ⟨i,m,g,_,t,l⟩ := a.toAlternates.pick_leaf w (by rw [card_univ];omega) r
  rw [D.ties_all] at l
  let d := fun _ : D.Gate => 0
  have q := D.tree_bound (d:=d) a w l m g (by rw [D.no_ends];simp)
  have idx : D.treeIndex univ d=n := by
    rw [treeIndex,D.no_ends,sum_empty,univ_inter,h,add_zero]
  have val : D.amount univ d=(maxima D.A).card := by
    rw [D.global_mass,amount,D.no_ends]
    simp [feed]
  rwa [idx,val] at q

end Hex.Honey.World
