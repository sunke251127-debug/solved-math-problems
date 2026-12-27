import MarkSend

/-! Eliminate every ordinary region. The resulting bound at the
root is strict exactly when an eliminated six-end region was not
minimal or two adjacent joints there had the same hue. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}

def Away (r : D.Area) (S : Finset D.Area) :=
  ∀ i ∈ S, i ≠ r → i ∉ D.hubs → D.MinimalNode i

theorem remove_one (a : D.Rooted r) (m : i ∈ S) (y : i ≠ r) (l : D.ties S i={t})
    (z : D.AlignedEnds S d₀) :
    ∃ d, D.AlignedEnds (S.erase i) d ∧ D.treeLength (S.erase i) d=D.treeLength S d₀ ∧
      D.value (S.erase i) d ≤ D.value S d₀ ∧
      (D.value S d₀=D.value (S.erase i) d ↔ (i ∉ D.hubs → D.MinimalNode i)) := by
  obtain ⟨W,b,f,g⟩ := D.cut_binary a.binary m l
  have p := (D.in_ties.mp (show t ∈ D.ties S i by simp [l])).1
  have u : D.InOrder i t d₀ := fun v n => z _ m _ (mem_erase.mp n).2
    (f.symm ▸ mem_union_right W n)
  obtain ⟨w,v⟩ := D.send_ordinary a y p u
  have h : t ∉ W := fun c => disjoint_left.mp b c p
  have k : 0 < w.length := by have f := v.cost;unfold Sends at f;omega
  refine ⟨Function.update d₀ t w,D.next_aligned a z p g f k v.parity,
    D.next_length m h b f g v.cost,?_⟩
  rw [D.peel_value m l b f g,D.new_value h g]
  have c : t ∈ D.freeEnds (S.erase i) := g.symm ▸ mem_insert_self t W
  obtain ⟨q,x⟩ := D.strict_collect a.sep c (D.weights d₀ W)
    (D.weights_pos d₀ W) (D.weights_fixed d₀ h) v.tests.lower
  exact ⟨q,x.trans v.tests.equal⟩

theorem reduce_tree (a : D.Rooted r) (tree : D.BalTree S) (m : r ∈ S)
    (z : D.AlignedEnds S d₀) :
    ∃ d, D.AlignedEnds {r} d ∧ D.treeLength {r} d=D.treeLength S d₀ ∧
      D.value {r} d ≤ D.value S d₀ ∧ (D.value S d₀=D.value {r} d ↔ D.Away r S) := by
  induction S using Finset.strongInductionOn generalizing d₀ with
  | _ S ih =>
    rcases le_or_gt S.card 1 with p|p
    · have h : S={r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by simpa using p)).symm
      subst S
      exact ⟨d₀,z,rfl,le_rfl,⟨fun _ _ h n => (n (mem_singleton.mp h)).elim,fun _ => rfl⟩⟩
    obtain ⟨i,e,g,t,l⟩ := D.pick_except tree p r
    obtain ⟨d,v,h,y,x⟩ := D.remove_one a e g l z
    obtain ⟨d',v',h',y',x'⟩ := ih _ (erase_ssubset e) (D.balanced_delete a.binary tree e l)
      (mem_erase.mpr ⟨g.symm,m⟩) v
    have o : D.value S d₀=D.value {r} d' ↔
        D.value S d₀=D.value (S.erase i) d ∧ D.value (S.erase i) d=D.value {r} d' := by omega
    refine ⟨d',v',h'.trans h,y'.trans y,o.trans ?_⟩
    rw [x,x']
    refine ⟨?_,fun c => ⟨c _ e g,fun _ b => c _ (mem_erase.mp b).2⟩⟩
    rintro ⟨f,q⟩ j w n
    by_cases u : j=i
    · exact u.symm ▸ f
    exact q _ (mem_erase.mpr ⟨u,w⟩) n

end Hex.Honey.World
