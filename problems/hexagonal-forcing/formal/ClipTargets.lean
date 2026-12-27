import ClipPrice

/-! Tests from the clipped patches, in the original vertex coordinates. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate}
variable {v u : V} {b : D.Block} {X : Finset V} {f : State}

variable {c : Bool} {n : ℕ} {C : Finset V}

theorem free_lower (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (sub : C ⊆ verts (D.clip i))
    (free : ∀ v ∈ C, ¬ D.Alone i (D.lab v) ∧
      (D.lab v ∈ D.starts c → D.weight c i (D.lab v) ≤ 0))
    (test : Anchored (D.clip i) C c n) : D.target i ≤ (n:ℤ) := by
  obtain ⟨X,S,x,m,l,d,p⟩ := test
  obtain ⟨s,g,r⟩ := D.read_clip h x
  have e (v) (a : v ∈ C) : s (D.lab v)=c := by
    have y := m _ a
    rw [← truth_mem,r _ (sub a),eq_comm (a:=v.1)] at y
    exact (show ∀ a b c : Bool, (a=c ↔ b=c) → a=b by decide) _ _ _ y
  have z : D.paySet i s ⊆ S.image D.lab ∪ C.image D.lab := by
    apply D.pay_observe g
    intro t u q
    obtain ⟨Y,y,w⟩ := D.write_clip h u
    have eq : Y=X := by
      apply p _ y
      · intro v b
        have eq := q _ (mem_union_right _ (mem_image_of_mem D.lab b))
        rw [← truth_mem,w _ (sub b),← eq,e v b,eq_comm]
      intro v b
      have j := (live_repr ..).mpr (x.1.1 _ (l b))
      rw [← truth_mem,w _ j,← q _ (mem_union_left _ (mem_image_of_mem D.lab b)),← r _ j,truth_mem]
      exact l b
    subst Y
    intro b k
    obtain ⟨v,j,rfl⟩ := D.atSite.mp k
    have c : v ∈ verts (D.clip i) := verts_mono subset_union_left j
    exact (r _ c).symm.trans (w _ c)
  have o : D.paySet i s ⊆ S.image D.lab := by
    intro b l
    refine (mem_union.mp (z l)).resolve_right ?_
    intro v
    obtain ⟨v,k,rfl⟩ := mem_image.mp v
    have b := ((D.mem_paySet.mp l).2.resolve_left fun y => (free _ k).1 y.1)
    rw [e _ k] at b
    exact (not_lt_of_ge ((free _ k).2 b.1)) b.2
  have := (card_le_card o).trans (card_image_le.trans d)
  have := D.pay_price hk a i s (fun u _ v _ => g u v)
  omega

theorem clip_lower (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact) :
    D.target i ≤ (forcing (D.clip i):ℤ) := by
  obtain ⟨X,S,x,m,d,z⟩ := (witness_iff (D.clip i) _).mpr le_rfl
  refine D.free_lower (c:=true) hk a h (empty_subset _)
    (fun _ v => (notMem_empty _ v).elim) ⟨X,S,x,?_,m,d,fun Y y _ => z Y y⟩
  exact fun _ v => (notMem_empty _ v).elim

theorem shared_lower (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (w : t ∈ D.joint i) (off : t.val ∈ D.starts c → D.weight c i t.val ≤ 0)
    (m : Anchored (D.clip i) (verts ((D.sector i).sight t)) c n) : D.target i ≤ (n:ℤ) := by
  apply D.free_lower hk a h (D.here_eye (D.at_joint.mp w).1) _ m
  intro v r
  rw [D.eye_value r]
  exact ⟨D.joint_shared w,off⟩

end Hex.Honey.World
