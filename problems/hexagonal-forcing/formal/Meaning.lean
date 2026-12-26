import Sized
import Grow

namespace Hex.Honey
open Finset
variable {P : Patch} {M : Finset (Pt × Pt)} {X : Finset V} {f : State}
variable {o : Pt} {n h k : ℕ}

theorem selected_max (t : Perfect P) (w : Named P M) (h : Legal P f) :
    Maximum P.C (selected M f) := by
  refine ⟨⟨fun v hv => ((selected_iff t w h v).mp hv).1,?_⟩,?_⟩
  · intro a b e inA inB
    have ha := ((selected_iff t w h _).mp inA).2
    have hb : f (W b)=false := ((selected_iff t w h _).mp inB).2
    exact Bool.noConfusion (hb.symm.trans (h.1 a b e ha))
  · intro Y hy
    have := card_le_card (independent_sub t w hy)
    rw [selected_size t w] at this ⊢
    exact this

theorem truth_mem (v : V) : truth X v = v.1 ↔ v ∈ X := by
  by_cases h : v ∈ X
  · simp [truth,h]
  · simp [truth,h]

theorem truth_legal (t : Perfect P) (w : Named P M) (h : Maximum P.C X) :
    Legal P (truth X) := by
  have all : Legal P (fun _ => true) := ⟨fun _ _ _ => id,fun _ _ _ => rfl⟩
  have eq : X = selected M (truth X) := by
    apply eq_of_subset_of_card_le (independent_sub t w h.1)
    have big := h.2 _ (selected_max t w all).1
    rw [selected_size t w] at big ⊢
    exact big
  constructor
  · intro p q e a
    have c := h.1.2 _ _ e ((truth_mem _).mp a)
    exact Bool.eq_true_of_not_eq_false (fun u => c ((truth_mem _).mp u))
  · intro p q m
    by_cases b : truth X (B p)=true
    · rw [b]
      have c := h.1.2 _ _ (t.adjacent _ _ m) ((truth_mem _).mp b)
      exact (Bool.eq_true_of_not_eq_false (fun u => c ((truth_mem _).mp u))).symm
    · have n := Bool.eq_false_iff.mpr b
      have yes : W q ∈ X := by
        rw [eq]
        exact mem_image.mpr ⟨(p,q),(w p q).mpr m,by simp [takeOne,n]⟩
      exact n.trans ((truth_mem (W q)).mpr yes).symm

theorem truth_selected (t : Perfect P) (w : Named P M) (h : Maximum P.C X) :
    selected M (truth X)=X := by
  ext v
  rw [selected_iff t w (truth_legal t w h),truth_mem]
  exact ⟨And.right,fun m => ⟨h.1.1 _ m,m⟩⟩

theorem pin_black (t : Perfect P) (v : V) (hv : Live P.C v) :
    ∃ u, Live P.C u ∧ u.1 = true ∧ ∀ f, Legal P f → f u=f v := by
  obtain ⟨p,q,e,rfl|rfl⟩ := hv
  · exact ⟨B p,black e,rfl,fun _ _ => rfl⟩
  · obtain ⟨a,b⟩ := (t.cover _ _ e).2
    exact ⟨B a,black (t.adjacent _ _ b),rfl,fun _ hf => hf.2 _ _ b⟩

theorem upper_meaning (t : Perfect P) (w : Named P M) (s : Enough P k (fun _ => True)) :
    Witness P.C k := by
  classical
  obtain ⟨S,r,a,force⟩ := s
  have rep (v : V) : ∃ u, v ∈ S →
      Live P.C u ∧ u.1=true ∧ ∀ f, Legal P f → f u=f v := by
    by_cases hv : v ∈ S
    · obtain ⟨u,g⟩ := pin_black t v (a v hv)
      exact ⟨u,fun _ => g⟩
    · exact ⟨v,fun m => (hv m).elim⟩
  choose j hj using rep
  have all : Legal P (fun _ => true) := ⟨fun _ _ _ => id,fun _ _ _ => rfl⟩
  refine ⟨_,S.image j,selected_max t w all,?_,card_image_le.trans r,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (selected_iff t w all _).mpr ⟨(hj u hu).1,(hj u hu).2.1.symm⟩
  intro Y hY sub
  have leg := truth_legal t w hY
  have pins (v : V) (hv : v ∈ S) : truth Y v=true := by
    obtain ⟨_,p,rw'⟩ := hj v hv
    rw [← rw' _ leg]
    exact ((truth_mem _).mpr (sub (mem_image_of_mem j hv))).trans p
  have done := force (truth Y) leg trivial pins
  rw [← truth_selected t w hY]
  ext v
  rw [selected_iff t w leg,selected_iff t w all]
  exact and_congr_right (fun hv => by rw [done _ hv])

theorem lower_meaning (t : Perfect P) (w : Named P M)
    (s : Required P k o (fun _ => False)) (r : Witness P.C n) : k ≤ n := by
  obtain ⟨X,A,h,sub,sz,un⟩ := r
  by_contra! fail
  obtain ⟨g,leg,agree,⟨v,hv,diff⟩,_⟩ := s _ (truth_legal t w h) A (sz.trans_lt fail)
  have eq := un _ (selected_max t w leg) (by
    intro u hu
    have a := sub hu
    have live := h.1.1 u a
    exact (selected_iff t w leg _).mpr ⟨live,(agree _ hu live).trans ((truth_mem u).mpr a)⟩)
  have m := selected_iff t w leg v
  rw [eq,and_iff_right hv,← truth_mem] at m
  apply diff
  suffices ∀ a b c : Bool, (a=c ↔ b=c) → b=a from this _ _ _ m
  decide

theorem Ready.threshold (r : Ready P h k o) (a : ℕ) :
    Witness P.C a ↔ k ≤ a := by
  obtain ⟨M,w⟩ := matchList r.disk r.perfect
  refine ⟨lower_meaning r.perfect w r.need,?_⟩
  intro hka
  obtain ⟨X,A,m,s,c,u⟩ := upper_meaning r.perfect w r.enough
  exact ⟨X,A,m,s,c.trans hka,u⟩
end Hex.Honey
