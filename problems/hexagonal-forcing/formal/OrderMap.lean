import World
namespace Hex.Honey.World
open Finset Relation
open scoped Classical
variable (D : World) {k : ℕ}

/-- Evaluating a primal solution on a block is independent of the representative. -/
theorem read {f : State} (h : Legal D.patch f) :
    OrderStates D.le (f ∘ D.rep) ∧ ∀ v ∈ D.U, (f ∘ D.rep) (D.lab v)=f v := by
  have a := D.legal.mp h
  refine ⟨fun _ _ m => monotone_path a m,fun v hv => ?_⟩
  have z := D.equiv_rep hv
  exact Bool.eq_iff_iff.mpr ⟨monotone_path a z.2,monotone_path a z.1⟩

theorem write {f : D.Block → Bool} (h : OrderStates D.le f) :
    Legal D.patch (f ∘ D.lab) := by
  apply D.legal.mpr
  intro u v t
  exact h _ _ ((D.by_lab (D.arc_sub t).1 (D.arc_sub t).2).mpr (.single t))

theorem max_read {I : Finset V} (h : Maximum D.patch.C I) :
    OrderStates D.le (truth I ∘ D.rep) ∧
      ∀ v ∈ D.U, v ∈ I ↔ (truth I ∘ D.rep) (D.lab v)=v.1 := by
  obtain ⟨a,b⟩ := D.read (truth_legal D.pm D.named h)
  exact ⟨a,fun v hv => by rw [b v hv,truth_mem]⟩

theorem max_write {f : D.Block → Bool} (h : OrderStates D.le f) :
    ∃ I : Finset V, Maximum D.patch.C I ∧ ∀ v ∈ D.U, v ∈ I ↔ f (D.lab v)=v.1 := by
  have g := D.write h
  refine ⟨_,selected_max D.pm D.named g,fun v m => ?_⟩
  rw [selected_iff D.pm D.named g,D.live_iff,and_iff_right m]
  rfl

theorem mark (b : D.Block) (t : Bool) : ∃ v ∈ D.U, D.lab v=b ∧ v.1=t := by
  obtain ⟨e,he,i⟩ := D.chosen (D.rep_active b)
  have g := edges_ends (D.edge_sub he)
  have l : D.lab (net.left e)=b := by
    rcases i with h|h
    · rw [h,D.rep_lab]
    · rw [D.matched he,h,D.rep_lab]
  cases t
  · exact ⟨_,g.2,(D.matched he).symm.trans l,rfl⟩
  · exact ⟨_,g.1,l,rfl⟩

theorem pin_transfer (n : ℕ) : Witness D.patch.C n ↔ Upper (OrderStates D.le) n := by
  constructor
  · rintro ⟨I,S,m,sub,sz,u⟩
    obtain ⟨f,g⟩ := D.max_read m
    refine ⟨_,f,S.image D.lab,?_,card_image_le.trans sz⟩
    intro h ok eq
    obtain ⟨J,j,r⟩ := D.max_write ok
    have c : J=I := by
      apply u _ j
      intro v hv
      have hv' := D.live_iff.mp (m.1.1 v (sub hv))
      exact (r v hv').mpr ((eq _ (mem_image_of_mem _ hv)).symm.trans ((g v hv').mp (sub hv)))
    funext b
    have z := r (D.rep b) (D.rep_active b)
    rw [c,D.rep_lab,← truth_mem] at z
    change h b=truth I (D.rep b)
    exact (show ∀ u v t : Bool, (v=t ↔ u=t) → u=v by decide) _ _ _ z
  · rintro ⟨f,h,S,un,sz⟩
    obtain ⟨I,m,z⟩ := D.max_write h
    choose v hv using fun b => D.mark b (f b)
    refine ⟨I,S.image v,m,?_,card_image_le.trans sz,?_⟩
    · intro p t
      obtain ⟨b,_,rfl⟩ := mem_image.mp t
      obtain ⟨a,g,r⟩ := hv b
      exact (z _ a).mpr (by rw [g,r])
    intro J j s
    obtain ⟨leg,w⟩ := D.max_read j
    have heq : truth J ∘ D.rep=f := by
      apply un _ leg
      intro b mb
      obtain ⟨a,g,r⟩ := hv b
      have e := (w _ a).mp (s (mem_image_of_mem v mb))
      rwa [g,r,eq_comm] at e
    ext p
    by_cases t : p ∈ D.U
    · rw [w _ t,z _ t,heq]
    · exact ⟨fun u => (t (D.live_iff.mp (j.1.1 _ u))).elim,
             fun u => (t (D.live_iff.mp (m.1.1 _ u))).elim⟩

theorem firm (h : ∀ n : ℕ, Witness D.patch.C n ↔ k ≤ n) : Lower (OrderStates D.le) k := by
  intro f hf S hs
  exact (h _).mp ((D.pin_transfer _).mpr ⟨f,hf,S,hs,le_rfl⟩)
end Hex.Honey.World
