import Seam
namespace Hex.Honey
open Finset

def Enough (P : Patch) (k : ℕ) (gate : State → Prop) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ (∀ v ∈ S, Live P.C v) ∧
    ∀ f, Legal P f → gate f → (∀ v ∈ S, f v=true) → ∀ v, Live P.C v → f v=true

def Required (P : Patch) (k : ℕ) (o : Pt) (protect : V → Prop) : Prop :=
  ∀ f, Legal P f → ∀ S : Finset V, S.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ S, Live P.C v → g v=f v) ∧
    (∃ v, Live P.C v ∧ g v ≠ f v) ∧
    (g (B o) = true → f (B o) = true) ∧
    ∀ v, protect v → g v=f v

def Reset (P : Patch) (i o : Pt) (L : V → Prop) : Prop :=
  L (B i) ∧ ∀ f, Legal P f → ∃ g, Legal P g ∧ g (B i)=false ∧
  (g (B o)=true → f (B o)=true) ∧ ∀ v, ¬L v → g v=f v

variable {P Q : Patch} {k l : ℕ} {i o : Pt}

theorem combine {f g : State} (p : Perfect P) (q : Perfect Q)
    (z : Seam P Q i) (a : Legal P f) (b : Legal Q g)
    (same : f (B i) = g (B i)) :
    ∃ h, Legal (paste P Q) h ∧ (∀ v, Live P.C v → h v=f v) ∧
      ∀ v, Live Q.C v → h v=g v := by
  classical
  let h := fun v => if Live P.C v then f v else g v
  have ha : ∀ v, Live P.C v → h v=f v := fun _ e => if_pos e
  have hb : ∀ v, Live Q.C v → h v=g v := by
    intro v e
    by_cases u : Live P.C v
    · rw [ha v u]
      rcases crossing z.sp z.sq u e with rfl|rfl
      · exact same
      · rw [← a.2 _ _ z.mp,← b.2 _ _ z.mq,same]
    · exact if_neg u
  exact ⟨h,legal_paste.mpr ⟨a.eqOn p ha,b.eqOn q hb⟩,ha,hb⟩

theorem enough_paste (a : Enough P k (fun _ => True))
    (b : Enough Q l (fun f => f (B i)=true))
    (p : Perfect P) (z : Seam P Q i) :
    Enough (paste P Q) (k+l) (fun _ => True) := by
  obtain ⟨S,hs,ns,allS⟩ := a
  obtain ⟨T,ht,nt,allT⟩ := b
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_,?_⟩
  · intro v hv
    exact live_union.mpr ((mem_union.mp hv).imp (ns v) (nt v))
  · intro f h _yes pins v hv
    obtain ⟨h1,h2⟩ := legal_paste.mp h
    have s := allS f h1 trivial (fun x hx => pins x (mem_union_left T hx))
    have t := allT f h2 (s _ (black (p.adjacent _ _ z.mp)))
      (fun x hx => pins x (mem_union_right S hx))
    exact (live_union.mp hv).elim (s v) (t v)

theorem required_paste (a : Required P k i (fun _ => False))
    {L : V → Prop} (b : Required Q l o L) (reset : Reset Q i o L)
    (p : Perfect P) (q : Perfect Q) (z : Seam P Q i) (endQ : Q.M o o) :
    Required (paste P Q) (k+l) o (fun _ => False) := by
  classical
  intro f h S hS
  obtain ⟨h1,h2⟩ := legal_paste.mp h
  let guard := fun v => Live P.C v ∨ L v
  let left := S.filter guard
  let right := S.filter fun v => ¬guard v
  have cn : left.card + right.card = S.card := card_filter_add_card_filter_not guard
  have se : Live P.C (B i) := black (p.adjacent _ _ z.mp)
  have en : Live Q.C (B o) := black (q.adjacent _ _ endQ)
  by_cases r : right.card < l
  · obtain ⟨g,vg,stable,⟨u,hu,du⟩,weak,st⟩ := b f h2 right r
    obtain ⟨w,vw,lw,rw'⟩ := combine p q z h1 vg (st _ reset.1).symm
    refine ⟨w,vw,?_,⟨u,live_union.mpr (Or.inr hu),by rw [rw' _ hu]; exact du⟩,
      by rw [rw' _ en];exact weak,fun _ e => e.elim⟩
    intro v hv act
    rcases live_union.mp act with s|t
    · exact lw v s
    rw [rw' _ t]
    by_cases yes : guard v
    · rcases yes with s|m
      · exact (rw' _ t).symm.trans (lw v s)
      · exact st _ m
    · exact stable v (mem_filter.mpr ⟨hv,yes⟩) t
  let project := fun v => if Live P.C v then v else B i
  have small : (left.image project).card < k := card_image_le.trans_lt (by omega)
  obtain ⟨g,vg,stable,⟨u,hu,du⟩,weak,_⟩ := a f h1 (left.image project) small
  have pinned (v : V) (hv : v ∈ S) (e : guard v) :
      g (project v) = f (project v) := by
    apply stable _ (mem_image_of_mem _ (mem_filter.mpr ⟨hv,e⟩))
    by_cases z' : Live P.C v
    · rw [show project v=v from if_pos z'];exact z'
    · rw [show project v=B i from if_neg z'];exact se
  have adapt : ∃ t, Legal Q t ∧ g (B i)=t (B i) ∧
      (t (B o)=true → f (B o)=true) ∧
      ∀ v ∈ S, ¬Live P.C v → t v=f v := by
    by_cases eq : g (B i)=f (B i)
    · exact ⟨f,h2,eq,id,fun _ _ _ => rfl⟩
    obtain ⟨t,vt,off,low,stay⟩ := reset.2 f h2
    refine ⟨t,vt,?_,low,?_⟩
    · rw [off]
      exact Bool.eq_false_iff.mpr (fun h' => eq (h'.trans (weak h').symm))
    · intro v hv nv
      apply stay v
      intro m
      have e := pinned v hv (Or.inr m)
      rw [show project v=B i from if_neg nv] at e
      exact eq e
  obtain ⟨t,vt,ident,low,st⟩ := adapt
  obtain ⟨w,vw,lw,rw'⟩ := combine p q z vg vt ident
  refine ⟨w,vw,?_,⟨u,live_union.mpr (Or.inl hu),by rw [lw _ hu];exact du⟩,
    by rw [rw' _ en];exact low,fun _ e => e.elim⟩
  intro v hv act
  by_cases s : Live P.C v
  · rw [lw _ s]
    have e := pinned v hv (Or.inl s)
    rwa [show project v=v from if_pos s] at e
  · rw [rw' _ ((live_union.mp act).resolve_left s)]
    exact st _ hv s
end Hex.Honey
