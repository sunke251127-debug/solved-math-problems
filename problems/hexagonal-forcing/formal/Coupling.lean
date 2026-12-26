import Joint
namespace Hex.Honey
open Finset
variable {P Q : Patch} {i j o : Pt} {k l h r : ℕ}

theorem Joint.need (z : Joint P Q i j) (p : Perfect P) (q : Perfect Q)
    (a : Need P k) (b : Need Q l) : Need (paste P Q) (k+l-1) := by
  classical
  intro f hf S hs
  obtain ⟨fp,fq⟩ := legal_paste.mp hf
  let L := S.filter (Live P.C)
  let R := S.filter fun v => ¬Live P.C v
  have count : L.card+R.card=S.card := card_filter_add_card_filter_not _
  let ok := fun (A : Patch) (X : Finset V) (g : State) =>
    ∀ v ∈ X, Live A.C v → g v=f v
  let diff := fun (A : Patch) (g : State) => ∃ v, Live A.C v ∧ g v ≠ f v
  suffices ∃ g t, Legal P g ∧ Legal Q t ∧ ok P L g ∧ ok Q R t ∧
      (diff P g ∨ diff Q t) ∧ g (B i)=t (B i) by
    obtain ⟨g,t,ug,ut,vg,vt,e,s⟩ := this
    obtain ⟨y,uy,ly,ry⟩ := z.combine p q ug ut s
    refine ⟨y,uy,?_,?_⟩
    · intro v hv av
      by_cases h : Live P.C v
      · exact (ly v h).trans (vg v (mem_filter.mpr ⟨hv,h⟩) h)
      have aq := (live_union.mp av).resolve_left h
      exact (ry v aq).trans (vt v (mem_filter.mpr ⟨hv,h⟩) aq)
    · rcases e with ⟨v,av,n⟩|⟨v,av,n⟩
      · exact ⟨v,live_union.mpr (Or.inl av),by rw [ly v av];exact n⟩
      · exact ⟨v,live_union.mpr (Or.inr av),by rw [ry v av];exact n⟩
  have same (A X) : ok A X f := fun _ _ _ => rfl
  by_cases x : L.card+1<k
  · obtain ⟨g,u,v,d⟩ := a f fp (insert (B i) L) ((card_insert_le _ _).trans_lt x)
    exact ⟨g,f,u,fq,fun w m => v w (mem_insert_of_mem m),same _ _,.inl d,
      v _ (mem_insert_self ..) (black (p.adjacent _ _ z.mp))⟩
  by_cases y : R.card+1<l
  · obtain ⟨t,u,v,d⟩ := b f fq (insert (B i) R) ((card_insert_le _ _).trans_lt y)
    exact ⟨f,t,fp,u,same _ _,fun w m => v w (mem_insert_of_mem m),.inr d,
      (v _ (mem_insert_self ..) (black (q.adjacent _ _ z.mq))).symm⟩
  obtain ⟨g,u,v,d⟩ := a f fp L (by omega)
  obtain ⟨t,m,n,e⟩ := b f fq R (by omega)
  by_cases s : g (B i)=f (B i)
  · exact ⟨g,f,u,fq,v,same _ _,.inl d,s⟩
  by_cases r : t (B i)=f (B i)
  · exact ⟨f,t,fp,m,same _ _,n,.inr e,r.symm⟩
  exact ⟨g,t,u,m,v,n,.inl d,(show ∀ a b c : Bool, a ≠ c → b ≠ c → a=b by decide) _ _ _ s r⟩

/-- Fewer than n pins cannot force the all-white state even with two specified
black endpoints held white. The endpoints may be the same. -/
def WhiteFixed (P : Patch) (n : ℕ) (i o : Pt) : Prop :=
  ∀ S : Finset V, S.card < n → ∃ g, Legal P g ∧
    (∀ v ∈ S, Live P.C v → g v=false) ∧ (∃ v, Live P.C v ∧ g v=true) ∧
    g (B i)=false ∧ g (B o)=false

theorem Joint.white (z : Joint P Q i j) (p : Perfect P) (q : Perfect Q)
    (a : WhiteFixed P k i i) (b : WhiteFixed Q l i o) (eo : Q.M o o) :
    WhiteFixed (paste P Q) (k+l) o o := by
  classical
  intro S hs
  let L := S.filter (Live P.C)
  let R := S.filter fun v => ¬Live P.C v
  have count : L.card+R.card=S.card := card_filter_add_card_filter_not _
  have base (A) : Legal A (fun _ => false) := ⟨fun _ _ _ => id,fun _ _ _ => rfl⟩
  have lo := black (q.adjacent _ _ eo)
  by_cases x : L.card<k
  · obtain ⟨g,u,v,⟨w,e,t⟩,s,_⟩ := a L x
    obtain ⟨y,uy,ly,ry⟩ := z.combine p q u (base Q) s
    refine ⟨y,uy,?_,⟨w,live_union.mpr (Or.inl e),(ly w e).trans t⟩,ry _ lo,ry _ lo⟩
    intro r m h
    rcases live_union.mp h with j|j
    · exact (ly r j).trans (v _ (mem_filter.mpr ⟨m,j⟩) j)
    · exact ry _ j
  · obtain ⟨g,u,v,⟨w,e,t⟩,s,r⟩ := b R (by omega)
    obtain ⟨y,uy,ly,ry⟩ := z.combine p q (base P) u s.symm
    refine ⟨y,uy,?_,⟨w,live_union.mpr (Or.inr e),(ry w e).trans t⟩,
      (ry _ lo).trans r,(ry _ lo).trans r⟩
    intro a m h
    by_cases n : Live P.C a
    · exact ly _ n
    · have j := (live_union.mp h).resolve_left n
      exact (ry a j).trans (v _ (mem_filter.mpr ⟨m,n⟩) j)
end Hex.Honey
