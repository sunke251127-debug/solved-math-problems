import ChainStates

namespace Hex.Honey
open Finset

def Need (P : Patch) (k : ℕ) : Prop :=
  ∀ f, Legal P f → ∀ A : Finset V, A.card < k →
    ∃ g, Legal P g ∧ (∀ v ∈ A, Live P.C v → g v=f v) ∧
      ∃ v, Live P.C v ∧ g v ≠ f v

structure Attained (P : Patch) (h k : ℕ) : Prop where
  disk : Disk P.C h
  pm : Perfect P
  high : Enough P k (fun _ => True)
  low : Need P k

structure OpenEnd (P : Patch) (h k : ℕ) : Prop extends Attained P h k where
  at0 : lineEnd P.C 0
  pairs : P.M 0 0

variable {P : Patch} {k h n : ℕ}

theorem Ready.beginning (w : Ready P h k 0) : OpenEnd P h k := by
  refine ⟨⟨w.disk,w.perfect,w.enough,?_⟩,w.last,w.paired⟩
  intro f hf S sz
  obtain ⟨g,v,s,d,_⟩ := w.need f hf S sz
  exact ⟨g,v,s,d⟩

theorem low_meaning {M : Finset (Pt × Pt)} (t : Perfect P) (w : Named P M)
    (s : Need P k) (r : Witness P.C n) : k ≤ n := by
  obtain ⟨X,A,h,sub,sz,un⟩ := r
  by_contra! fail
  obtain ⟨g,leg,agree,⟨v,hv,diff⟩⟩ := s _ (truth_legal t w h) A (sz.trans_lt fail)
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

theorem Attained.threshold (r : Attained P h k) (a : ℕ) :
    Witness P.C a ↔ k ≤ a := by
  obtain ⟨M,w⟩ := matchList r.disk r.pm
  refine ⟨low_meaning r.pm w r.low,?_⟩
  intro hka
  obtain ⟨X,A,m,s,c,u⟩ := upper_meaning r.pm w r.high
  exact ⟨X,A,m,s,c.trans hka,u⟩

theorem legal_const (P : Patch) (b : Bool) : Legal P (fun _ => b) :=
  ⟨fun _ _ _ => id,fun _ _ _ => rfl⟩

theorem band_one (hn : 0<n) : Attained (band n) n 1 := by
  have pm := band_pm hn
  have l := black (pm.adjacent _ _ band_zero)
  refine ⟨line_disk hn,pm,?_,?_⟩
  · exact ⟨{B 0},by simp,by simpa using l,fun f hf _ s v hv =>
      (constant_band hn hf v hv).trans (s _ (mem_singleton_self _))⟩
  · intro f hf A hA
    have z : A=∅ := card_eq_zero.mp (by omega)
    refine ⟨_,legal_const _ (!f (B 0)),by simp [z],B 0,l,?_⟩
    simp

theorem extend (w : OpenEnd P h k) (n : ℕ) :
    ∃ Q, Attained Q (h+n) k := by
  classical
  by_cases hn : n=0
  · subst n;exact ⟨P,w.toAttained⟩
  have pos := Nat.pos_of_ne_zero hn
  have q := band_pm pos
  have z : Seam P (band n) 0 := ⟨w.at0,line_start n pos,w.pairs,band_zero⟩
  refine ⟨paste P (band n),Disk.join w.disk (line_disk pos) 0 z.sp z.sq,
      z.perfect w.pm q,enough_paste w.high (band_enough pos) w.pm z,?_⟩
  intro f hf S sz
  obtain ⟨a,b⟩ := legal_paste.mp hf
  let take := fun v => if Live P.C v then v else B 0
  obtain ⟨g,hg,agr,⟨v,lv,diff⟩⟩ := w.low f a (S.image take) (card_image_le.trans_lt sz)
  obtain ⟨r,hr,same,flat⟩ := combine w.pm q z hg (legal_const _ (g (B 0))) rfl
  refine ⟨r,hr,?_,v,live_union.mpr (Or.inl lv),by rwa [same _ lv]⟩
  intro u hu active
  have fix := agr (take u) (mem_image_of_mem _ hu)
  by_cases l : Live P.C u
  · rw [show take u=u from if_pos l] at fix
    exact (same _ l).trans (fix l)
  · rw [show take u=B 0 from if_neg l] at fix
    have live := (live_union.mp active).resolve_left l
    exact (flat _ live).trans ((fix (black (w.pm.adjacent _ _ w.pairs))).trans
      (constant_band pos b _ live).symm)

end Hex.Honey
