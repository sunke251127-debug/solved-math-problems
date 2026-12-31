import PackCount
import Mathlib.Tactic.Linarith

/-! A spanning packing for all uniformities when the transversal
budget has positive slack. The bound is c = s + 1. -/
namespace Screening.Packing
open Finset Screening.Pairs Screening.Hits
variable {α : Type} [LinearOrder α] {G O : Fam α}
  {N : Finset α} {w : α} {k c t : ℕ}

theorem Base.replace (b : Base G O w k c) (hk : 1≤k)
    (h : MinimalHit G N) (wm : w ∈ N) :
    0 < (missed G (moving G O w k) N).card ∧
      ∃ S : Finset α, Meets G S ∧
          S.card ≤ (N \ moving G O w k).card + (missed G (moving G O w k) N).card := by
  let W := moving G O w k
  let D := missed G W N
  have first : ∀ P ∈ D, ∃ v ∈ P, True := by
    intro P p
    have sz := (b.petal_size p).1
    obtain ⟨v,vm⟩ := card_pos.mp (show 0<P.card by omega)
    exact ⟨v,vm,trivial⟩
  haveI : Nonempty α := ⟨w⟩
  choose! f fm _ using first
  let S := (N \ W) ∪ D.image f
  have hit : Meets G S := by
    intro e m
    by_cases y : Disjoint e W
    · obtain ⟨v,ve,vn⟩ := h.1 e m
      exact ⟨v,ve,mem_union_left _ (mem_sdiff.mpr ⟨vn,disjoint_left.mp y ve⟩)⟩
    by_cases v : Disjoint (e \ W) N
    · have p : e \ W ∈ D := missed_mem.mpr ⟨⟨e,m,y,rfl⟩,v⟩
      exact ⟨f _,(mem_sdiff.mp (fm _ p)).1,mem_union_right _ (mem_image_of_mem f p)⟩
    · obtain ⟨u,ue,un⟩ := not_disjoint_iff.mp v
      exact ⟨u,(mem_sdiff.mp ue).1,
        mem_union_left _ (mem_sdiff.mpr ⟨un,(mem_sdiff.mp ue).2⟩)⟩
  have bound : S.card ≤ (N \ W).card+D.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine ⟨?_,S,hit,bound⟩
  by_contra! zero
  have e : D=∅ := card_eq_zero.mp (by change D.card ≤ 0 at zero;omega)
  apply h.2 _ wm
  apply hit.up
  intro x xm
  have u : x ∈ N \ W := by simpa [S,e] using xm
  obtain ⟨p,n⟩ := mem_sdiff.mp u
  exact mem_erase.mpr ⟨fun v => n (v.symm ▸ b.begin_at),p⟩

theorem Base.smaller (b : Base G O w k c) (hk : 1≤k)
    (h : MinimalHit G N) (wm : w ∈ N) :
    ∃ S : Finset α, Meets G S ∧ S.card + c ≤ N.card := by
  obtain ⟨pos,S,a,bnd⟩ := b.replace hk h wm
  let d := (missed G (moving G O w k) N).card
  have l : d*c+1 ≤ (N ∩ moving G O w k).card := b.lower h.1 wm
  have z := card_sdiff_add_card_inter N (moving G O w k)
  have u : d+c≤d*c+1 := by
    have a : 1≤d := pos
    nlinarith [b.large]
  refine ⟨S,a,?_⟩
  unfold d at *
  omega

/-- Spanning subfamily with bounded codegrees, including every
positive-slack boundary case, in the original finite universe. -/
theorem spanning (G : Fam α) {s : ℕ} (hk : 1≤k) (hs : 1≤s)
    (size : ∀ e ∈ G, e.card=k+1) (lb : ∀ N : Finset α, Meets G N → t≤N.card)
    (small : ∀ x ∈ supp G, appears G (t+s) x) :
    ∃ O ⊆ G, supp O = supp G ∧ Capped O k (s+1) := by
  obtain ⟨O,p⟩ := pick G k (s+1)
  refine ⟨O,p.sub,Subset.antisymm ?_ ?_,p.cap⟩
  · intro v m
    obtain ⟨f,u,h⟩ := mem_support.mp m
    exact mem_support.mpr ⟨f,p.sub u,h⟩
  · intro w a
    by_contra n
    have b : Base G O w k (s+1) := ⟨p,n,a,by omega,size⟩
    obtain ⟨N,h,r,u⟩ := small w a
    obtain ⟨S,hit,sm⟩ := b.smaller hk h u
    have := lb S hit
    omega

end Screening.Packing
