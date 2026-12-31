import CutAtlas

/-! The certificate of a tree is unique. Its volume counts do not depend on a choice of perfect matching. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable {u v : Capsule}

theorem exhibit_entry (a : Optimal D.A 10) : ∃ u ∈ album, Exhibits D.A u.1 := by
  obtain ⟨x,s,d⟩ := cover_shelf D a
  have e := by_matching a s d
  rw [← album_all,List.mem_map] at s
  obtain ⟨u,b,rfl⟩ := s
  exact ⟨u,b,e⟩

theorem entry_tally (v : u ∈ album) (h : Exhibits D.A u.1) (m : ℕ) :
    tally D m=u.2.2.count m := by
  obtain ⟨P,r⟩ := h.2.2 D rfl
  obtain ⟨p,e⟩ := album_valid u v
  rw [e]
  exact tally_list P h.1 r p m

theorem invariant (a : Optimal D.A 10) (b : Optimal E.A 10)
    (t : CommonTree D E) (m : ℕ) : tally D m=tally E m := by
  obtain ⟨u,p,g⟩ := exhibit_entry a
  obtain ⟨v,q,h⟩ := exhibit_entry b
  have w := (same_tree_iff g h).mp t
  have d : u=v := List.inj_on_of_nodup_map album_nodup p q w
  rw [entry_tally p g,entry_tally q h,d]

def probe (l : List ℕ) (u : Capsule) := l.map (fun m => u.2.2.count m)

def Resolves (s : Finset ℕ) : Prop :=
  ∀ ⦃D E : World⦄, Optimal D.A 10 → Optimal E.A 10 →
    (∀ m ∈ s, tally D m=tally E m) → CommonTree D E

theorem resolves_of_nodup {l : List ℕ} (d : (album.map (probe l)).Nodup) :
    Resolves l.toFinset := by
  intro D E a b eq
  obtain ⟨u,p,g⟩ := exhibit_entry a
  obtain ⟨v,q,h⟩ := exhibit_entry b
  have w : probe l u=probe l v := by
    apply List.map_inj_left.mpr
    intro m z
    rw [← entry_tally p g,← entry_tally q h]
    exact eq m (List.mem_toFinset.mpr z)
  exact (same_tree_iff g h).mpr (congrArg Prod.fst (List.inj_on_of_nodup_map d p q w))

theorem resolves_iff {s : Finset ℕ} (r : Resolves s)
    (a : Optimal D.A 10) (b : Optimal E.A 10) :
    CommonTree D E ↔ ∀ m ∈ s, tally D m=tally E m :=
  ⟨fun t m _ => invariant a b t m,r a b⟩

end Sections
end Hex.Honey.Books
