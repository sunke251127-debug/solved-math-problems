import Page12
import NonaCount

/-! A list with no congruent pair is a catalogue when it covers a congruence-stable class. Filtering does not require a second separation proof. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


variable {P Q : Finset Pt → Prop}

def Stable (P : Finset Pt → Prop) : Prop := ∀ {A B}, Congruent A B → P A → P B

structure Roster (P : Finset Pt → Prop) (Z : Stock) : Prop where
  valid : ∀ E ∈ Z, P E.toFinset
  apart : Z.Pairwise Distinct
  cover : ∀ A, P A → Within Z A

theorem Roster.catalogue (a : Roster P Z) (h : Stable P) :
    Represents P (fun i : Fin Z.length => (Z.get i).toFinset) := by
  refine separated_complete h (fun i => a.valid _ (List.get_mem _ i)) ?_ ?_
  · intro i j e
    have c := List.pairwise_iff_get.mp a.apart
    rcases lt_trichotomy i j with m|m|m
    · exact (c i j m e).elim
    · exact m
    exact (c j i m e.symm).elim
  intro A x
  obtain ⟨E,i,g⟩ := a.cover A x
  obtain ⟨j,rfl⟩ := List.get_of_mem i
  exact ⟨j,g⟩

theorem Roster.number (a : Roster P Z) (s : Stable P) (e : Z.length=n) : CountsClasses P n := by
  subst n
  exact ⟨_,a.catalogue s⟩

theorem Roster.select (a : Roster P Z) (s : Stable P) (t : Stable Q)
    {f : List Pt → Bool} (v : ∀ E ∈ Z, f E=true ↔ Q E.toFinset)
    (e : (Z.filter f).length=n) : CountsClasses (fun A => P A ∧ Q A) n := by
  have u : Roster (fun A => P A ∧ Q A) (Z.filter f) := by
    refine ⟨?_,List.Pairwise.filter _ a.apart,?_⟩
    · intro E i
      obtain ⟨m,b⟩ := List.mem_filter.mp i
      exact ⟨a.valid _ m,(v _ m).mp b⟩
    intro A h
    obtain ⟨E,i,y⟩ := a.cover A h.1
    exact ⟨E,List.mem_filter.mpr ⟨i,(v E i).mpr (t y.symm h.2)⟩,y⟩
  exact u.number (fun g x => ⟨s g x.1,t g x.2⟩) e

structure Complete (Z : Stock) (v : Tally) : Prop where
  roster : Roster (Class12 .middle8) Z
  census : Measured Z v

theorem complete12 {W : List Page} (w : ∀ p ∈ W, Good p)
    (z : (W.map Page.base).Nodup) (c : ∀ A, Class12 .middle8 A → Within (W.flatMap Page.stock) A) :
    Complete (W.flatMap Page.stock) (total (W.map Page.score)) := by
  refine ⟨⟨?_,all_separate w z,c⟩,total_stats _ _ _ (fun p m => (w p m).stats)⟩
  intro E m
  obtain ⟨p,i,l⟩ := List.mem_flatMap.mp m
  exact ((w p i).anchor _ l).classify

end Saddle
end Grow
end Hex.Honey
