import MaskedMinimum

/-! Two finite tables suffice for the one-sided bound. The first
does not charge the input. The second also freezes an inactive output. -/
namespace Hex.Frontier
open Finset
variable {m a k z : ℕ} {i o : Fin m} {R : Matrix m} {b : Bool} {rows : List (Row m)}

def simple (R : Matrix m) (o : Fin m) (b : Bool) : Prop :=
  ∀ j : Fin m, (R.side o (!b)).testBit j.val=false

theorem quiet (h : R.legal) (e : simple R o b) (v) (w : dir R.rel o (!b) v) : v=o := by
  cases b
  · change R.rel o v at w
    rcases w with rfl|w
    · rfl
    exact (Bool.false_ne_true ((e v).symm.trans w)).elim
  · change R.rel v o at w
    rcases w with rfl|w
    · rfl
    have a : (R.down o).testBit v.val=true := (h.2 v o).1.symm.trans w
    exact (Bool.false_ne_true ((e v).symm.trans a)).elim

def absent (x : Fin m) := omitMask (fullMask m) (2^x.val)
def neither (i o : Fin m) := omitMask (absent i) (2^o.val)

theorem excludes (i : Fin m) : i ∉ decode m (absent i) := by
  simp [absent,omit_bits]

theorem other_fixed (i o : Fin m) : i ∉ decode m (neither i o) ∧ o ∉ decode m (neither i o) := by
  simp [neither,absent,omit_bits]

theorem weaken_at {X Y} (h : R.legal) (e : simple R o b)
    (a : Floor R (fullMask m) (absent i) k X=true)
    (p : Floor R (absent o) (neither i o) k Y=true)
    {f} (w : OrderStates R.rel f) {S : Finset (Fin m)} (z : S.card < k) :
    ∃ g, OrderStates R.rel g ∧ (∀ u ∈ S, g u=f u) ∧
      g i=f i ∧ (g o=b → f o=b) ∧ g ≠ f := by
  by_cases y : f o=b
  · obtain ⟨g,t,s,u,n⟩ := alternative h a w (by simp) z
    exact ⟨g,t,s,u _ (excludes i),fun _ => y,n⟩
  have an : ∀ u ∉ decode m (absent o), ∀ v, dir R.rel u (f u) v → v=u := by
    intro u no
    have m : u=o := by simpa [absent,omit_bits] using no
    subst u
    rw [show f o=(!b) from (by decide : ∀ a b : Bool, a ≠ b → a=(!b)) _ _ y]
    exact quiet h e
  obtain ⟨g,t,s,u,n⟩ := alternative h p w an z
  obtain ⟨u1,u2⟩ := other_fixed i o
  exact ⟨g,t,s,u _ u1,fun t => (u _ u2).symm.trans t,n⟩

theorem relax {f} (h : R.legal) (e : simple R i b) (w : OrderStates R.rel f) :
    OrderStates R.rel (fun v => if v=i then !b else f v) := by
  intro u v r y
  change (if u=i then !b else f u)=true at y
  change (if v=i then !b else f v)=true
  by_cases p : u=i
  · subst u
    rw [if_pos rfl] at y
    have z := quiet h e v (by simp only [dir,y,if_true];exact r)
    rwa [if_pos z]
  rw [if_neg p] at y
  by_cases q : v=i
  · subst v
    rw [if_pos rfl]
    by_contra n
    exact p (quiet h e u (by simp only [dir,if_neg n];exact r))
  rw [if_neg q]
  exact w _ _ r y

end Hex.Frontier
