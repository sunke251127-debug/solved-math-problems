import Patterns.WindowMinimum

/-! If weight zero is allowed, the upper length bound can be dropped.
The long end has the same minimum at every length when it is needed. -/

noncomputable section
namespace Patterns.Weighted.Window.Box

variable (q : Box)

def accepts (w : Family) : Prop :=
  w.base=q.base ∧ w.start=q.start ∧ q.lo ≤ w.a+w.b ∧
    (w.a+w.b ≤ q.hi ∨ q.l=0) ∧ q.l ≤ w.z ∧ w.z ≤ q.u

theorem accepts_of_contains (w : Family) (h : q.contains w) : q.accepts w :=
  ⟨h.1,h.2.1,h.2.2.1,Or.inl h.2.2.2.1,h.2.2.2.2⟩

theorem far_zero (hl : q.l=0) (hb : q.base=true) (hs : q.start=true)
    (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    q.far.best useDegree K = q.factor useDegree K := by
  have heq := hb.trans hs.symm
  have h (k : ℕ) (hk : 1 ≤ k) :
      column q.far.model (q.far.correction useDegree) k = q.factor useDegree k := by
    have hv : q.far.model.z = 0 := hl
    rw [q.plain_formula _ q.far_mem heq useDegree k hk]
    simp [plainSize,hv,zero_pow (by omega : k≠0)]
  rw [Family.best,cutoff,h K hK,h (K+1) (by omega),min_eq_left (q.factor_next _ _)]

theorem open_le (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K)
    (w : Family) (hw : q.accepts w) : q.best useDegree K ≤ w.best useDegree K := by
  rcases hw with ⟨hb,hs,hp,hp',hl,hu⟩
  rcases hp' with hp'|h0
  · exact q.le_best useDegree K hK w ⟨hb,hs,hp,hp',hl,hu⟩
  · let t := { q with hi := w.a+w.b, ordered := hp }
    have hh := t.le_best useDegree K hK w ⟨hb,hs,hp,le_rfl,hl,hu⟩
    suffices he : q.best useDegree K = t.best useDegree K by exact he.trans_le hh
    change (if q.two useDegree K then min ((q.near K).best useDegree K)
      (q.far.best useDegree K) else (q.near K).best useDegree K) =
      (if q.two useDegree K then min ((q.near K).best useDegree K)
      (t.far.best useDegree K) else (q.near K).best useDegree K)
    split
    · rename_i h
      rw [q.far_zero h0 h.1 h.2.1 _ _ hK,t.far_zero h0 h.1 h.2.1 _ _ hK]
      rfl
    · rfl

end Patterns.Weighted.Window.Box
