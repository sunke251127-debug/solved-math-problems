import OutpostBudget

/-! Any directed histogram allows at most two different completions. Distinct completions force a prescribed fourth entry. The normalized sum ten, corresponding to order 42, cannot occur. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {M N Z W : Multiset ℕ} {R : ℕ → ℕ}

theorem Rail.remaining (f : Rail h a b R M Z) (g : Rail h c b R N Z)
    (r : h%35=14) (e : a<c) :
    b<a+c ∧ Z={b,h-(b-a),h-(b-c),2*b+14} := by
  have := f.range b f.live
  obtain ⟨w,m,t,p⟩ := shown_four f.size f.total f.range f.live f.last g.last
    (f.distinct r) (g.distinct r) (by have := g.lt;omega)
  have := f.balance g r e
  have := g.lt
  exact ⟨by omega,by rw [p,show w=2*b+14 by omega]⟩

theorem Rail.avoid (f : Rail h a b R M Z) (g : Rail h c b R N Z)
    (r : h%35=14) (e : a<c) : h≠364 := by
  have := (f.remaining g r e).1
  have := f.balance g r e
  have := f.min
  have := f.grid
  have := g.grid
  have := g.mark
  have := g.lt
  omega

theorem Passage.limit (f : Passage h R M Z) (g : Passage h R N Z)
    (p : Passage h R W Z) (r : h%35=14) (n : M≠N) : W=M ∨ W=N := by
  by_cases e : W=M
  · exact .inl e
  obtain ⟨a,b,f⟩ := f
  obtain ⟨c,d,g⟩ := g
  obtain ⟨x,y,p⟩ := p
  obtain ⟨rfl,t⟩ := f.switch g r n
  obtain ⟨rfl,v⟩ := f.switch p r (Ne.symm e)
  exact .inr (by rw [p.restore,g.restore,show x=c by omega])

theorem Passage.change (f : Passage h R M Z) (g : Passage h R N Z)
    (r : h%35=14) (n : M≠N) :
    h≠364 ∧ ∃ a c b, 70≤a ∧ a<c ∧ c<b ∧ b<a+c ∧
      a%35=0 ∧ c%35=0 ∧ b%35=0 ∧ a+b+c+14=h ∧ Z={b,h-(b-a),h-(b-c),2*b+14} := by
  obtain ⟨a,b,f⟩ := f
  obtain ⟨c,d,g⟩ := g
  obtain ⟨rfl,t⟩ := f.switch g r n
  rcases lt_trichotomy a c with e|e|e
  · have u := f.remaining g r e
    exact ⟨f.avoid g r e,a,c,_,f.min,e,g.lt,u.1,f.grid,g.grid,f.mark,t,u.2⟩
  · exact False.elim (n (by rw [f.restore,g.restore,e]))
  have u := g.remaining f r e
  exact ⟨g.avoid f r e,c,a,_,g.min,e,f.lt,u.1,g.grid,f.grid,f.mark,by omega,u.2⟩

end Shores.Delta
end Hex.Honey
