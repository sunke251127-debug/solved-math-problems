import PortCore
/-! Numeric mode checks. A weak use of a terminal cannot be promoted to
a strong use just because both records mention the same private student. -/
namespace Screening.Ports
open Finset
variable {K J : Type} (g h : Scheme K J) (s t : Status K J) (p q : K × J)

def special (g : Scheme K J) (s : Status K J) (p : K × J) : Prop :=
    p ∈ s.P ∧ g.u p ∈ s.U

def modes (g : Scheme K J) (s : Status K J) (p : K × J) (w b x : ℕ) : Prop :=
    p ∈ s.P ∧ ((g.v p ∈ s.V ∧ x=w) ∨ (p.1 ∈ s.D ∧ x=b))

def closed (g : Scheme K J) (s : Status K J) :=
   ∀ p ∈ s.P, g.u p ∈ s.U → g.v p ∉ s.V ∧ p.1 ∉ s.D

theorem internalModes {w b a T : ℕ} (hw : a+w ≥ T) (hb : a+b ≥ T) :
    closed g s ↔ ¬∃ p x, special g s p ∧ modes g s p w b x ∧ a+x ≥ T := by
  constructor
  · rintro H ⟨p,x,⟨r,y⟩,⟨_,z⟩,_⟩
    obtain ⟨u,v⟩ := H p r y
    exact z.elim (fun q => u q.1) (fun q => v q.1)
  · intro H p r y
    exact ⟨fun z => H ⟨p,w,⟨r,y⟩,⟨r,Or.inl ⟨z,rfl⟩⟩,hw⟩,
           fun z => H ⟨p,b,⟨r,y⟩,⟨r,Or.inr ⟨z,rfl⟩⟩,hb⟩⟩

theorem oneMode {T b : ℕ} (ht : 5 ≤ T) (hb : T ≤ 3+b) :
    (∃ y, modes h t q 1 b y ∧ 3+y ≥ T) ↔ active t q := by
  constructor
  · rintro ⟨y,⟨a,z⟩,u⟩
    rcases z with ⟨_,rfl⟩|⟨d,rfl⟩
    · omega
    · exact ⟨a,d⟩
  · rintro ⟨a,d⟩
    exact ⟨b,⟨a,Or.inr ⟨d,rfl⟩⟩,hb⟩

theorem twoModes {T : ℕ} (ht : 7 ≤ T) :
    (∃ x y, modes g s p 2 3 x ∧ modes h t q (T-6) (T-5) y ∧ x+2+y ≥ T) ↔
     active s p ∧ active t q := by
  constructor
  · rintro ⟨x,y,⟨a,z⟩,⟨b,d⟩,u⟩
    rcases z with ⟨_,rfl⟩|⟨l,rfl⟩ <;> rcases d with ⟨_,rfl⟩|⟨r,rfl⟩
    · omega
    · omega
    · omega
    · exact ⟨⟨a,l⟩,b,r⟩
  · rintro ⟨⟨a,l⟩,b,r⟩
    exact ⟨3,T-5,⟨a,Or.inr ⟨l,rfl⟩⟩,⟨b,Or.inr ⟨r,rfl⟩⟩,by omega⟩

/-- The unit-length padding starts late or ends early enough to make
even the prefix of an interrupted route safe in the negative example. -/
theorem padding {T : ℕ} (ht : 7 ≤ T) :
    2+2+(T-5)<T ∧ 3+2+(T-6)<T ∧ 5+(T-6)<T ∧ 4+(T-3) ≥ T ∧
    6+1+(T-7)=T ∧ 2+1+(T-3)=T ∧ 5+1+(T-6)=T ∧
    1+(T-2)<T ∧ (T≥8 → 6+1<T) := by omega

end Screening.Ports
