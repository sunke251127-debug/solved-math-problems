import RectSeq

namespace Screening.Rect
open scoped Classical

variable {a p b i j h q x : ℕ} {L G Q R S : F} {A B : Test}

theorem emptyFront (w : Play p q i L A) : Front p q i L A ∅ := by
  refine ⟨by simp,?_⟩
  intro R r _
  have eq : R=∅ := by simpa using r
  subst R
  rw [show pay A ∅ ∅ = A by funext P N; simp [pay]]
  simpa using w

theorem makeFront
    (ih : ∀ i h L A, 1≤i → Law A → Seq (i-1+h) i L A → Rec p q i h → Play p q i L A)
    (ok : Law A) (u : Seq (i-1+h) i L A) :
    ∃ Q, Q.card ≤ heavy (Rec p q) i h ∧ Front p q i L A Q := by
  induction i generalizing h L A with
  | zero =>
    refine ⟨∅,by simp,by simp [Front]⟩
  | succ i ni =>
    induction h generalizing L A with
    | zero =>
      exact ⟨∅,by simp,emptyFront (done (short ok u (by omega)) _ _ _ _)⟩
    | succ h yi =>
      by_cases l : Rec p q (i+1) (h+1)
      · exact ⟨∅,by simp,emptyFront (ih _ _ _ _ (by omega) ok u l)⟩
      rw [show i+1-1+(h+1)=i+h+1 by omega,Seq] at u
      rcases u with r|r|⟨x,hx,y,n⟩
      · omega
      · exact ⟨∅,by simp,emptyFront (done r _ _ _ _)⟩
      · rw [show i+1-1=i by omega] at n
        obtain ⟨G,lg,fg⟩ := yi (ok.paid {x} ∅) (by simpa using y)
        have nseq : Seq (i-1+(h+1)) i (L.erase x) (pay A {x} {x}) := by
          cases i with
          | zero => cases h <;> exact Or.inl rfl
          | succ i => rwa [show i+1-1+(h+1)=i+1+h by omega]
        obtain ⟨S,ls,fs⟩ := ni (h:=h+1) (ok.paid _ _) nseq
        refine ⟨_,?_,combineFront ok hx fg fs⟩
        have le := Finset.card_insert_le x (G ∪ S)
        have su := Finset.card_union_le G S
        rw [heavy,if_neg l]
        omega

theorem coverUpper (ok : Law A) (pos : 1≤i) (u : Seq (i-1+h) i L A)
    (v : Rec p b i h) : Play p b i L A := by
  induction p generalizing b i h A L with
  | zero =>
    have h0 := v.resolve_left (by omega)
    exact short ok u (by omega)
  | succ p ih =>
    obtain ⟨q,w⟩ := v
    have step : ∀ i h L A, 1≤i → Law A → Seq (i-1+h) i L A → Rec p q i h → Play p q i L A :=
      fun _ _ _ _ ip o y z => ih o ip y z
    obtain ⟨Q,g,sub,t⟩ := makeFront step ok u
    exact ⟨Q,sub,q,by omega,t⟩

end Screening.Rect
