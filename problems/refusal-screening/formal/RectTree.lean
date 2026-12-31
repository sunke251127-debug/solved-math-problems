import RectBinary
import RectTools
namespace Screening.Rect

variable {a p b i h : ℕ} {L : F} {A : Test}

theorem fromSeq (ip : 1≤i) (u : Seq a i L A) : Play a a i L A := by
  induction a generalizing A i L with
  | zero => exact u.resolve_left (by omega)
  | succ a ih =>
    rcases u with v|v|⟨x,hx,y,n⟩
    · omega
    · exact done v _ _ _ _
    · refine ⟨{x},by simpa,a,by simp [Nat.add_comm],?_⟩
      intro R r k
      have er : L \ {x} = L.erase x := by ext d; simp; grind
      rw [er]
      by_cases b : x ∈ R
      · have eq : R={x} := by ext y; simp; grind
        subst R
        rw [Finset.card_singleton] at k ⊢
        exact ih (by omega) n
      · have eq : R=∅ := by ext y; simp; grind
        subst R
        simpa using ih ip y

theorem tree (i h : ℕ) (ip : 1≤i) (avoid : F) :
    ∃ L A, Disjoint L avoid ∧ Binary L A ∧ Hard i h L A ∧ Seq (i-1+h) i L A := by
  induction i, ip using Nat.le_induction generalizing h avoid with
  | base =>
    obtain ⟨L,d,e⟩ := choose avoid h
    subst h
    exact ⟨L,_,d,binaryBase L,.one (binaryBase L).law (fun _ sub => Finset.card_le_card sub),
        by simpa using seqBase L⟩
  | succ i pos ni =>
    induction h generalizing avoid with
    | zero =>
      refine ⟨∅,_,by simp,binaryBase ∅,.zero (binaryBase ∅).law,?_⟩
      cases (i+1-1+0) with
      | zero => exact Or.inr (by simp)
      | succ a => exact Or.inr (Or.inl (by simp))
    | succ h yh =>
      obtain ⟨U,Y,d,y,hy,py⟩ := yh avoid
      obtain ⟨V,Z,e,z,hz,pz⟩ := ni (h+1) (U ∪ avoid)
      obtain ⟨x,w⟩ := fresh (U ∪ V ∪ avoid)
      have u : x ∉ U := by grind
      have v : x ∉ V := by grind
      rw [Finset.disjoint_left] at d e
      have s : Disjoint U V := by rw [Finset.disjoint_left]; grind
      have r := binaryMix y z u v
      refine ⟨insert x (U ∪ V),_,by rw [Finset.disjoint_left]; grind,r,?_,?_⟩
      · obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
        exact .node r.law (binarySplit y z u v s) hy hz
      · rw [show i+1-1+(h+1)=(i+1-1+h)+1 by omega]
        rw [show i-1+(h+1)=i+1-1+h by omega] at pz
        refine Or.inr (Or.inr ⟨x,by simp,py.change (by grind) ?_,?_⟩)
        · intro P N c
          unfold pay mix
          exact ⟨Or.inr (y.law.mono (by grind) (by grind) c),Or.inl (by simp)⟩
        · rw [show i+1-1=i by omega] at py ⊢
          rw [show i+1-1=i by omega] at pz
          apply pz.change (by grind)
          intro P N c
          unfold pay mix
          exact ⟨Or.inl (by simp),Or.inr (z.law.mono (by grind) (by grind) c)⟩

/-- A single binary example simultaneously attains every batch limit. -/
theorem exactCover (ip : 1≤i) (hp : 1≤h) :
    ∃ L A, Binary L A ∧ Seq (i-1+h) i L A ∧
      (∀ a, Seq a i L A → i-1+h ≤ a) ∧
      ∀ p b, Play p b i L A ↔ Rec p b i h := by
  obtain ⟨L,A,_,bin,ha,seq⟩ := tree i h ip ∅
  refine ⟨L,A,bin,seq,?_,fun p b => ⟨coverLower ip ha,coverUpper bin.law ip seq⟩⟩
  intro a u
  have := depth (coverLower ip ha (fromSeq ip u)) ip hp
  omega


/-- Every system at that sequential optimum, under the monotonicity and
per-coordinate zero alternative laws used in the paper. -/
def AllCovered (i h p b : ℕ) : Prop :=
  ∀ L A, Law A → Seq (i-1+h) i L A →
    (∀ a, Seq a i L A → i-1+h ≤ a) → Play p b i L A

theorem minimaxCover (ip : 1 ≤ i) (hp : 1 ≤ h) (p b : ℕ) :
    AllCovered i h p b ↔ Rec p b i h := by
  constructor
  · intro w
    obtain ⟨L,A,bin,seq,best,ext⟩ := exactCover ip hp
    exact (ext p b).mp (w L A bin.law seq best)
  · intro recu _ _ ok seq _
    exact coverUpper ok ip seq recu

theorem dual (ip : 1 ≤ i) (hp : 1 ≤ h) (p b : ℕ) :
    AllCovered i h p b ↔ AllCovered h i p b := by
  rw [minimaxCover ip hp,minimaxCover hp ip,symmetricRec p b i h]

end Screening.Rect
