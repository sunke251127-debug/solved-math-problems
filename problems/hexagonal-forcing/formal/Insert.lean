import Tile

namespace Hex.Honey.Tile
variable {n m d : ℕ} {o : Pt} (T : Tile 35 n m d 4)

def lock (v : V) := T.cap v ∧ Live T.inside v

theorem insert35 (w : T.Checked true o) (pos : 0<o.1) (st : T.inlet)
    (mk : T.matched 0) (ce : T.clear) :
    Module35 T.patch T.lock o := by
  classical
  have a := T.upper w (fun _ => mk)
  have b : gate true = (fun f => f (B 0)=true) := by funext; simp [gate]
  rw [b] at a
  have mat : T.patch.M 0 0 := ⟨_,mk⟩
  have pm := T.toMesh.physical w.order.valid
  refine ⟨T.toLayout.shell w.positive w.shell,pm,a,T.lower w _ ?_,?_,?_,
    T.last w.wall,mat,⟨_,w.paired⟩,pos⟩
  · rintro v ⟨s,l⟩
    unfold cap at s
    rw [s]
    exact ⟨l,ce.1⟩
  · refine ⟨⟨rfl,black (pm.adjacent _ _ mat)⟩,?_⟩
    intro f hf
    obtain ⟨g,gv,eq⟩ := T.toQuotientData.read w.order _ hf
    let z := fun i => if i=T.block (B 0) then false else g i
    have new : T.links.Valid z := by
      intro j
      by_cases u : T.links.src j=T.block (B 0)
      · simp [z,u]
      · simp only [z,if_neg u,if_neg (ce.2 j)]
        exact gv j
    let g' := fun v => if T.lock v then false else f v
    refine ⟨g',?_,if_pos ⟨rfl,black (pm.adjacent _ _ mat)⟩,?_,fun _ hv => if_neg hv⟩
    · apply (T.toQuotientData.write w.order new).eqOn pm
      intro v hv
      change Live T.inside v at hv
      simp [g',lock,cap,hv,z,eq v hv]
    · by_cases e : T.lock (B o) <;> simp [g',e]
  · refine ⟨?_,?_⟩
    · change T.inside (0+x)
      rw [zero_add]
      exact ⟨_,st.1⟩
    · rintro _ ⟨j,rfl⟩
      simpa using st.2 j
end Hex.Honey.Tile
