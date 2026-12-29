import LightSignals

/-! Peeling with a factor for each deleted region. The sharp
comparison passes in both directions. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


structure Trunk (r : D.Area) : Prop where
  sep : D.Separated
  binary : D.Binary
  total : ∀ t, (∑ i ∈ D.adjacentAreas t, D.valence i t)=1
  pass : ∀ i, i ≠ r → D.CanPass i

theorem scale_receive (S : Finset D.Area) (t : D.Gate) (P : D.WeightFn) (m : ℕ) (x : Vec) :
    D.receiveSum S t P (times m x)=m*D.receiveSum S t P x := by
  rw [receiveSum,receiveSum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [receive,receive,times_get]
  ring

theorem aligned_step (a : D.Trunk r) (z : D.AlignedEnds S d)
    (p : t ∈ D.joint i) (g : D.freeEnds (S.erase i)=insert t W)
    (f : D.freeEnds S=W ∪ (D.joint i).erase t)
    (l : 0<w.length) (e : D.valence i t=1 ↔ w.odd=true) :
    D.AlignedEnds (S.erase i) (Function.update d t w) := by
  intro j y u q b
  obtain ⟨o,h⟩ := mem_erase.mp y
  rw [g,mem_insert] at b
  by_cases v : u=t
  · subst u
    rw [Function.update_self]
    have n := a.total t
    rw [D.neighbours_of a.binary p q o.symm,sum_pair o.symm] at n
    rw [← e]
    exact ⟨l,by omega⟩
  rw [Function.update_of_ne v]
  exact z _ h _ q (f.symm ▸ mem_union_left _ (b.resolve_left v))

def Attains (x y : ℕ) (P : Prop) := y ≤ x ∧ (x=y ↔ P)

theorem Attains.multiply {a b x y z : ℕ} {P Q : Prop}
    (l : Attains x (a*y) P) (r : Attains y (b*z) Q) (p : 0<a) :
    Attains x (a*b*z) (P ∧ Q) := by
  rw [mul_assoc]
  have m := Nat.mul_le_mul_left a r.1
  refine ⟨m.trans l.1,⟨fun h => ?_,fun ⟨u,v⟩ => by rw [l.2.mpr u,r.2.mpr v]⟩⟩
  have := l.1
  exact ⟨l.2.mp (by omega),r.2.mp (Nat.eq_of_mul_eq_mul_left p (by omega))⟩

theorem Attains.replace {x y : ℕ} {P Q : Prop} (l : Attains x y P) (e : P ↔ Q) :
    Attains x y Q := ⟨l.1,l.2.trans e⟩

theorem trunk_step (a : D.Trunk r) (m : i ∈ S) (y : i ≠ r) (l : D.ties S i={t})
    (z : D.AlignedEnds S d) :
    ∃ d', D.AlignedEnds (S.erase i) d' ∧ D.treeLength (S.erase i) d'=D.treeLength S d ∧
      Attains (D.value S d) (2^D.fee i*D.value (S.erase i) d') (D.BestLight i) := by
  obtain ⟨W,b,f,g⟩ := D.cut_binary a.binary m l
  have p := (D.in_ties.mp (show t ∈ D.ties S i by simp [l])).1
  have u : D.InOrder i t d := fun v n => z _ m _ (mem_erase.mp n).2
    (f.symm ▸ mem_union_right W n)
  obtain ⟨w,e,v,s⟩ := a.pass i y t p d u
  have h : t ∉ W := fun c => disjoint_left.mp b c p
  have k : 0 < w.length := by unfold Sends at e;omega
  refine ⟨Function.update d t w,D.aligned_step a z p g f k v,
    D.next_length m h b f g e,?_⟩
  rw [D.peel_value m l b f g,D.new_value h g,← D.scale_receive]
  have c : t ∈ D.freeEnds (S.erase i) := g.symm ▸ mem_insert_self t W
  obtain ⟨q,x⟩ := D.strict_collect a.sep c (D.weights d W)
    (D.weights_pos d W) (D.weights_fixed d h) s.lower
  exact ⟨q,x.trans s.equal⟩

theorem trunk_reduce (a : D.Trunk r) (tree : D.BalTree S) (m : r ∈ S)
    (z : D.AlignedEnds S d) :
    ∃ d', D.AlignedEnds {r} d' ∧ D.treeLength {r} d'=D.treeLength S d ∧
      Attains (D.value S d) (2^(∑ i ∈ S.erase r, D.fee i)*D.value {r} d')
        (∀ i ∈ S, i ≠ r → D.BestLight i) := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    rcases le_or_gt S.card 1 with p|p
    · have h : S={r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by simpa using p)).symm
      subst S
      refine ⟨d,z,rfl,?_⟩
      simp [Attains]
    obtain ⟨i,e,g,t,l⟩ := D.pick_except tree p r
    obtain ⟨d₁,v,h,y⟩ := D.trunk_step a e g l z
    obtain ⟨d₂,v',h',y'⟩ := ih _ (erase_ssubset e) (D.balanced_delete a.binary tree e l)
      (mem_erase.mpr ⟨g.symm,m⟩) v
    refine ⟨d₂,v',h'.trans h,?_⟩
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨g,e⟩ : i ∈ S.erase r),erase_right_comm,pow_add]
    apply (y.multiply y' (by positivity)).replace
    refine ⟨?_,fun c => ⟨c _ e g,fun _ b => c _ (mem_erase.mp b).2⟩⟩
    rintro ⟨f,q⟩ j w n
    by_cases u : j=i
    · exact u.symm ▸ f
    exact q _ (mem_erase.mpr ⟨u,w⟩) n

end Hex.Honey.World
