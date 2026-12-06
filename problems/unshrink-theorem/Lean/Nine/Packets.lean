import Nine.Basic
import Init.Data.Nat.Bitwise.Lemmas

namespace Nine

/-- The three packets specified by the two masks. An index selected by both goes
to the first packet, so the result partitions the odds for arbitrary masks. -/
def bags : Nat → Nat → Nat → List Nat × List Nat × List Nat
  | 0, _, _ => ([], [], [])
  | m+1, ma, mb =>
    let (a,b,c) := bags m ma mb
    let w := 2*m+1
    if ma.testBit m then (w::a,b,c)
    else if mb.testBit m then (a,w::b,c)
    else (a,b,w::c)

private theorem extendLeft (a b c ws : List Nat) (w : Nat)
    (h : (a++b++c).Perm ws) : ((w::a)++b++c).Perm (w::ws) :=
  h.cons w

private theorem extendMiddle (a b c ws : List Nat) (w : Nat)
    (h : (a++b++c).Perm ws) : (a++(w::b)++c).Perm (w::ws) := by
  simpa only [List.append_assoc, List.cons_append] using
    (List.perm_middle (a := w) (l₁ := a) (l₂ := b++c)).trans ((by
      simpa only [List.append_assoc] using h : (a++(b++c)).Perm ws).cons w)

private theorem extendRight (a b c ws : List Nat) (w : Nat)
    (h : (a++b++c).Perm ws) : (a++b++(w::c)).Perm (w::ws) :=
  List.perm_middle.trans (h.cons w)

theorem bags_perm (m ma mb : Nat) :
    ((bags m ma mb).1 ++ (bags m ma mb).2.1 ++ (bags m ma mb).2.2).Perm (odds m) := by
  induction m with
  | zero => simp [bags,odds]
  | succ m ih =>
    simp only [bags,odds]
    split
    · exact extendLeft _ _ _ _ _ ih
    · split
      · exact extendMiddle _ _ _ _ _ ih
      · exact extendRight _ _ _ _ _ ih

/-- The bit at `x*stride+y` records a distribution with first two sums x,y.
Use a stride greater than the weight total to avoid overlap between rows. -/
def reach (stride : Nat) : List Nat → Nat
  | [] => 1
  | w::ws =>
    let d := reach stride ws
    (d ||| (d <<< (w*stride))) ||| (d <<< w)

def packetBits (ws : List Nat) : Nat := reach (ws.sum+1) ws

private theorem reach_sound (stride : Nat) (ws : List Nat) (index : Nat)
    (hit : (reach stride ws).testBit index = true) :
    ∃ a b c : List Nat, (a++b++c).Perm ws ∧ index = a.sum*stride+b.sum := by
  induction ws generalizing index with
  | nil =>
    have h : index = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    exact ⟨[], [], [], by simp, by simpa using h⟩
  | cons w ws ih =>
    simp only [reach,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at hit
    rcases hit with ((h | ⟨hle,h⟩) | ⟨hle,h⟩)
    · obtain ⟨a,b,c,hp,he⟩ := ih _ h
      exact ⟨a,b,w::c,extendRight _ _ _ _ _ hp,he⟩
    · obtain ⟨a,b,c,hp,he⟩ := ih _ h
      exact ⟨w::a,b,c,extendLeft _ _ _ _ _ hp,by
        simp only [List.sum_cons,Nat.add_mul]
        omega⟩
    · obtain ⟨a,b,c,hp,he⟩ := ih _ h
      exact ⟨a,w::b,c,extendMiddle _ _ _ _ _ hp,by simp only [List.sum_cons]; omega⟩

theorem packet_sound (ws : List Nat) (x y z : Nat) (hs : x+y+z=ws.sum)
    (hb : (packetBits ws).testBit (x*(ws.sum+1)+y)=true) :
    Partition ws [x,y,z] := by
  obtain ⟨a,b,c,hp,he⟩ := reach_sound _ _ _ hb
  have hsum := hp.sum_eq
  simp only [List.sum_append] at hsum
  have hy : y < ws.sum+1 := by omega
  have hb' : b.sum < ws.sum+1 := by omega
  have hemod := congrArg (fun n => n % (ws.sum+1)) he
  simp only [Nat.mul_add_mod',Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hb'] at hemod
  have hediv := congrArg (fun n => n / (ws.sum+1)) he
  simp only [Nat.mul_comm _ (ws.sum+1),Nat.mul_add_div (Nat.succ_pos _),
    Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hb',Nat.add_zero] at hediv
  have hx' : x = a.sum := hediv
  have hy' : y = b.sum := hemod
  have hz' : z = c.sum := by omega
  refine ⟨[a,b,c], ?_, ?_⟩
  · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hp
  · simp [hx',hy',hz']

theorem join_bags (m ma mb : Nat) (t1 t2 t3 : List Nat)
    (h1 : Partition (bags m ma mb).1 t1)
    (h2 : Partition (bags m ma mb).2.1 t2)
    (h3 : Partition (bags m ma mb).2.2 t3) :
    Partition (odds m) (t1++t2++t3) := by
  obtain ⟨g1,hp1,hs1⟩ := h1
  obtain ⟨g2,hp2,hs2⟩ := h2
  obtain ⟨g3,hp3,hs3⟩ := h3
  refine ⟨g1++g2++g3, ?_, by simp only [List.map_append,hs1,hs2,hs3]⟩
  simp only [List.flatten_append]
  exact ((hp1.append hp2).append hp3).trans (bags_perm m ma mb)

end Nine
