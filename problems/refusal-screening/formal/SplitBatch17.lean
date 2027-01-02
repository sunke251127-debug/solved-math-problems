import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b61_31 : Passed (side (low (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .c .d false) :=
  ⟨(c .c .a (s .d (s .d o (s .d o o)) (s .d (s .d o o) (e .a .d (s .d o o) (e .a .d o o)))) (s .c (s
    .c (s .c o (s .c o o)) (s .c (s .c o o) (s .c o o))) (s .c (s .c (s .c o (s .c o o)) (s .c (s
    .c o o) (s .c o o))) (s .d (s .d (s .c o o) (s .d o o)) (s .d (s .d o o) (s .d o o)))))), by decide +kernel⟩

theorem b61_32 : Passed (side (low (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .d .c true) :=
  ⟨(s .d (s .c (s .c o o) (s .c o (e .a .c o (e .a .c o o)))) (s .d (s .c (e .b .c o o) (e .a .c o (e
    .a .c o o))) (s .d (e .a .c (e .b .d o o) (s .c (e .b .c o o) (e .a .c o o))) (e .a .d (e .b
    .d o (e .b .e o o)) (e .a .c (e .b .e o o) (e .a .c (e .b .e o o) (e .a .e (e .b .e o o)
    o))))))), by decide +kernel⟩

theorem b61_33 : Passed (low (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) :=
  ⟨(c .d .c (s .d (s .c o (s .c o (e .a .c (s .c o o) o))) (s .d (e .a .c (s .c o (s .c o o)) o) (e
    .a .d (s .c o o) (e .a .c (s .c o o) (e .a .d o o))))) (s .d (s .c o (e .a .c o (e .a .c o
    o))) (s .d (e .a .c (s .c o o) (e .a .c o o)) (e .a .d (e .b .d (s .b o o) (e .b .e (s .d o o)
    (s .d (s .b o o) o))) (e .a .c (e .b .e o (s .b o o)) (e .a .c (e .b .e o (s .b o o)) (e .a .e
    (e .b .e o (s .b o o)) (s .b o o)))))))), by decide +kernel⟩

theorem b61_34 : Passed (low (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) :=
  ⟨(c .d .c (s .d (s .c o (s .c o (e .a .c (s .c o o) o))) (e .a .d (s .c o (s .c o o)) (e .a .c (s
    .c o (s .c o o)) (e .a .d o o)))) (s .d (e .a .c (s .c o o) (e .a .c o o)) (e .a .d (e .b .d
    (s .b o o) (s .b (s .c o o) (e .b .e (s .d o o) (s .d o o)))) (e .a .c (s .b o (e .b .e o o))
    (e .a .c (s .b o (e .b .e o o)) (e .b .e (e .a .e o o) (s .b o o))))))), by decide +kernel⟩

theorem b61_35 : Passed (low (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) :=
  ⟨(c .d .c (s .d (s .c o (e .a .c (s .c o (s .c o o)) o)) (e .a .d (s .c o (s .c o o)) (e .a .c (s
    .c o (s .c o o)) (e .a .d o o)))) (c .a .c (e .b .d o o) (c .a .d (c .b .d (s .b (s .c o o) (s
    .b (s .c o o) o)) (e .d .e (e .b .e o o) (s .d o (s .d o o)))) (e .a .c (e .b .e o (s .b o o))
    (e .a .e (e .b .e o (s .b o o)) (s .b o o)))))), by decide +kernel⟩

theorem b61_36 : Passed (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .c .a false) :=
  ⟨o, by decide +kernel⟩

theorem b61_37 : Passed (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .e .a false) :=
  ⟨(e .b .d o (e .a .b o o)), by decide +kernel⟩

theorem b61_38 : Passed (side (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .f .a false) :=
  ⟨(e .b .d (e .a .d o o) (s .b o (e .a .b o o))), by decide +kernel⟩

theorem b61_39 : Passed (low (side (side (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .a .f true) .d .a false) .d) :=
  ⟨(e .b .d o (s .b o o)), by decide +kernel⟩

theorem b61_40 : Passed (side (side (high (side (side (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .a .f true) .d .a false) .d) .d .b false) .d .a false) :=
  ⟨(s .d o (e .d .f o o)), by decide +kernel⟩

theorem b61_41 : Passed (side (side (high (side (side (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .a .f true) .d .a false) .d) .d .b false) .a .d false) :=
  ⟨(s .b (s .c o (s .c o (e .c .e o o))) (s .b (s .c o (e .c .e o (s .c o o))) (e .b .e (s .d o (e .d
    .f o o)) (s .d (s .b o (e .b .e o o)) (e .b .f (e .d .f o o) (s .b o o)))))), by decide +kernel⟩

theorem b61_42 : Passed (side (high (side (side (side (side (side (high (high (high (high (side (side (high (high (test .even true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .a .f true) .d .a false) .d) .b .d false) :=
  ⟨(s .d (e .b .d o (s .b o o)) (e .d .e (e .b .e o (s .b o o)) (s .d (s .b o o) (s .d o (e .d .f o
    o))))), by decide +kernel⟩

end Screening.Split.Packet
