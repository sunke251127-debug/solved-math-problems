import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b51_23 : Passed (side (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .f .d false) .a .c false) .d .a true) :=
  ⟨(e .e .f (s .d o o) (s .e (s .d o o) (s .e (s .d o o) (e .b .e (e .d .e o (s .d o o)) (s .d o
    o))))), by decide +kernel⟩

theorem b51_24 : Passed (low (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .f .d false) .c .a true) .c) :=
  ⟨(e .d .e (s .c o o) (s .d (s .c o o) (e .c .d (e .b .d o o) (s .c o o)))), by decide +kernel⟩

theorem b51_25 : Passed (high (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .f .d false) .c .a true) .c) :=
  ⟨(s .c (e .d .e o (e .c .d (e .b .d o o) o)) (e .e .f (e .c .f o (e .c .d o (s .c o o))) (e .d .e
    (s .c o o) (e .c .d o (s .c o o))))), by decide +kernel⟩

theorem b51_26 : Passed (low (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) :=
  ⟨(s .c (s .c (e .a .c (s .c o o) o) (s .d (e .b .c o o) (e .b .c (s .d o (e .c .d (e .a .d o (e .a
    .c o o)) (e .a .d o o))) (e .a .d o o)))) (e .a .c (s .d (s .c o (e .c .d o (s .c o o))) (e .d
    .e (e .c .e o (s .c o o)) (s .d (s .c o o) o))) (e .b .d (e .d .e (e .a .e o (e .a .d o (e .a
    .c o o))) (e .a .e o (e .a .c o o))) (e .a .e o (e .a .c o o))))), by decide +kernel⟩

theorem b51_27 : Passed (low (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) .d) :=
  ⟨(c .c .a (c .e .a (e .b .d (e .a .c o o) (e .a .c o o)) (e .b .d (e .d .e o o) o)) (e .d .e (s .c
    o (e .c .e o o)) (s .d (s .c o o) (e .b .d o o)))), by decide +kernel⟩

theorem b51_28 : Passed (low (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) .d) .d) :=
  ⟨(c .c .a (c .a .e (e .b .d (e .d .e o o) o) (e .b .d (e .a .c o o) (e .a .c o o))) (e .d .e (e .c
    .e o o) (e .b .d o o))), by decide +kernel⟩

theorem b51_29 : Passed (side (high (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) .d) .d) .c .a false) :=
  ⟨(e .b .d (e .e .f (e .c .f o o) o) (s .b (e .d .e (e .b .e o o) o) (e .e .f (e .c .f o o) o))), by decide +kernel⟩

theorem b51_30 : Passed (side (side (high (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) .d) .d) .a .c true) .d .a false) :=
  ⟨(e .b .d (s .d (e .d .e o o) (e .e .f o o)) (e .b .e (e .e .f o o) o)), by decide +kernel⟩

theorem b51_31 : Passed (side (side (high (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .d .f true) .d) .d) .d) .a .c true) .a .d true) :=
  ⟨(c .a .e (e .b .e (e .e .f o o) (e .a .f o o)) (e .a .f (e .b .f o o) (e .a .c o o))), by decide +kernel⟩

theorem b51_32 : Passed (side (low (side (side (high (high (test .odd true) .a) .a) .f .c false) .e .f true) .e) .c .d false) :=
  ⟨(c .c .a (s .d (s .d o o) (s .d o (e .a .d (s .d o o) (e .a .d o o)))) (s .c (s .c (s .c o o) (s
    .c o (s .c o o))) (s .c (s .c (s .c o o) (s .c o (s .c o o))) (s .d (s .d (s .c o o) o) (s .d
    o (s .d o o)))))), by decide +kernel⟩

end Screening.Split.Packet
