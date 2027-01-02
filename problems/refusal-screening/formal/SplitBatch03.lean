import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b31_3 : Passed (low (high (high (test .three true) .a) .a) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c (s .c o o) o) o))))) (s .d (s .c o (s .c o
    (s .c o (e .a .c (e .b .c (s .b (s .b o o) o) (s .c (s .b o o) o)) (s .b o o))))) (s .d (s .c
    o (s .c o (e .a .c (e .b .c (s .b (s .b o o) o) (s .c (s .b o o) (s .b o o))) (s .b o o)))) (s
    .d (s .c o (e .a .c (e .b .c (s .b (s .b o o) (s .b o o)) (s .c (s .b o (s .b o o)) (s .b (s
    .b o o) o))) (s .b o (s .b o o)))) (c .a .d (e .b .c o o) (e .a .c (e .b .c (s .b (s .b o (s
    .b o o)) (s .b (s .b o o) (s .b (s .b o o) (e .b .d o o)))) (s .c (e .b .c o (s .b o (s .b o
    o))) (e .b .d (s .c o (e .c .d o (s .c o o))) (s .c (s .b o o) (s .c (s .b o o) o))))) (e .b
    .d o (s .b o (s .b o o))))))))), by decide +kernel⟩

theorem b31_4 : Passed (low (high (high (high (test .three true) .a) .a) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o o) (s .a o (s .a o o))))))) (s .d (s .c
    o (s .c o (s .c o (e .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) o))))) (s .d (s .c o (s .c
    o (e .a .c (e .b .c (s .b o o) (s .b (s .b o o) o)) (s .a (s .a o o) (s .b (s .a o o) o)))))
    (s .c (s .c o (e .a .c o o)) (e .a .c (e .b .c (s .b o o) (e .b .d (s .c o o) (s .b (s .b o o)
    (s .b (s .b o o) o)))) (e .a .d (e .b .d o (e .a .b (s .b o (s .b o o)) o)) (s .b (s .a o (s
    .a o o)) (e .b .d (s .a o o) (s .a (s .a o o) o))))))))), by decide +kernel⟩

theorem b31_5 : Passed (low (high (high (high (high (test .three true) .a) .a) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o o) (s .a o (s .a o (s .a o o)))))))) (s
    .d (s .c o (s .c o (s .c o (e .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) (s .a o (s .a o
    o))))))) (s .c (s .c o (s .c o (e .a .c o (s .a o o)))) (s .c (s .c o (e .a .c o (e .a .b o
    o))) (c .a .d o (e .a .c (e .b .c (e .b .d (s .c o o) (s .b (s .b o o) o)) (e .b .d (e .c .d o
    (s .c o o)) (s .c (s .b o o) o))) (e .b .d (s .a o (s .a o o)) (s .a (s .a o o) (s .a o
    o))))))))), by decide +kernel⟩

theorem b31_6 : Passed (low (high (high (high (high (high (test .three true) .a) .a) .c) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c (s .a o o) (e .a .c (e .b .c o o) (s .a o (s .a o (s .a o (s
    .a o o))))))))) (s .c (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o o)) (e .a .c o (s .a o (s
    .a o (s .a o o))))))) (s .c (s .c o (s .c (e .a .b o o) (e .a .c o (s .a o (e .a .b o o)))))
    (s .c (s .c (s .a o o) (s .a o (e .a .c o o))) (c .a .d o (s .a (e .a .b o o) (c .c .a (c .a
    .d (e .b .d o o) (s .a o o)) (e .b .c (e .b .d o o) (e .b .d (e .c .d o o) o))))))))), by decide +kernel⟩

theorem b31_7 : Passed (low (high (high (high (high (high (high (test .three true) .a) .a) .c) .c) .c) .c) .d) :=
  ⟨(s .d (e .a .c (s .c o o) o) (s .d (e .a .c o (s .a o o)) (s .d (e .a .c o (s .a o (s .a o o))) (s
    .d (e .a .c o (s .a o (s .a o (s .a o o)))) (e .a .d o (e .a .c o (s .a o (s .a o (s .a o (s
    .a o o)))))))))), by decide +kernel⟩

theorem b31_8 : Passed (low (high (high (high (high (high (high (high (test .three true) .a) .a) .c) .c) .c) .c) .d) .d) :=
  ⟨(s .d (e .a .c o (s .a o (s .a o o))) (s .d (e .a .c o (s .a o (s .a o o))) (s .d (e .a .c o (s .a
    o (s .a o (s .a o (s .a o o))))) (c .a .c o (e .a .d o (s .a o (s .a o (s .a o (s .a o
    o))))))))), by decide +kernel⟩

theorem b31_9 : Passed (high (high (high (high (high (high (high (high (test .three true) .a) .a) .c) .c) .c) .c) .d) .d) :=
  ⟨(s .d (s .d (e .a .c o (s .a o (s .a o (s .a o o)))) (s .d (e .a .c o (s .a o (s .a o (s .a o (s
    .a o o))))) (c .a .c o (s .a o (e .a .d o (e .a .c (s .a o (s .a o (s .a o o))) o)))))) (s .d
    (s .d (e .a .c o (s .a o (s .a o (s .a o (s .a o o))))) (c .a .c o (s .a o (e .a .d o (s .a o
    (e .a .c (s .a o (s .a o o)) o)))))) (c .a .c (e .a .d o o) (c .a .e (e .c .d o o) (c .d .a (c
    .a .e (s .a (e .a .d o o) (e .b .e o o)) (s .a (s .d o o) (s .a o o))) (e .b .d (e .c .d (e .b
    .e o o) (e .b .e o o)) (e .b .e (e .d .e o o) o))))))), by decide +kernel⟩

theorem b40_1 : Passed (low (test .four false) .a) :=
  ⟨(s .a k (s .a k (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b o
    (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s
    .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c
    o (s .c o (s .c o (s .c o (s .c o o)))))))))))), by decide +kernel⟩

theorem b40_2 : Passed (low (high (test .four false) .a) .a) :=
  ⟨(s .a k (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b o (s .b o
    (s .b o o))))) (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s
    .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c o (s .c
    o (s .c o (s .c o (s .c o o))))))))))), by decide +kernel⟩

theorem b40_3 : Passed (low (high (high (test .four false) .a) .a) .c) :=
  ⟨(s .c o (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o o) (s .a o (s .a o o)))))))), by decide +kernel⟩

theorem b40_4 : Passed (low (high (high (high (test .four false) .a) .a) .c) .c) :=
  ⟨(s .c o (s .c o (s .c o (s .c o (s .c (s .a o (s .a o o)) (c .a .c (e .b .c o o) (s .a o (s .a o
    (s .a o o))))))))), by decide +kernel⟩

theorem b40_5 : Passed (high (high (high (high (test .four false) .a) .a) .c) .c) :=
  ⟨(s .c (s .c o (s .c o (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o (s .a o o))) (c .a .c (e .b
    .c o o) (s .a o (s .a o (s .a o (s .a o o)))))))))) (s .c (s .c o (s .c o (s .c (s .a o o) (s
    .c (s .a o (s .a o o)) (s .c (s .a o (s .a o (s .a o (s .a o o)))) (c .a .c (e .b .c o o) (s
    .a o (s .a o (s .a o (s .a o (s .a o o))))))))))) (s .c (s .c (e .a .b o o) (s .c (s .a o (s
    .a o o)) (s .c (s .a o (s .a o (s .a o o))) (s .c (s .a o (s .a o (s .a o (s .a o o)))) (s .c
    (s .a o (s .a o (s .a o (s .a o (s .a o (s .a o o)))))) (c .a .c (e .b .c o o) (s .a o (s .a o
    (s .a o (s .a o (s .a o (s .a o (s .a o o))))))))))))) (s .d (e .a .c o (s .a o (s .a o o)))
    (s .d (c .a .c o (s .a o (s .a o (s .a o o)))) (s .d (c .a .c o (s .a o (s .a o (s .a o (s .a
    o o))))) (s .d (c .a .c o (s .a o (s .a o (s .a o (s .a o (s .a o o)))))) (s .d (c .a .c o (s
    .a o (s .a o (s .a o (s .a o (s .a o (s .a o (s .a o o)))))))) (c .a .c (e .a .d o o) (s .a (e
    .b .c o o) (s .a (e .b .c o o) (c .d .a (s .a o (s .a o (s .a o (s .a o (s .a o (s .a o
    o)))))) (e .c .d (e .b .d o o) o))))))))))))), by decide +kernel⟩

theorem b41_1 : Passed (low (test .four true) .a) :=
  ⟨(s .a k (s .a k (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o
    (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .c (s .b
    o o) o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o
    (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b (s .b
    o o) o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o
    (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b
    o o) o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o
    (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b
    o o) o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o
    (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b
    o o) o))))) (s .c (s .c o (s .c o (s .c o (s .c o (s .c o o))))) (s .c (s .c o (s .c o (s .c o
    (s .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s .c (s .c o o)
    o)))))))))))), by decide +kernel⟩

end Screening.Split.Packet
