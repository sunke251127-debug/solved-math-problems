import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b10_1 : Passed (test .one false) :=
  ⟨(s .a (s .a k (s .a k (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o (s .b o o))) (s .b
    (s .b o (s .b o (s .b o o))) (s .c o (s .c o (s .c o o)))))))) (s .a (s .a k (s .b (s .b o (s
    .b o (s .b o o))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o (s .b o o))) (s .c
    o (s .c o (s .c o o))))))) (s .c (s .c o (s .c o (s .c o (c .a .c (c .b .c w o) o)))) (s .c (s
    .c o (s .c (s .a (s .a z o) o) (s .c (s .a o o) (e .a .c (e .b .c o o) (s .a o (s .a o (s .a o
    o))))))) (s .c (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o o)) (c .a .c (e .b .c o o) (s .a
    o (s .a o (s .a o o))))))) (s .d (c .a .c (c .b .c w o) o) (s .d (e .a .c o (s .a o (s .a o (s
    .a o o)))) (s .d (c .a .c o (s .a o (s .a o (s .a o o)))) (c .a .c (e .a .d o o) (c .d .a (s
    .a o (s .a o (s .a o (s .a o o)))) (e .c .d (e .b .d o o) o))))))))))), by decide +kernel⟩

theorem b11_1 : Passed (low (test .one true) .a) :=
  ⟨(s .a k (s .a k (s .b (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .c (s .b o
    o) o))) (s .b (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b (s .b o o)
    o))) (s .b (s .c (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o) o)))
    (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s .c (s .c o o) o)))))))), by decide +kernel⟩

theorem b11_2 : Passed (low (high (test .one true) .a) .a) :=
  ⟨(s .a k (s .b (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o
    (e .a .b o o)) o))) (s .b (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b
    (s .b o o) o))) (s .b (s .c (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b
    o o) o))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s .c (s .c o o)
    o))))))), by decide +kernel⟩

theorem b11_3 : Passed (low (high (high (test .one true) .a) .a) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (e .a .c (s .c o (e .b .c o (s .b o o))) o)))) (s .d (s .c o (s .c o
    (e .a .c (e .b .c (s .b (s .b o o) (s .c o o)) (s .c (s .b o o) o)) (s .b o o)))) (s .d (s .c
    o (e .a .c (e .b .c (s .b (s .b o o) (s .b (s .b o o) o)) (s .c (s .b o o) (s .c (s .b o o)
    o))) (s .b o o))) (c .a .d (e .b .c o (e .b .c o o)) (c .c .a (e .b .d o (s .b o o)) (e .b .c
    (s .b (s .b o o) (s .b (s .b o o) (e .b .d o o))) (s .c (e .b .c o (s .b o (s .b o o))) (e .b
    .d (e .c .d o (s .c o o)) (s .c (s .b o o) (s .b o o)))))))))), by decide +kernel⟩

theorem b11_4 : Passed (low (high (high (high (test .one true) .a) .a) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (e .a .c (e .b .c (s .c o o) o) (s .a o o))))) (s .d (s .c o (s .c o
    (e .a .c (e .b .c (s .b (s .b o o) o) (s .c (s .b o o) o)) (s .a (s .a o o) o)))) (s .c (s .c
    o (e .a .c o o)) (e .a .c (e .b .c (s .b (s .b o o) o) (e .b .d (s .c o o) (s .b (s .b o o) (s
    .c o o)))) (e .a .d (e .b .d o (e .a .b (s .b o o) o)) (e .b .d (s .a o o) (s .b (s .a o o)
    o))))))), by decide +kernel⟩

theorem b11_5 : Passed (low (high (high (high (high (test .one true) .a) .a) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c (s .a o o) (e .a .c (e .b .c o o) (s .a o (s .a o o)))))) (s .c (s .c
    o (s .c o (e .a .c o (s .a o o)))) (s .c (s .c o (e .a .c o (e .a .b o o))) (c .a .d o (e .a
    .c (e .b .c (s .b (s .b o o) (e .b .d (s .c o o) (s .c o o))) (e .b .d (e .c .d o (s .c o o))
    (s .c o o))) (s .b (s .a o o) (e .b .d (s .a o o) (s .a o o)))))))), by decide +kernel⟩

theorem b11_6 : Passed (low (high (high (high (high (high (test .one true) .a) .a) .c) .c) .c) .d) :=
  ⟨(s .d (e .a .c (s .c o o) o) (s .d (e .a .c o (s .a o o)) (s .d (e .a .c o (s .a o (s .a o o))) (e
    .a .c o (e .a .d o (s .a o (s .a o (s .a o o)))))))), by decide +kernel⟩

theorem b11_7 : Passed (high (high (high (high (high (high (test .one true) .a) .a) .c) .c) .c) .d) :=
  ⟨(s .d (s .d (e .a .c (s .c o o) (s .a o o)) (s .d (e .a .c o (s .a o (s .a o o))) (e .a .c o (e .a
    .d o (s .a o (s .a o (s .a o o))))))) (s .d (s .d (e .a .c o (s .a o (s .a o o))) (e .a .c o
    (e .a .d o (s .a o (s .a o (s .a o o)))))) (c .a .c (e .a .d o o) (c .e .a (c .d .a (c .a .e
    (s .a (e .a .d o o) (e .b .e o o)) (s .a o o)) (e .b .d (e .c .d (e .b .e o o) (e .b .e o o))
    (e .b .e (e .d .e o o) o))) (e .c .d o o))))), by decide +kernel⟩

theorem b20_1 : Passed (low (test .two false) .a) :=
  ⟨(s .a k (s .a k (s .b (s .b o (s .b o (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o (s .b o
    o)))) (s .b (s .b o (s .b o (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o (s .b o o))))
    (s .c o (s .c o (s .c o (s .c o o)))))))))), by decide +kernel⟩

theorem b20_2 : Passed (low (high (test .two false) .a) .a) :=
  ⟨(s .a k (s .b (s .b o (s .b o (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o (s .b o o)))) (s
    .b (s .b o (s .b o (s .b o (s .b o o)))) (s .b (s .b o (s .b o (s .b o (s .b o o)))) (s .c o
    (s .c o (s .c o (s .c o o))))))))), by decide +kernel⟩

theorem b20_3 : Passed (high (high (test .two false) .a) .a) :=
  ⟨(s .c (s .c o (s .c o (s .c o (s .c o (c .a .c (c .b .c w o) (s .a (s .a w o) o)))))) (s .c (s .c
    o (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o (s .a o o))) (c .a .c (e .b .c o o) (s .a o
    (s .a o (s .a o o)))))))) (s .c (s .c o (s .c (s .a o o) (s .c (s .a o o) (s .c (s .a o (s .a
    o (s .a o o))) (c .a .c (e .b .c o o) (s .a o (s .a o (s .a o o)))))))) (s .c (s .c o (s .c (s
    .a o (s .a o (s .a o o))) (s .c (s .a o (s .a o (s .a o o))) (s .c (s .a o (s .b (s .a o (s .a
    o (s .a o (s .a o o)))) (s .a o (s .a o (s .a o o))))) (c .a .c (e .b .c o o) (s .a o (s .a o
    (s .a o (s .a o (s .a o o)))))))))) (s .d (c .a .c (c .b .c w o) (s .a (s .a w o) o)) (s .d (c
    .a .c o (s .a o (s .a o (s .a o o)))) (s .d (c .a .c o (s .a o (s .a o (s .a o o)))) (s .d (c
    .a .c o (s .a o (s .a o (s .a o (s .a o (s .a o o)))))) (c .a .c (e .a .d o o) (s .a (e .b .c
    o o) (c .d .a (s .a o (s .a o (s .a o (s .a o (s .a o o))))) (e .c .d (e .b .d o o)
    o)))))))))))), by decide +kernel⟩

theorem b21_1 : Passed (low (test .two true) .a) :=
  ⟨(s .a k (s .a k (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o
    o))) (s .c (s .b o (s .b o o)) (s .c (s .b o o) o)))) (s .b (s .c (s .b o (s .b o (s .b o (s
    .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b (s .b o o) o))))
    (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .b (s
    .b o (s .b o o)) (s .b (s .b o o) o)))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s
    .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o) o)))) (s .c (s .c o
    (s .c o (s .c o (s .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s
    .c (s .c o o) o)))))))))), by decide +kernel⟩

theorem b21_2 : Passed (low (high (test .two true) .a) .a) :=
  ⟨(s .a k (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c
    (s .b o (s .b o (e .a .b o o))) (s .c (s .b o o) o)))) (s .b (s .c (s .b o (s .b o (s .b o (s
    .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b (s .b o o) o))))
    (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .b (s
    .b o (s .b o o)) (s .b (s .b o o) o)))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o o)))) (s
    .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o) o)))) (s .c (s .c o
    (s .c o (s .c o (s .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s
    .c (s .c o o) o))))))))), by decide +kernel⟩

end Screening.Split.Packet
