import P.M65116
import P.M72744

namespace w595962

open Finset w277889

def w149822 (g N : ℕ) : ℕ := w023460 (w421983 (w563413 g N) 8 (4 * (g + 1)) (4 ^ g))

def w486558 (t : ℕ) : ℕ := w100696 t (2 * (t * t)) ^ 2

def w826592 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def w910182 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * w493923 g
  let d := w933826 g k N
  w931695 e N d (w311484 g k N d)).factorial

def w039954 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * w493923 g
  let d := w933826 g k N
  let n := w311484 g k N d
  (2 * 3 ^ w660672 g d n (w149822 g N) (∑ m ∈ range (w987445 e n (w695650 n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def w497665 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (w486558 (G + x.1 + w910182 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (w039954 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def w026530 (g d : ℕ) : ℕ :=
  let G := 8 * g * w826592 (g + d)
  ((w497665 e C G)^[G + 1] (1, 1)).2

def w613680 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ g d, w296817 g d (w026530 e C g d)

end w595962
