import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import P.M27631

section
open w403962.v050459 w403962.w732699
namespace w595962

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def w227343 (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (w748767.w649857 b).map (· :: l))^[k] [[]]

end w595962

end

section
open w403962.w732699
namespace w595962

open Matrix

def w119604 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def w933826 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def w987445 (e : ℕ → ℕ) (n r : ℕ) : ℕ := w974679.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def w695650 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end w595962

end

section
open w403962.v050459 w403962.w732699
namespace w595962

open Module

def w311484 (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + w100696 g (2 * k * (d * N ^ 2)) + g

def w931695 (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (w987445 e n (w695650 n * d + 1) + n * n) * (d * N ^ 2)

def w660672 (g d n c s : ℕ) : ℕ :=
  d * ((w695650 n * d + 1) * (c + (g + 1) * (3 * d * w119604 d)) +
  w695650 n * ((4 ^ g + 1) * d + d * w119604 d + 1) + s) +
    ((4 ^ g + 1) * d + d * w119604 d)

end w595962

end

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
  (2 * 3 ^ w660672 g d n (w149822 g N) (∑ m ∈ range (w987445 e n (w695650 n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def w497665 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (w486558 (G + x.1 + w910182 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (w039954 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def w026530 (g d : ℕ) : ℕ :=
  let G := 8 * g * w826592 (g + d)
  ((w497665 e C G)^[G + 1] (1, 1)).2

end w595962

section
open w403962.w732699
namespace w595962

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def w586307 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * w748248 g 2).factorial

end w595962

end

section
open w403962.v050459
namespace w595962

open w277889

def w474959 (e : ℕ → ℕ) (g : ℕ) : ℕ := w598664 e g * w586307 g

end w595962

end

section
open w403962 w403962.w732699 w403962.w814108
namespace w595962

open Matrix Module NumberField

def w401342 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end w595962

end

section
open w403962
namespace w595962

open NumberField IntermediateField Finset

def w863521 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := w814108.w032286 (w401342 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def w072227 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  w863521 (w474959 e) fun g => w996782 e C g (w474959 e g)

end w595962

end

section
open w403962 w403962.w732699 w403962.w814108
namespace w595962

open NumberField Module Real

def w422190 (n : ℕ) : ℕ :=
  w814108.w032286 n + w814108.w352827 (w814108.w032286 n)

end w595962

end

namespace w826873

open RealInnerProductSpace Module Matrix

def w991189 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def w190135 (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def w532063 (t : ℕ) : ℕ := 2 * w190135 t * (w190135 t).factorial

def w332908 (t : ℕ) : ℕ :=
  t.factorial * (w532063 t * (t * (w991189 t * (w532063 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end w826873

namespace w826873

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def w382235 (t : ℕ) : ℕ := t.factorial *
  (w532063 t * (t * (w991189 t * t * (w532063 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end w826873

section
open w403962.v050459 w403962.w732699
namespace w595962

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def w015496 (g M H : ℕ) : ℕ :=
  ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end w595962

end

namespace w595962

open Matrix w826873 Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def w527513 (t : ℕ) : ℕ :=
  t * t * (w991189 (t * t) * t.factorial * w532063 (t * t)) ^ 2 + t

end w595962

section
open w403962 w403962.v050459 w403962.w814108
namespace w595962

open NumberField Module
open scoped IntermediateField

def w764206 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def w168538 (n : ℕ) : ℕ := w764206 n + (n.factorial ^ ((w764206 n ^ w764206 n + 1) *
  (2 * (w764206 n ^ w764206 n) ^ 2)) * 2 ^ w764206 n + 2) ^ w764206 n

end w595962

end

section
open w403962.w732699
namespace w595962

open Matrix

def w764789 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end w595962

end

section
open w403962
namespace w595962

open Module

def w660788 (b k : ℕ) : ℕ := 16 * k * w100696 b (16 * k) * k

def w419404 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ w100696 b (16 * k)) ^ 2 *
    (w764789 B (w100696 b (16 * k) * w764789 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + w100696 b (16 * k) + w764789 B B * n + n

end w595962

end

namespace w588922

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def w404639 (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end w588922

section
open w403962 w403962.v050459 w403962.w732699 w403962.w814108
namespace w595962

section
open Matrix Module NumberField

def w871670 (b n : ℕ) : ℕ :=
  w401342 b + n + 3 ^ (w814108.w352827 (w401342 b) * (n * n.factorial + n + 1))

end

end w595962

end

section
open w403962
namespace w595962.v531393

open NumberField w826873 w588922

def w166684 (H : ℕ) : ℕ :=
  ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def w385343 (b n E : ℕ) : ℕ :=
  let Y := w814108.w352827 E * (w871670 b n * (w871670 b n).factorial + w871670 b n +
    1)
  w404639 ((w166684 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def w194263 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (w332908 (t * t)).factorial * (w332908 (t * t)).factorial

def w179816 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * w532063 (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def w157836 (t : ℕ) : ℕ := (w382235 (w179816 t)).factorial * t.factorial * t.factorial

def w249687 (t : ℕ) : ℕ := w157836 (t + (16 ^ t) ^ t * 16)

def w657636 (b S : ℕ) : ℕ := w249687 (w194263 (S + 16 * b) + 2 * b)

def w081561 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def w591203 (t : ℕ) : ℕ := w081561 (w527513 t) + t * t

def w710886 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def w629364 (n : ℕ) : ℕ := 3 ^ (w710886 (n + 8) + n)

def w254969 (b S k : ℕ) : ℕ :=
  w629364 (w422190 (b + 8 + k.factorial) + S +
    (9 * b + (w591203 (S + 16 * b + k)).factorial))

def w334599 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (w814108.w352827 D * (n * n.factorial + n + 1)) + (w814108.w032286
    (b + t) +
    3 ^ (w814108.w352827 (w814108.w032286 (b + t)) * (n * n.factorial + n + 1))) +
      (w254969 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + w710886 B

def w966917 (b n S : ℕ) : ℕ :=
  let k := (w657636 b S).factorial
  let B := w334599 b n S (w660788 b k)
  let D := w419404 b n k B + n * B * (2 * w660788 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def w254775 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := w422190 (b + 8 * w586307 g + k.factorial) + w254969 b S k +
    (g + g + 1 + 8 * w586307 g)
  w015496 g (8 * w586307 g) (3 ^ (w710886 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def w596692 (n : ℕ) : ℕ := w166684 (w168538 n) * n ^ w166684 (w168538 n)

def v487260 (b n S : ℕ) : ℕ :=
  w254775 b S (w657636 b S) * w596692 (3 ^ (2 * b * (2 * b)) + n + 3)

end w595962.v531393

end

section
open w403962.v050459 w403962.w732699 w403962.w814108
namespace w595962

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def w863905 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  w422190 n + w422190 n * ((List.range (w422190 n + 1)).map
    (w971160 e C g)).sum

def w582285 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  w863905 e C (8 * x.1) (x.1 + w598664 e (8 * x.1) + x.2.1) +
    w863905 e C x.1 (x.1 + w598664 e x.1 + x.2.1 + x.2.2)

end w595962

end

namespace w295547

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def w331429 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def w245430 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end w295547

section
open w403962.v050459
namespace w295547

open Matrix

def w616602 (t : ℕ) : ℕ := t * t * (t + w331429 t)

def w150820 (t : ℕ) : ℕ :=
  w245430 t ((1 + t ^ 2 + (2 + w245430 t (2 * t * (t + w331429 t)))) *
    w616602 t)

def w188099 (t : ℕ) : ℕ := (t * w150820 t + 1) ^ (2 * w150820 t + 1) ^ (t * (t * t))

def w093367 (t : ℕ) : ℕ :=
  w245430 t (w616602 t + t * t * (w188099 t * w188099 t * w616602 t))

end w295547

end

namespace w826873

open RealInnerProductSpace Module

def w719075 (t : ℕ) : ℕ := w295547.w093367 (t + (t * w532063 t) ^ 2)

end w826873

section
open w403962.v050459
namespace w595962

open Matrix w826873 RealInnerProductSpace

def w885375 (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * w532063 (t * t))

def w043057 (t : ℕ) : ℕ := w719075 (w885375 t) * t

end w595962

end

namespace w595962

open Matrix

def w201555 (t : ℕ) : ℕ := w043057 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end w595962

section
open w403962.v050459
namespace w595962

open Matrix


def w986127 (t : ℕ) : ℕ :=
  w201555 t + t.factorial * (t.factorial * w201555 t + 1) ^ t

end w595962

end

namespace w595962

variable {β D S : ℕ → ℕ}

namespace v531393

def w825686 (b S k : ℕ) : ℕ := w986127 (w194263 (S + 16 * b) + k + 2 * b)

end v531393

end w595962
