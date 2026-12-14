import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace w403962.v050459.w748767

open Encodable
variable {α : Type*} [Primcodable α]

def w649857 (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end w403962.v050459.w748767

namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev v892385 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end w403962.w732699

namespace w277889

open Complex Module

variable {σ : Type} [Fintype σ]

def w742928 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def w035161 (B : ℕ) : ℕ := (w742928 B + 1) ^ (B + 1)

def w410792 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * w742928 B + 2) ^ (2 * B * w742928 B) *
    (w035161 B + 1)) ^ 3 ^ w035161 B

def w023460 (B : ℕ) : ℕ := w035161 B + w410792 B * B

end w277889

section
open w403962.w732699
namespace w595962

open Matrix

def w183200 (g : ℕ) : ℕ := 4 * 4 ^ g

def w561475 (g : ℕ) : ℕ := (g + 3) * w183200 g + 1

variable {g : ℕ}

def w310339 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def w982784 (g : ℕ) : ℕ := w561475 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def w345416 (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ w561475 g

def w211005 (g M R : ℕ) : ℕ :=
  w310339 g M + w982784 g + 2 ^ w561475 g * w345416 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end w595962

end

section
open w403962.w732699
namespace w595962

open Matrix Complex

variable {g : ℕ}

def w493923 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end w595962

end

namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def w881019 (b : v892385 n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end w403962.w732699

namespace w974679

open Module Function Set

def v791119 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (v791119 e)^[n + 1] n

end w974679

section
open w403962.w732699
namespace w595962

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def w697047 (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end w595962

end

section
open w403962.w732699
namespace w595962

open Matrix Complex w277889

def w563413 (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * w697047 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * w697047 g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end w595962

end

namespace w277889

def w421983 (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end w277889

section
open w403962.v050459 w403962.w732699
namespace w595962

open Module

def w100696 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def w748248 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ w100696 g N *
    ((g + 2) ^ w100696 g N + w100696 g N)) +
    w100696 g N

end w595962

end

section
open w403962.v050459 w403962.w732699
namespace w595962

open w974679 Module Function Set

def v929803 (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def w427422 (k g N : ℕ) : ℕ := (v929803 k g N + 1) * k + 2

def w815969 (k g N : ℕ) : ℕ :=
  v929803 k g N + w427422 k g N * N ^ (2 * g) + w427422 k g N + k + 1

def v838020 (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (w815969 k g N) + w427422 k g N * N ^ (2 * g) * k + k

end w595962

end

section
open w403962.v050459
namespace w403962.w814108

open Module Real Finset

def w352827 (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end w403962.w814108

end

section
open w403962.v050459
namespace w595962

open w277889

def w598664 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  w493923 g * (v838020 e (w748248 g (w493923 g)) g (w493923 g)).factorial

def w555874 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  w974679.bound e (w815969 (w748248 g (w493923 g)) g (w493923 g))

def w996782 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  w555874 e g * (w023460 (w211005 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (w555874 e g), C n d

def w971160 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := w996782 e C g (w598664 e g) d

end w595962

end

section
open w403962.w732699
namespace w403962.w814108

open Matrix Module

def w032286 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end w403962.w814108

end

section
open w403962.w732699
namespace w595962

open w277889

def w800418 (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end w595962

end
