module
public import P.M80980
public import P.M09964

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

structure v088177 : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [w665373 : Fintype Γ]
  base : Fin 2 → Γ
  w380327 : Type
  [w655761 : Fintype w380327]
  wt : w380327 → ℕ
  w123263 : ∀ s, 0 < wt s
  s : Γ → Fin 3 → w380327
  w778034 : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → w380327
  w569330 : ∀ j, wt (inf j) = 40

attribute [instance] v088177.w665373 v088177.w655761

namespace v088177

variable (σ : v088177)

def w095456 : ℕ := 8 * σ.g - 8

abbrev w827718 : σ.Γ := σ.base 0

section w110496

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y])

def w626054 (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  w853463 d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def w673880 (c : σ.Γ) : R[X][Y] :=
  σ.w626054 N c (σ.w095456 - 1) (derivative (G c))

def w779542 (c : σ.Γ) : R[X][Y] :=
  w134753 (G σ.w827718) (N (σ.s c 0)) (N (σ.s c 1))

def v601116 (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.w827718 ∣ u * (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 G N c ^ σ.w095456) ^ k -
    σ.w626054 N c (k * σ.w095456 ^ 2) u' *
      (σ.w779542 G N c * derivative (G σ.w827718) ^ (σ.w095456 - 1)) ^ k

def w762517 : Prop :=
  G σ.w827718 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.w827718 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.w827718 0) ^ 8 * derivative (G σ.w827718) ^ (4 * σ.w095456)))

end w110496

inductive w420227 : Type
  | eqn (c : σ.Γ) (q : v126896 σ.w095456)
  | num (c : σ.Γ) (s : σ.w380327) (q : v126896 (σ.wt s * σ.w095456 ^ 2))
  | unit (c : σ.Γ) (q : v126896 (σ.w095456 + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : v126896 (3 * σ.w095456 + 1))
  | irred (c : σ.Γ) (a : Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1)) (q : v126896 (4 * σ.w095456))
  | nonzero (c : σ.Γ) (q : v126896 (4 * σ.w095456 ^ 3))

instance : Finite σ.w420227 := by
  have : ∀ d, Finite (v126896 d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.w380327 := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.w420227)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.w420227 → R)

def w399135 (c : σ.Γ) : R[X][Y] := w332808 fun q => x (.eqn c q)

def w136368 (c : σ.Γ) (s : σ.w380327) : R[X][Y] := w548488 fun q => x (.num c s q)

abbrev w872776 (s : σ.w380327) : R[X][Y] := w136368 x σ.w827718 s

abbrev w197318 : R[X][Y] := w399135 x σ.w827718

def w062203 (c : σ.Γ) : R[X][Y] := w548488 fun q => x (.unit c q)

def w317416 (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := w548488 fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, w693289 (fun a q => x (.irred c a q)) fun a =>
    w134753 (w399135 x c) (derivative (w399135 x c)) (w460232 R σ.w095456 a) %ₘ w399135 x c
  unit : ∀ c, w399135 x c ∣
    w136368 x c (σ.s c 0) * w062203 x c - derivative (w399135 x c) ^ (4 * σ.w095456 + 1)
  nonzero : ∀ c, w693289 (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (w872776 x (σ.s c 0) * σ.w673880 (w399135 x) (w872776 x) c) %ₘ w197318 x
  w514982 : w197318 x ∣ w872776 x (σ.s σ.w827718 1) - C X * w872776 x (σ.s σ.w827718 0)
  w983083 : w197318 x ∣ w872776 x (σ.s σ.w827718 2) - Y * w872776 x (σ.s σ.w827718 0)
  eqn : ∀ c, w197318 x ∣ σ.w626054 (w872776 x) c σ.w095456 (w399135 x c)
  transition : ∀ c s, σ.v601116 (w399135 x) (w872776 x) c (σ.wt s) (w872776 x s) (w136368 x c s)
  cover : ∀ b j, w197318 x ∣ w872776 x (σ.s (σ.base b) j) ^ (4 * σ.w095456 + 1) -
    ∑ b', σ.w626054 (w872776 x) (σ.base b') (3 * σ.w095456 + 1) (w317416 x b j b') *
      (w872776 x (σ.s (σ.base b') 0) * σ.w673880 (w399135 x) (w872776 x) (σ.base b'))
  inf : σ.w762517 (w399135 x) (w872776 x)

def v754733 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.w380327) (L : α → v126896 d → R) : Prop :=
  w693289 L fun a => w872776 x (f a) %ₘ w197318 x

end v088177

structure w609803 (σ : v088177) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.w380327
  w755674 : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.w095456 * d) → σ.w380327
  bot : Fin r → Fin (σ.w095456 * d) → σ.w380327
  w935412 : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  w610401 : Fin r → σ.w380327
  w043399 : ∀ i, σ.wt (w610401 i) = 4 * M
  w129921 : Fin r → Fin (σ.w095456 * d) → σ.w380327
  w005716 : ∀ i e, σ.wt (w129921 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace w609803

variable {σ : v088177} (β : w609803 σ)

inductive w204133 : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.w204133 := Finite.of_equiv _ (proxy_equiv% β.w204133)

variable {R : Type} [CommRing R]

structure v359278 (G : R[X][Y]) (N : σ.w380327 → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.w827718 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.w095456)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  w096180 : ∀ i, G ∣ N (σ.s σ.w827718 0) ^ β.M -
    (C (π - C (a i)) * N (β.w610401 i) + ∑ e, N (β.w129921 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.w204133 → R)

def w270279 : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def w527508 (i : Fin β.r) : R := y (.value i)

structure v782116 (x : σ.w420227 → R) : Prop where
  identities : β.v359278 (v088177.w197318 x) (v088177.w872776 x) (w270279 y) (w527508 y)
  inverse : ∀ i j, i ≠ j → (w527508 y i - w527508 y j) * y (.inverse i j) = 1

end w609803

end w439130.w250134
