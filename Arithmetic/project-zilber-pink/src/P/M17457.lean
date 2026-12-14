module
public import P.M58991
public import P.M75980

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492 Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure w621864 (M : w322504.{0} 𝔽) (T : v556251) where
  w199037 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.v229830 (w199037 S) ∧ T.v857391 (w199037 S) = w322504.w553964 S
  bot : ∀ {ι : Type} [Fintype ι], w199037 (⊥ : M.Sub ι) = ⊥
  w530411 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S.w530411 S' : M.Sub (ι ⊕ κ)) = (w199037 S).w530411 (w199037 S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    w199037 (S ⊓ S'.v663963 (w837720 𝔽 t)) = w199037 S ⊓ (w199037 S').v663963 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (w199037 S).map t ≤ w199037 (S.map (w837720 𝔽 t))

structure v897839 (M : w322504.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  w459166 : ∀ N : ℕ, w322504.w553964 (S N) ≤ N * rk
  w649978 : ∀ N : ℕ, N * rk - dg ≤ w322504.w553964 (S N)
  w695860 : ∀ N : ℕ, w322504.w553964 (S (N + 1)) - w322504.w553964 (S N) ≤ rk
  w882422 : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).v663963 (w837720 𝔽 (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (w837720 𝔽 (w271316 (1 : ℤ) (-u) N))
  w783725 : ∀ (N : ℕ) (u : ℤ), (S N).map (w837720 𝔽 (w781849 ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  w453610 : ∀ u : ℤ, w322504.w553964 (fib u) = rk

variable {M : w322504.{0} 𝔽} {T : v556251}

def v036057 (b : w621864 M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.w857491 (-E) (b.w199037 S)

def w981319 (b : w621864 M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (v036057 b n E S) (v036057 b T.o E S)).toReal

def lam (b : w621864 M T) (n : T.Sub Unit) (E : ℝ) (G : v897839 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((v036057 b n E (G.S N)).map (w781849 ((u, 1) : ℤ × ℤ) N)) (T.w857491 t n)).toReal

def v918804 (b : w621864 M T) (n : T.Sub Unit) (E : ℝ) (G : v897839 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def w630136 (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def w499676 (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def w857795 (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def w206254 (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def w962849 (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def w120804 (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end w883580.Field.w682013
