module
public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

def w277188 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f →
    w571709 f 0 = 0 ∧ w571709 f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → w571709 f (m * n) = w571709 f m * w571709 f n

def w200200 : Prop :=
  w814231 → w102463 → w612830 → w277188

def w687547 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (w996587 p 1 A B : ℝ) =
      -(w869347 (w533418 p 2 A B) + w869347 (w983924 p 1 2 A B)) ∧
    w996587 p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (w996587 p (k + 2) A B : ℝ) =
      w869347 (w533418 p (k + 1) A B) - w869347 (w533418 p (k + 2) A B) +
      (if 5 ≤ k then
        w869347 (w592297 p (k - 4) A B) - w869347 (w592297 p (k - 3) A B)
      else 0) + w635662 p A B k

def w630895 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    w571709 f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, w571709 f (p ^ (k + 2)) = w178155 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def w341470 : Prop := w687547 → w066107 → w553599 → w219400 → w630895

def w472527 : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ w178155 p k ∧ w178155 p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => w178155 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (w903954 p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ w903954 p

def w977526 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    w571709 f p = -1 ∧ (∀ k : ℕ, w571709 f (p ^ (k + 2)) = w573283 f p k) ∧
    (∀ k : ℕ, 0 ≤ w573283 f p k ∧
      w573283 f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < w573283 f p 0

def w515511 : Prop := w500745 → w977526

def w824357 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => w571709 f (p ^ e)) (w903954 p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |w571709 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def w511306 : Prop := w630895 → w472527 → w824357

def w961518 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => w571709 f (p ^ e)) (w463206 f p) ∧ 0 < w463206 f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |w571709 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def w550392 : Prop := w977526 → w961518

def w947330 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |w571709 f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ w104785

def w063241 : Prop :=
  w277188 → w505822 → w824357 → w961518 → w947330

def w277419 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f →
    Multipliable (fun p : Nat.Primes => w009727 f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w571709 f n - ∏' p : Nat.Primes, w009727 f p| ≤
        w104785 * Y ^ (-(1 : ℝ) / 36)

def w805489 : Prop :=
  w277188 → w947330 → w824357 → w961518 → w277419

def w857398 : Prop :=
  w277419 → w472527 → w961518 → w836406 → w653225

def w907894 : Prop :=
  w277419 → w836406 → ∀ C₁ C₂ : ℕ → ℕ, w828967 C₂ → w975741 C₁ →
    w582119 C₁ C₂ → w462092 (w260675 C₁ C₂)

def w528526 : Prop :=
  0 < w813294 → w726343 → w550114

def w508268 : Prop := w447600 → w990686

end w387988.w007212
