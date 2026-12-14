module
public import P.M74365
public import P.M40494
public import P.M72228

@[expose] public section

namespace w387988.w007212

open w387988.w304991

noncomputable def w483467 (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def w184382 (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def w869347 (P : Prop) : ℝ := if P then 1 else 0

def w448887 (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def w907883 (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (w160820 A B)

def w551861 (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, w160820 A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (w907883 p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (w907883 p A B + 2))] → f p A B = f p A' B'

theorem w698303 : w551861 fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def w481203 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * w825106 A B

noncomputable def w573283 (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  w483467 (p ^ (6 * (k + 2))) fun A B =>
    w869347 (w160820 A B ≠ 0 ∧ w448887 p A B ∧ w907883 p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def w463206 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, w573283 f p k

noncomputable def w278613 (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def w903954 (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * w278613 ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def w009727 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then w463206 f p else w903954 p

noncomputable def w191135 : ℝ := w521684 1 + w521684 (-1)

noncomputable def w199487 (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  w191135 * ∏' p : Nat.Primes, w009727 f p

noncomputable def w813294 : ℝ := w199487 w943603

def w059455 (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ w160820 A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def w670146 (p : ℕ) (A B : ℤ) : ℕ := w907883 p A B - w059455 p A B

def w397755 (A B : ℤ) : ℕ := (w160820 A B).natAbs / w825106 A B

def w638880 (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ w160820 A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def w996587 (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if w638880 p A B then -1 else 0
  else if w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧ w670146 p A B + 2 = e
    then 1 else 0

noncomputable def w121017 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def w824164 (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => w996587 p e A B

noncomputable def w828620 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => w121017 f p e A B

noncomputable def w571709 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  w483467 (n ^ 6) fun A B => (w824164 n A B : ℝ) * w828620 f n A B ^ ((5 : ℝ) / 6)

noncomputable def w838486 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (w824164 n A B : ℝ) * w869347 (((|w160820 A B| : ℤ) : ℝ) ≤ w828620 f n A B * X)

def w841056 (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  w160820 A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ w824164 n A B ≠ 0 ∧
    ((|w160820 A B| : ℤ) : ℝ) ≤ w828620 f n A B * X

def w533418 (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ w160820 A B

def w983924 (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def w592297 (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ w160820 A B

noncomputable def w635662 (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => w869347 (w983924 p 1 2 A B) - w869347 (w983924 p 2 2 A B)
  | 2 => w869347 (w983924 p 2 2 A B) - w869347 (w983924 p 2 3 A B)
  | 4 => w869347 (w983924 p 2 3 A B) - w869347 (w592297 p 1 A B) -
      w869347 (w983924 p 3 4 A B)
  | 6 => w869347 (w983924 p 3 4 A B) - w869347 (w983924 p 3 5 A B)
  | 7 => w869347 (w983924 p 3 5 A B) - w869347 (w983924 p 4 5 A B)
  | 8 => w869347 (w983924 p 4 5 A B) - w869347 (w983924 p 4 6 A B)
  | _ => 0

noncomputable def w178155 (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def w104785 : ℕ := 6 ^ 17 * 3 ^ 240

def w511098 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * w096023 n + 8 * (C₁ n + C₂ n)

def w260675 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * w104785 + 9 * w843416 (3 * n + 2) ^ 2 * w511098 C₁ C₂ (3 * n + 2) +
    w096023 n + C₁ n

end w387988.w007212
