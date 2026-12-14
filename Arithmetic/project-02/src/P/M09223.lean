import P.M41697
import P.M08044

namespace w439130.w564828
open E
def w693083 (b n k : ℕ) : ℕ := v599322.w384688 n (2 * k * w497490.w472919 b n (20 * k ^ 4))
def w783123 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def w262951 (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (w783123 a s n k) + 1) * w783123 a s n k
def w935577 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def w761092 : ℕ → ℕ → ℕ → ℕ → ℕ := w935577 (w262951 w693083)

def w100910 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ w100910 j
def v776834 (j : ℕ) : ℕ := 600 * j
def v791575 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def w179566 (j : ℕ) : ℕ := 10 * v791575 j * (2 * w100910 j + 5)
def w649828 (j : ℕ) : ℕ := 2 * w179566 j + 77 * v791575 j
def size (j : ℕ) : ℕ := w391297 (v776834 j) (w649828 j) (w846084.w858573 2 (depth j) (w649828 j))
def w710886 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * v776834 j + 5) 2 (depth j + 1) (size j) + 2
end w439130.w564828

noncomputable section
namespace w439130.w564828
open E w357961

def w731778 (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : w673368) (b : ℕ), T.v855993 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → w555833 T (F b T.n T.k) (F b T.n T.k)
def w877623 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def w861263 : Prop := v599322.w406620 → w731778 w693083
def w035431 : Prop := w846084.w158538 w846084.w892680 → ∀ F, w731778 F → w877623 w157367 (w262951 F)
def w192611 : Prop := ∀ F, w877623 w157367 F → w877623 v285448 (w935577 F)

def w336799 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  w286904.w111917 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def w925924 : Prop := ∀ j : ℕ, 2 ≤ j → w551207 j (v776834 j) (depth j) (w179566 j) (w649828 j) ∧ 1000 ≤ v791575 j ∧
  3 * v776834 j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def w754598 : Prop := w336799 → w925924 → w834351 → w466079 →
  ∀ B, w877623 v285448 B → ∀ j, 2 ≤ j → w252312 j (w710886 B j)
def w771819 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def w980052 : Prop := ∀ j : ℕ, 2 ≤ j → w710886 w761092 j ≤ w351061.w719260 2 (36 * j + 107)
def w085908 : Prop := w771819 → w980052
def w590723 : Prop := ∀ n B x : ℕ, B ≤ w351061.w719260 2 x → w252312 (n + 2) B →
  w351061.w481361 (1 / (n + 1)) (w351061.w719260 3 (x + 1) : ℕ)
def w451474 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (w351061.w856042 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def w925023 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ w351061.w719260 2 (A * j + C), w252312 j B) →
  w451474 A (A + C + 1 : ℕ)

section
variable (span : w846084.w158538 w846084.w892680) (elim : w846084.w711835)
  (aux : w286904.w506519) (level : v599322.w406620) (w666098 : w861263) (loc : w035431)
  (w475112 : w192611) (w654594 : w336799) (par : w925924) (cert : w265599) (w402393 : w909268)
  (w925063 : w596553) (w555703 : w141026) (w031609 : w650546) (first : w167634)
  (second : w257367) (sort : w475321) (w373745 : w881079) (triple : w232470) (w222559 : w001040)
  (w570589 : w754598)
include span elim aux level w666098 loc w475112 w654594 par cert w402393 w925063 w555703 w031609 first second sort w373745 triple w222559 w570589

theorem w862453 (j : ℕ) (hj : 2 ≤ j) : w252312 j (w710886 w761092 j) :=
  w570589 w654594 par (cert aux elim) (w222559 w373745 (triple sort) (second w402393 (first w402393 (w031609 w925063 w555703)))) _
    (w475112 _ (loc span _ (w666098 level))) j hj
end

theorem w070138 (w570589 : ∀ j, 2 ≤ j → w252312 j (w710886 w761092 j)) (w719260 : w980052) (nat : w590723)
    (n : ℕ) : w351061.w481361 (1 / (n + 1)) (w351061.w719260 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (w719260 _ (by omega)) (w570589 _ (by omega))

theorem w489035 (w570589 : ∀ j, 2 ≤ j → w252312 j (w710886 w761092 j)) (w719260 : w980052)
    (h : w925023) : w451474 (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, w719260 j hj, w570589 j hj⟩

end w439130.w564828
