module
public import P.M26041
public import P.M24050

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

def w873376 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w441935 (w005530 K)

def w780488 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w776987 (w802433 K)

def w189596 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w846558 (w746527 K)

def w093929 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w125911 (w746527 K)

def w875349 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) →
    w483244 (w525256 K)

def w061707 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w892392 (w326222 K)

def w547547 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w852817 (w235752 K)

def w849804 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) →
    w181486 (w896192 K)

def w770824 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (w005530 K) ∧ Computable (w802433 K) ∧ Computable (w746527 K) ∧
      Computable (w525256 K) ∧ Computable (w326222 K) ∧
      Computable (w235752 K) ∧ Computable (w896192 K)

def w452682 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, w588642 d (1 / ((t : ℝ) + 1)) (A d t)) →
    w949697 (w923415 A) ∧ w651363 (w923415 A)

def w670095 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, w725609 d (1 / ((t : ℝ) + 1)) (C d t)) →
    w482761 (w155440 C) ∧ w547942 (w155440 C)

def w371496 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, w588642 d (1 / ((t : ℝ) + 1)) (A d t)) →
    w226850 (w923415 A) ∧ w948411 (w400058 A)

def w191551 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, w725609 d (1 / ((t : ℝ) + 1)) (C d t)) →
    w405191 (w155440 C) ∧
      w336582 (w816832 C)

def w862580 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, w588642 d (1 / ((t : ℝ) + 1)) (A d t)) →
    w545094 (w570875 A)

def w262980 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (w923415 A) ∧ Computable₂ (w155440 A) ∧
      Computable₂ (w400058 A) ∧ Computable₂ (w816832 A) ∧
      Computable (w570875 A)

def w811604 : Prop := w129370 → w884168 → w873376

def w101925 : Prop := w129370 → w261845 → w780488

def w703636 : Prop :=
  w129370 → w261845 → w880273 → w147991 → w189596

def w538494 : Prop := w189596 → w093929 ∧ w875349

def w915303 : Prop := w835793 → w061707

def w230383 : Prop :=
  w516861 → w023566 →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w481361 ε K → w716492 ε K) → w547547

def w307547 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def w713635 : Prop :=
  w307547 → w189596 → w849804

def w098434 : Prop :=
  w340536 → w917284 → w309048 → w716368 → w452682

def w042403 : Prop :=
  w782516 → w917284 → w309048 → w716368 → w670095

def w877193 : Prop := w103668 → w567880 → w371496

def w574339 : Prop :=
  w103668 → w567880 → w191551

def w909369 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, w651363 (w923415 A) → w545094 (w570875 A)

def w775256 : Prop :=
  (∀ C : ℕ → ℕ, w846558 C → w713410) ∧ (∀ C : ℕ → ℕ, w125911 C → w107107) ∧
    (∀ C : ℕ → ℕ, w892392 C → w692505) ∧
    (∀ A : ℕ → ℕ → ℕ, w949697 A → w784775) ∧
    (∀ A : ℕ → ℕ → ℕ, w948411 A → w398633)

end w387988
