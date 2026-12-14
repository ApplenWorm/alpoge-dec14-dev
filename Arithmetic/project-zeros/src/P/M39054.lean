module

public import P.M04920

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066
open Flat (w844658)

structure w501933 : Type 1 where
  L : Type
  X : L → Type
  [w806939 : Fintype L]
  [w705742 : DecidableEq L]
  [w433045 : ∀ l, Fintype (X l)]
  d : L → v297605
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  w123660 : ∀ l, wt l (blank l) = 0

attribute [instance] w501933.w806939 w501933.w705742 w501933.w433045

inductive w651222 (L : Type) : Type
  | o | z | t
  | w759487 (l : L)
  deriving DecidableEq

namespace w651222
variable {L : Type}

def v831783 (L : Type) : Option (Option (Option L)) ≃ w651222 L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => w759487 l
  invFun | o => none | z => some none | t => some (some none) | w759487 l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (w651222 L) := Fintype.ofEquiv _ (v831783 L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : w651222 L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (w759487 l) := by
  rw [← (v831783 L).prod_comp]
  simp [Fintype.prod_option, v831783, mul_assoc]

@[reducible] def w002935 (O Z K : Type) (X : L → Type) : w651222 L → Type := w651222.rec O Z K X

def v750602 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, w002935 O Z K X v :=
  w651222.rec a b k x

def w223371 (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, w002935 O Z K X v where
  toFun p := v750602 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (w759487 l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem w739677 {O Z K : Type} {X : L → Type} (x : ∀ v, w002935 O Z K X v) :
    ∃ a b k y, x = v750602 a b k y :=
  ⟨_, _, _, _, ((w223371 O Z K X).right_inv x).symm⟩

end w651222

def w501933.v485645 (H : w501933) (h s : ℝ) : w651222 H.L → v297605 := w651222.rec 0 !₂[0, h] !₂[0, s] H.d

structure w943200 (H : w501933) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [w073281 : Fintype O]
  [w532904 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] w943200.w073281 w943200.w532904

namespace w943200
variable {H : w501933} {K : Type} [Fintype K]

@[reducible] def w895386 (A : w943200 H K) (h s : ℝ) : w930260 where
  V := w651222 H.L
  X := w651222.w002935 A.O A.Z K H.X
  w433045 := w651222.rec A.w073281 A.w532904 inferInstance H.w433045
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.w759487 l)
  y := H.v485645 h s
  wt := w651222.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  w579066 := 0

variable {A B C : w943200 H K} {h s G : ℝ}

theorem w286129 (A : w943200 H K) (h s : ℝ) (a b k x) :
    (A.w895386 h s).v764731 (w651222.v750602 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  simp [w930260.v764731, w651222.sum_eq, w651222.v750602]

theorem w486189 (A : w943200 H K) (h s : ℝ) (a b k) :
    (A.w895386 h s).v764731 (w651222.v750602 a b k H.blank) = A.w a := by
  simp [w286129, H.w123660]

def v949032 (A B : w943200 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem v949032.w373349 (hr : A.v949032 B) (h s : ℝ) : (A.w895386 h s).w671985 (B.w895386 h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : w651222 H.L) (x : ∀ v, w651222.w002935 A.O A.Z K H.X v) (x' : ∀ v, w651222.w002935 B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .w759487 l => if x (.w759487 l) = x' (.w759487 l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (w651222.v750602 a b k y) (w651222.v750602 a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [w651222.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (w340791 (H.v485645 h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := w651222.w739677 x
    let _ : ∀ v, Fintype (w651222.w002935 B.O B.Z K H.X v) := (B.w895386 h s).w433045
    have hl : ∀ p, w651222.w223371 B.O B.Z K H.X p = w651222.v750602 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (w651222.w223371 B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, w651222.v750602]
  · intro x x' _ w713276
    obtain ⟨a, b, k, y, rfl⟩ := w651222.w739677 x
    obtain ⟨a', b', k', y', rfl⟩ := w651222.w739677 x'
    rw [hM] at w713276
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at w713276 with hk
      exacts [⟨hk, w713276⟩, absurd rfl w713276]
    rw [w286129, w286129]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem v949032.w237201 (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.v949032 B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' w713276 => ?_⟩
  obtain rfl : f a = a' := by simpa using w713276
  exact hw a

@[reducible] def add (A B : w943200 H K) : w943200 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => w943200.add

omit [Fintype K] in
theorem v949032.v815015 (hr : A.v949032 B) (C : w943200 H K) : (A ⊞ C).v949032 (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') w713276 <;> simp [I] at w713276 ⊢
    · exact hw a a' w713276
    · simp [w713276]

omit [Fintype K] in
theorem w835248 (A B : w943200 H K) : (A ⊞ B).v949032 (B ⊞ A) :=
  v949032.w237201 Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem w568314 (A B C : w943200 H K) : ((A ⊞ B) ⊞ C).v949032 (A ⊞ B ⊞ C) :=
  v949032.w237201 (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem w892268 (A B C : w943200 H K) : (A ⊞ B ⊞ C).v949032 ((A ⊞ B) ⊞ C) :=
  v949032.w237201 (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem w448415 (A B : w943200 H K) : A.v949032 (A ⊞ B) :=
  v949032.w237201 Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end w943200
end w357961.v174784.w142066
