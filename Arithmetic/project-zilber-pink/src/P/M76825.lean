import Mathlib
import P.M38332
import P.M22590
import P.M98368
import P.M37629
import P.M90262
import P.M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.E

noncomputable section

def w599914 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ w687955 p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def w602502 {n : ℕ} (C : w569116 n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ v667774 N x i k ∧ v667774 N' x i' k'}

def w138863 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (w599914 p F).Finite ∧ ∀ x ∈ w599914 p F, ∃ y ∈ w227577 p, x = toC y

def w316281 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : w569116 n, C.V = w687955 p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def w926895 : Prop := w138863 ∧ w316281

def v297605 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), w534286 T p →
          ∀ C : w569116 n, C.V = w687955 p → ∀ P : w558414 n, Over P C → Indep P (C.S ∩ T)

def w132980 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : w558414 n, Over P C → Indep P (w099071.H.v195999 C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ w974330 (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ w528275 N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (w602502 C i k i' k' X).Finite ∧ ((w602502 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def w209888 : Prop := w132980

def w097400 : Prop := w926895 → v297605 → w132980 → w099071.w859593

def w711702 : Prop := w926895 ∧ v297605 ∧ w209888

def w377945 : Prop :=
  w099071.I.w468798 → w099071.J.w108132 → w099071.J.w071353 → w099071.J.w684487 → w099071.P.w585370 → w099071.P.w153466 → w138863 → v297605

def w575447 : Prop :=
  w099071.P.w210908 → w099071.J.w071353 → w099071.J.w684487 → w099071.J.w436525 → w099071.H.w003379 → w132980

theorem w034307 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : w569116 n) (hC : C.V = w687955 p)
    (i k i' k' : Fin n) (X : ℝ) : w290948 p i k i' k' X = w602502 C i k i' k' X := by
  unfold w290948 w602502
  rw [hC]

theorem w798204 {n : ℕ} (C : w569116 n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    w602502 C i k i' k' X ⊆ w602502 C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem w463923 {n : ℕ} (C : w569116 n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    w602502 C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.v207317
  linarith

theorem w749132 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : w569116 n) (hC : C.V = w687955 p)
    (y : Fin n → K) (hy : y ∈ w227577 p) : toC y ∈ C.V := by
  rw [hC]
  exact w463291 p y hy

theorem w331203 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : w569116 n) (hC : C.V = w687955 p)
    (y : Fin n → K) (hy : y ∈ w227577 p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (w749132 p C hC y hy)

theorem w273472 : w097400 := by
  intro w400209 w238992 w491196 K w768789 w901435 iA n p hp hdim i k i' k' w713276 w790653 ε hε
  obtain ⟨C, w634210, -, -⟩ := w400209.2 K n p hp hdim
  have w418712 : ∀ P : w558414 n, Over P C → Indep P (w099071.H.v195999 C.S i k i' k') :=
    fun P hP => w238992 K n p hp hdim {i, k, i', k'} w790653 C w634210 P hP
  have w624850 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ w974330 (C.c a) := by
    intro a ha haS w672386
    obtain ⟨y, hy, hy'⟩ := w790653.1 a ha (C.c a) w672386
    exact hy' (w331203 p C w634210 y hy a haS)
  have w126389 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ w528275 N (C.c a) (C.c b) := by
    intro a ha b hb haS w418262 hab N hN
    obtain ⟨y, hy, hy'⟩ := w790653.2 a ha b hb N hab
    rw [w331203 p C w634210 y hy a haS, w331203 p C w634210 y hy b w418262] at hy'
    exact hy' hN
  obtain ⟨C0, w819175⟩ := w491196 n C i k i' k' w713276 w418712 w624850 w126389 ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [w034307 p C w634210]
  exact w819175 X hX

theorem w570457 : ∃ (C : w569116 1) (P : w558414 1), Over P C :=
  ⟨w099071.I.w393397, w099071.I.w601772, w099071.I.w310376⟩

end

end w099071.E
