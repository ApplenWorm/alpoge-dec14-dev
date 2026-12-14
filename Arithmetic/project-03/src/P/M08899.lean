module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

open Matrix

variable {L D : ℕ}

private def w126653 {α : Type*} [CommRing α] {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (w581994 i) * (N i : α)

private def w886936 (C' : Fin L → Fin D → ℤ) {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (w581994 i)) (fun j' => C' (w581994 i) (S j')) j

private def w147268 (C' : Fin L → Fin D → ℤ) {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (w581994 (i.succAbove a)) (S b)).det

private def w804699 (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem w408868 (C' : Fin L → Fin D → ℤ) {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (w886936 C' w581994 S w).det = w126653 w581994 (w147268 C' w581994 S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (w886936 C' w581994 S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (w581994 (i.succAbove a)) (S b) := by
    ext a b
    simp [w886936]
  rw [h]
  simp [w886936, w147268]

private theorem w131928 (C' : Fin L → Fin D → ℤ) {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (w886936 C' w581994 S (Pi.single r 1)).det * w r =
      w126653 w581994 (w147268 C' w581994 S) w := by
  simp only [w408868, w126653, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem w271829 (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (w581994 : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(w886936 C' w581994 S (Pi.single r 1)).det| ≤ w776621 L H := by
  by_cases hinj : Function.Injective w581994
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective w581994 hinj
    have w023342 : ∀ i j, AbsoluteValue.abs (w886936 C' w581994 S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [w886936, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [w886936, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (w581994 i) (S j)]
    have w557112 := det_le w023342
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at w557112
    refine w557112.trans ?_
    simp only [w776621, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, w713276⟩ : ∃ i j, w581994 i = w581994 j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, w713276⟩ := hinj
      exact ⟨i, j, hij, w713276⟩
    rw [det_zero_of_row_eq w713276 (by funext b; simp [w886936, hij])]
    simp

private theorem w296970 {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' w988971
  by_contra w713276
  exact h (det_zero_of_row_eq w713276 (by funext b; simp [w988971]))

private theorem w506763 (C' : Fin L → Fin D → ℤ) :
    ∃ k, w804699 C' k ∧ ¬ w804699 C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have w264725 : ∀ k, w804699 C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := w264725 (L + 1)
  have := Fintype.card_le_of_injective R (w296970 h)
  simp at this

private theorem w152055 {k : ℕ} (w581994 : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((w126653 w581994 N x : ℤ) : ℚ) = w126653 w581994 N fun r => (x r : ℚ) := by
  simp [w126653]

private theorem w573763 {α : Type*} [CommRing α] {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    w126653 w581994 N (fun r => x r - y r) = w126653 w581994 N x - w126653 w581994 N y := by
  simp only [w126653, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem w561323 {α : Type*} [CommRing α] {k : ℕ} (w581994 : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    w126653 w581994 N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * w126653 w581994 N (fun r => A r d) := by
  simp only [w126653, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem w929914 {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    w126653 (vecCons l R) N x = x l * N 0 := by
  simp [w126653, Fin.sum_univ_succ, hx]

theorem w576851 : w036020 := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := w506763 C'
  refine ⟨fun l r => (w886936 C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => w271829 C' hC _ S r, fun v => ?_⟩
  simp only [w131928]
  have hcol : ∀ l d,
      w126653 (vecCons l R) (w147268 C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← w408868]
    by_contra w713276
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert w713276 using 2
    ext i j
    cases j using Fin.cases <;> simp [w886936]
  have w477261 : ∀ l (t : Fin D → ℚ), w126653 (vecCons l R) (w147268 C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [w561323]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [w152055, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro w573381
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have w907695 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have w428092 : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [w428092] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr w907695), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have w020529 : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := w929914 r R (w147268 C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) w020529
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], w573763, w477261, ← w152055, w573381 r] at hul
    have hN : (w147268 C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : w147268 C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [w147268]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := w477261 l t
    have w573381 : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← w573381, ← w152055] at h
    exact_mod_cast h

end w439130.v447140.v804606
