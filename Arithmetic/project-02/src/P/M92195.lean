import P.M83199

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)
open MvPolynomial

namespace w439130.w705092.w151119.w438592.w226772.w885059
open w439130.w705092.w541206

variable {R : Type} [CommRing R]

private lemma v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma w496216 {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : w842588.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy w842588.2 (by omega), mul_zero]

private lemma w919156 {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [v544131, hy _ (by omega), mul_zero]

private lemma w113138 (F : R⸨X⸩ →+ R⸨X⸩) (c : ℤ)
    (hF : ∀ (N : ℤ) (y : R⸨X⸩), (∀ m < N, y.coeff m = 0) → ∀ m < N + c, (F y).coeff m = 0)
    (hs : ∀ k a, F (single k a) = 0) (y : R⸨X⸩) : F y = 0 := by
  ext n
  obtain ⟨P, hP⟩ : ∃ P : R⸨X⸩, P = ∑ k ∈ Finset.Ico y.order (n + 1 - c), single k (y.coeff k) :=
    ⟨_, rfl⟩
  have hz : ∀ m < n + 1 - c, (y - P).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : m ∈ Finset.Ico y.order (n + 1 - c)
    · rw [Finset.sum_eq_single_of_mem m h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show m ≠ b from fun e => h (e ▸ hb)]),
        sub_zero]
      rw [Finset.mem_Ico] at h
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have h1 : F y = F P + F (y - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, hF _ _ hz n (by omega), add_zero, hP, map_sum]
  simp [hs]

private lemma w554932 (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [v544131, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · simp [h, show n + 1 ≠ k by omega]

private lemma w498666 (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma w772668 (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma w244470 (a : ℤ) (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (single a r * y) =
      LaurentSeries.derivative R (single a r) * y + single a r * LaurentSeries.derivative R y := by
  ext n
  rw [HahnSeries.coeff_add, v544131, w554932, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, v544131,
    show n - (a - 1) = n + 1 - a by ring, show n - a + 1 = n + 1 - a by ring]
  push_cast
  ring

theorem v269615 (x y : R⸨X⸩) :
    LaurentSeries.derivative R (x * y) =
      LaurentSeries.derivative R x * y + x * LaurentSeries.derivative R y := by
  let F : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun x => LaurentSeries.derivative R (x * y) -
    (LaurentSeries.derivative R x * y + x * LaurentSeries.derivative R y)) (fun a b => by
      simp only [add_mul, map_add]; abel)
  have hy : ∀ m < y.order, y.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have key := w113138 F (y.order - 1) (fun N z hz m hm => by
      have h1 := w919156 (w496216 hz hy) m (by omega)
      have h2 := w496216 (w919156 hz) hy m (by omega)
      have h3 := w496216 hz (w919156 hy) m (by omega)
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.coeff_add, h1, h2, h3,
        add_zero, sub_zero])
    (fun k a => by simp only [F, AddMonoidHom.mk'_apply, w244470, sub_self]) x
  simpa only [F, AddMonoidHom.mk'_apply, sub_eq_zero] using key

theorem w165383 {σ : Type} [Fintype σ] (X : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    LaurentSeries.derivative R (aeval X P) =
      ∑ i, aeval X (pderiv i P) * LaurentSeries.derivative R (X i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap R R⸨X⸩ a = single 0 a by simp [HahnSeries.algebraMap_apply'],
      w554932]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, v269615, ih, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    simp [mul_comm, mul_assoc]
    rw [Finset.mul_sum, add_comm]

theorem w218434 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ)
    (y : R⸨X⸩) : LaurentSeries.derivative R (Φ y) =
      Φ (LaurentSeries.derivative R y) * LaurentSeries.derivative R (Φ (single 1 1)) := by
  set t := Φ (single 1 1) with ht
  let F : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => LaurentSeries.derivative R (Φ y) -
    Φ (LaurentSeries.derivative R y) * LaurentSeries.derivative R t) (fun a b => by
      simp only [map_add, add_mul]; abel)
  have hF : ∀ a, F a = LaurentSeries.derivative R (Φ a) -
      Φ (LaurentSeries.derivative R a) * LaurentSeries.derivative R t := fun a => rfl
  have hmul : ∀ a b, F a = 0 → F b = 0 → F (a * b) = 0 := by
    intro a b ha hb
    rw [hF] at ha hb ⊢
    rw [map_mul, v269615, v269615, map_add, map_mul, map_mul]
    linear_combination Φ b * ha + Φ a * hb
  have h0 : ∀ c, F (single 0 c) = 0 := by
    intro c
    rw [hF, w554932, show (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c by
      simp [HahnSeries.algebraMap_apply'], AlgEquiv.commutes,
      show (algebraMap R R⸨X⸩ c) = single 0 c by simp [HahnSeries.algebraMap_apply'],
      w554932]
    simp
  have hX : F (single 1 1) = 0 := by
    rw [hF, w554932, ← ht]
    simp
  have hinv : t * Φ (single (-1) 1) = 1 := by
    rw [ht, ← map_mul, HahnSeries.single_mul_single, mul_one]
    simp
  have w598021 : F (single (-1) 1) = 0 := by
    have h1 : F (single 1 1 * single (-1) 1) = F (single 1 1) * Φ (single (-1) 1) +
        Φ (single 1 1) * F (single (-1) 1) := by
      rw [hF, hF, hF, map_mul, v269615, v269615, map_add, map_mul, map_mul]
      ring
    rw [HahnSeries.single_mul_single, mul_one, show (1 : ℤ) + -1 = 0 by norm_num, h0, hX, zero_mul,
      zero_add, ← ht] at h1
    linear_combination -(Φ (single (-1) 1)) * h1 - F (single (-1) 1) * hinv
  have hs : ∀ (k : ℤ) (c : R), F (single k c) = 0 := by
    intro k c
    induction k using Int.induction_on with
    | zero => exact h0 c
    | succ k ih =>
      rw [w498666]
      exact hmul _ _ ih hX
    | pred k ih =>
      rw [w772668]
      exact hmul _ _ ih w598021
  have w846707 : ∀ m < (1 : ℤ), t.coeff m = 0 := (hΦ 1 (single 1 1) (fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)])).1
  have key := w113138 F (-1) (fun N z hz m hm => by
      have h1 := w919156 (hΦ N z hz).1 m (by omega)
      have h2 := w496216
        (hΦ (N - 1) _ (w919156 hz)).1 (w919156 w846707) m (by omega)
      rw [hF, HahnSeries.coeff_sub, h1, h2, sub_zero]) hs y
  rw [hF, sub_eq_zero] at key
  exact key

end w439130.w705092.w151119.w438592.w226772.w885059
