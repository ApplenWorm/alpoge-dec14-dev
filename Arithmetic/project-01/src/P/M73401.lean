import Mathlib
import P.M68118
import P.M74862

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w733392.w556726.w080870

open w733392.w556726

def w604243 {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem w122775 {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : w604243 e i = e i := by
  simp [w604243]

theorem w857431 {D : ℕ} {e e' : Fin 4 → Fin D} (h : w604243 e = w604243 e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← w122775 e i, ← w122775 e' i, h]

def w686271 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (w604243 e) (((c e : ℕ) : ℤ))

theorem w779959 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (w686271 c).coeff (w604243 e) = ((c e : ℕ) : ℤ) := by
  rw [w686271, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (w857431 h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem w094470 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, w604243 e ≠ m) : (w686271 c).coeff m = 0 := by
  rw [w686271, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem w651560 {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (w686271 c - w686271 c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, w604243 e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, w094470 c m hn, w094470 c' m hn, sub_zero]

theorem w237799 {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (w686271 c - w686271 c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := w651560 c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [w122775]
  exact (e i).isLt

theorem w135715 {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (w686271 c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, w604243 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [w122775]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (w094470 c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem w477499 {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(w686271 c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, w604243 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [w779959]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [w094470 c m hx]
    simp

theorem w051233 {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(w686271 c - w686271 c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, w604243 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, w779959, w779959]
    have h1 : (c e : ℕ) ≤ 2 ^ T := by have := (c e).isLt; omega
    have h2 : (c' e : ℕ) ≤ 2 ^ T := by have := (c' e).isLt; omega
    rw [abs_le]
    constructor
    · have : ((c' e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h2
      have : (0 : ℤ) ≤ ((c e : ℕ) : ℤ) := by positivity
      linarith
    · have : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h1
      have : (0 : ℤ) ≤ ((c' e : ℕ) : ℤ) := by positivity
      linarith
  · push_neg at hx
    rw [MvPolynomial.coeff_sub, w094470 c m hx, w094470 c' m hx]
    simp

theorem w250072 {l : ℂ} (Λ : v885827 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.w825127 Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.w312367 Λ ℓ i (A.w882505 Λ ℓ i t s) ^ (2 * (w407988 ℓ - m i)) *
        A.w715144 Λ ℓ i (A.w882505 Λ ℓ i t s) ^ (m i) := by
  rw [A.w825127]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem w841324 {l : ℂ} (Λ : v885827 l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.w825127 Λ ℓ (F - G) t s = A.w825127 Λ ℓ F t s - A.w825127 Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [w250072 Λ ℓ F t s _ h1, w250072 Λ ℓ G t s _ h2, w250072 Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem w806464 (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : min ⌊(x + M) / δ⌋₊ ⌊2 * M / δ⌋₊ = min ⌊(y + M) / δ⌋₊ ⌊2 * M / δ⌋₊) : |x - y| < δ := by
  have hx0 : 0 ≤ (x + M) / δ := div_nonneg (by linarith [neg_abs_le x]) hδ.le
  have hy0 : 0 ≤ (y + M) / δ := div_nonneg (by linarith [neg_abs_le y]) hδ.le
  have hx1 : ⌊(x + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self x]) hδ.le)
  have hy1 : ⌊(y + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hδ.le)
  rw [min_eq_left hx1, min_eq_left hy1] at h
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x + M) / δ)
  have w747348 := Nat.floor_le hy0
  have w583709 := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem w718484 (ℓ T k : ℕ) :
    ‖(A.v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.v153280, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.w687699]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem w696575 (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem w325811 (h3f : A.w371817) : A.w029086 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.w006114
  have w848464 : 1 ≤ ℓ := by omega
  have hD : 0 < w407988 ℓ := by unfold w407988; positivity
  set M := A.w064955 ℓ with hM
  set ε := A.v874003 ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have w313956 : 0 ≤ A.w687699 ℓ * (w445784 ℓ : ℝ) := by unfold A.w687699; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.w064955]; exact Real.one_le_exp (by linarith)
  have w316566 : ε ≤ 1 := by rw [hε, A.v874003, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have w522544 : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let w504903 : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * w445784 ℓ) → ℂ := fun k => (A.v153280 ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * w445784 ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (w407988 ℓ)) → Fin (2 ^ w445784 ℓ + 1)) → (Fin n1 × Fin (2 * w445784 ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.w825127 Λ ℓ (w686271 c) (w504903 p.1) (sp p.2.1)).re
      else (A.w825127 Λ ℓ (w686271 c) (w504903 p.1) (sp p.2.1)).im)
  have w725415 := w858120 ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * w445784 ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (w407988 ℓ)) → Fin (2 ^ w445784 ℓ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * M / ε := by
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * M / δ by positivity)
      have e : 2 * M / δ = 3 * M / ε := by rw [hδ]; field_simp
      rw [← hK, e] at this
      have h3 : 3 * M / ε + 1 ≤ 4 * M / ε := by
        rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
        linarith
      linarith
    have hlt : (((K + 1) ^ (n1 * (2 * w445784 ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ w445784 ℓ + 1) ^ (w407988 ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * w445784 ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * w445784 ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * w445784 ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (w445784 ℓ * w407988 ℓ ^ 4) := w725415
        _ = ((2 : ℝ) ^ w445784 ℓ) ^ (w407988 ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ w445784 ℓ + 1) ^ (w407988 ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', w713276, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have w700477 : ∀ (c0 : (Fin 4 → Fin (w407988 ℓ)) → Fin (2 ^ w445784 ℓ + 1)) (j : Fin n1) (k : Fin (2 * w445784 ℓ)),
      ‖A.w825127 Λ ℓ (w686271 c0) (w504903 j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (w686271 c0) (w135715 hD c0) (w477499 c0)).2.2.2
      (w504903 j) (sp k) ?_ (w718484 ℓ (2 * w445784 ℓ) k)
    rw [w696575, abs_zero, A.w545725]
    positivity
  refine ⟨w686271 c - w686271 c', ?_, w237799 hD c c', w051233 c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp w713276
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (w604243 e)) h0
    simp only [MvPolynomial.coeff_sub, w779959, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have w795422 := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have w588651 := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at w795422
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at w588651
    set z := A.w825127 Λ ℓ (w686271 c) (w504903 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.w825127 Λ ℓ (w686271 c') (w504903 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := w700477 c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := w700477 c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := w806464 M δ z.re w.re w522544 ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) w795422
    have h2 := w806464 M δ z.im w.im w522544 ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) w588651
    have e : A.w825127 Λ ℓ (w686271 c - w686271 c') ((j : ℂ) / (n1 : ℂ))
        ((A.v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * w445784 ℓ : ℕ) : ℂ))) = z - w := w841324 Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have w780697 : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end w733392.w556726.w080870
