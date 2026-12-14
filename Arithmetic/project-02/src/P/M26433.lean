import Mathlib

open MvPolynomial

namespace w439130.w705092.w151119.w502918

variable {L : Type} [Field L]

private noncomputable def w023032 (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def w605025 (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma w922782 (t : L) (i : Fin 3) :
    w605025 t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [w605025]

private lemma w712992 (t a : L) : w605025 t (C a) = C a := by
  simp [w605025, algebraMap_eq]

private lemma w033837 (t : L) : w605025 t (w023032 t) = 0 := by
  simp only [w023032, map_add, map_mul, w712992, w922782]
  simp

private lemma w041098 (t : L) (p : MvPolynomial (Fin 3) L) :
    w605025 t (w605025 t p) = w605025 t p := by
  have h : (w605025 t).comp (w605025 t) = w605025 t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [w922782]
    | 1 => simp [w922782]
    | 2 => simp [w922782]
  exact DFunLike.congr_fun h p

private lemma w982946 (t : L) (p : MvPolynomial (Fin 3) L) :
    p - w605025 t p ∈ Ideal.span {w023032 t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - w605025 t (p + q) = (p - w605025 t p) + (q - w605025 t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - w605025 t (X i) ∈ Ideal.span {w023032 t} := by
      match i with
      | 0 => simp [w922782]
      | 1 => simp [w922782]
      | 2 =>
        have e : X (2 : Fin 3) - w605025 t (X 2) = w023032 t := by
          rw [w922782]; simp only [↓reduceIte, w023032]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - w605025 t (p * X i) =
        (p - w605025 t p) * X i + w605025 t p * (X i - w605025 t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma w185960 (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (w605025 t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [w605025] using this

theorem w915316
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    (hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a → B.IsHomogeneous b →
      E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B)
    {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (t : L)
    (h : ∀ x, eval x (C (t ^ 2) * X 0 + C t * X 1 + X 2) = 0 → eval x A = 0 → eval x B = 0 → x = 0)
    {g : MvPolynomial (Fin 3) L} (hg : (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {A, B}) :
    g ∈ Ideal.span {A, B} := by
  have w524954 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = w023032 t := rfl
  rw [w524954] at h hg
  have w239942 : (w023032 t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have w308160 : w023032 t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [w023032] at this
  have w554030 : ∀ p, ∃ k, p = w605025 t p + w023032 t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (w982946 t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (w023032 t) = 0 → eval x p = eval x (w605025 t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := w554030 p
    conv_lhs => rw [hk]
    simp [hx]
  have w865712 : w605025 t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm w239942 hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have w311814 : w605025 t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm w239942 hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (w605025 t A) (w605025 t B) :=
    hcop (w185960 t hA) (w185960 t hB) w239942 one_pos w865712
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨w747348, w583709, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : w605025 t w747348 * w605025 t A + w605025 t w583709 * w605025 t B = 0 := by
    have := congrArg (w605025 t) hb
    rwa [map_add, map_mul, map_mul, map_mul, w033837, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-w605025 t w583709, by linear_combination hσ⟩ : w605025 t B ∣ w605025 t w747348 * w605025 t A)
  have hb1 : w605025 t w747348 = w605025 t B * w605025 t c0 := by
    have := congrArg (w605025 t) hc0
    rwa [w041098, map_mul, w041098] at this
  have hb2 : w605025 t w583709 = -(w605025 t c0 * w605025 t A) := by
    have e : w605025 t B * (w605025 t w583709 + w605025 t c0 * w605025 t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left w311814
  have hc : w605025 t (w605025 t c0) = w605025 t c0 := w041098 t c0
  have hu : w605025 t (w747348 - w605025 t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have w573381 : w605025 t (w583709 + w605025 t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := w554030 (w747348 - w605025 t c0 * B)
  obtain ⟨v, hv'⟩ := w554030 (w583709 + w605025 t c0 * A)
  rw [hu, zero_add] at hu'
  rw [w573381, zero_add] at hv'
  have hg' : w023032 t * g = w023032 t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ w308160 hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end w439130.w705092.w151119.w502918
