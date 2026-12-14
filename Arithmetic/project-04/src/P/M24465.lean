import Mathlib
import P.M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w364250

open Polynomial

noncomputable section

section Field

variable {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K]

theorem w017294 [CharZero w927159] (w396367 : Derivation w927159 K K) (l : K) (hdl : w396367 l ≠ 0) :
    Transcendental w927159 l := by
  intro halg
  have hint : IsIntegral w927159 l := halg.isIntegral
  have hsep : (minpoly w927159 l).Separable := (minpoly.irreducible hint).separable
  have h1 := w396367.map_aeval (minpoly w927159 l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval w927159 l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem w185172 (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin w927159 {s}) K) (hl : Transcendental w927159 l)
    (r : K) : IsAlgebraic (Algebra.adjoin w927159 {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin w927159 {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin w927159 {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin w927159 {s}) (IntermediateField.adjoin w927159 {s}) K
  have h2 : Algebra.trdeg w927159 K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk w927159 ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent w927159 (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent w927159 (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin w927159 (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (w927159[X])[X]) : K := G.eval₂ (aeval l : w927159[X] →ₐ[w927159] K).toRingHom r

def w218667 (G : (w927159[X])[X]) : (w927159[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra w927159 K] in
theorem w835224 (G : (w927159[X])[X]) (i : ℕ) : (w218667 G).coeff i = derivative (G.coeff i) := by
  simp only [w218667, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem w194685 (l r : K) (c : w927159[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem w695311 (l r : K) : ev l r (X : (w927159[X])[X]) = r := by simp [ev]

theorem w265443 (l r : K) (G H : (w927159[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem w254328 (l r : K) (G H : (w927159[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem w606434 (l r : K) (G H : (w927159[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem w907522 (l r : K) : ev l r ((X : (w927159[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem w886437 (l r : K) (n : ℕ) (c : w927159[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem w517279 (w396367 : Derivation w927159 K K) (l r : K) (G : (w927159[X])[X]) :
    w396367 (ev l r G) = ev l r (w218667 G) * w396367 l + ev l r (derivative G) * w396367 r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : w218667 (p + q) = w218667 p + w218667 q := by ext i; simp [w835224]
    rw [w265443, map_add, hp, hq, this, derivative_add, w265443, w265443]; ring
  | monomial n c =>
    have : w218667 (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [w835224, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, w886437, w886437, w886437, Derivation.leibniz,
      Derivation.leibniz_pow, w396367.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def w007963 (G : (w927159[X])[X]) : (w927159[X])[X] :=
  C (2 * X * (X - 1)) * w218667 G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem w211562 [CharZero w927159] (w396367 : Derivation w927159 K K) (l r : K) (hdl : w396367 l ≠ 0)
    (w784529 : 2 * l * (l - 1) * w396367 r + w396367 l * (l ^ 2 - l + r ^ 2) = 0) (G : (w927159[X])[X])
    (hG : ev l r G = 0) : ev l r (w007963 G) = 0 := by
  have hE := w517279 w396367 l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (w007963 G) = 2 * l * (l - 1) * ev l r (w218667 G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [w007963, w606434, w254328, w254328, w265443, w194685, w194685, w907522]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : w396367 l * ev l r (w007963 G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * w784529
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem w424925 (l r : K) (hl : Transcendental w927159 l) (hr : IsAlgebraic (Algebra.adjoin w927159 {l}) r) :
    ∃ G : (w927159[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : w927159[X] →ₐ[w927159] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : w927159[X] →ₐ[w927159] K) hinj
  have heq : Algebra.adjoin w927159 {l} = (aeval l : w927159[X] →ₐ[w927159] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval w927159 l
  let ψ : Algebra.adjoin w927159 {l} →+* w927159[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : w927159[X] →ₐ[w927159] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin w927159 {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {w927159 : Type} [Field w927159]

theorem w290733 (G : (w927159[X])[X]) (hprim : ∀ c : w927159[X], C c ∣ G → IsUnit c) (g : w927159[X]) :
    g ≠ 0 → ∀ h : w927159[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have w139292 : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have w357838 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases w357838.dvd_or_dvd w139292 with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem w930447 (e : ℕ) :
    derivative ((X + C (1 : w927159)) ^ e) * (X + C 1) = C (e : w927159) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem w058496 (A : w927159[X]) (hA : A ≠ 0) (c₁ c₂ : w927159)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : w927159[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have w094685 : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have w713276 : ((X + C 1 : w927159[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : w927159) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : w927159) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * w930447 (w927159 := w927159) e
    rw [← h2, h, hq]; ring
  have w475049 := congrArg (eval (-1)) (mul_left_cancel₀ w713276 key)
  simp at w475049
  rcases w475049 with w475049 | w475049
  · exact hc (by linear_combination w475049)
  · exact w094685 w475049

end Poly

end

end w733392.M.w364250
