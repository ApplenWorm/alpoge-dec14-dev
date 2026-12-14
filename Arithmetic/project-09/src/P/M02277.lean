import P.M41531

noncomputable section

open MvPolynomial

namespace w439130.w772194

namespace w700551

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def w741437 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem w331982 (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    w741437 j (S + T) = w741437 j S + w741437 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem w645538 (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    w741437 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem w154883 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t (S + T) = w492717 ξ t S + w492717 ξ t T := by
  simp [← w916771]

theorem w229330 (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    w492717 ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [w492717]

theorem w936188 {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem w403472 {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (w492717 ξ t S) =
      w492717 ξ t (w741437 j S) + w492717 ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [w154883, map_add, w331982, hS, hT]
    ring
  | monomial m a =>
    simp only [w229330, w645538, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, w936188 D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem w485787 (p : v506607 n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    w765188 p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [w765188]

theorem w913473 (p : v506607 n × ℂ) (a : MvPolynomial (Fin n) k) :
    w765188 p (Polynomial.C a) = aeval p.1 a := by
  simp [w765188]

theorem w658788 (j : Fin n) (a : MvPolynomial (Fin n) k) (y : v506607 n) :
    ∃ L : v506607 n →L[ℂ] ℂ, HasFDerivAt (fun z : v506607 n => aeval z a) L y ∧
      L (w984732 j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : v506607 n => z i)
        (ContinuousLinearMap.proj i : v506607 n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [w984732]
      · simp [w984732, hij]

theorem w848086 (j : Fin n) {g : v506607 n → ℂ} {g' : v506607 n →L[ℂ] ℂ} {y : v506607 n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : v506607 n →L[ℂ] ℂ, HasFDerivAt (fun z : v506607 n => w765188 (z, g z) S) L y ∧
      L (w984732 j) = w765188 (y, g y) (w741437 j S) +
        w765188 (y, g y) (Polynomial.derivative S) * g' (w984732 j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, w331982, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := w658788 j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [w485787]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, w645538,
        Polynomial.derivative_monomial, w485787, map_mul, map_natCast]
      ring

end w700551

open w700551 in
theorem w747582 : w817885 := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' w512847 hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id w512847
  have hp : (y, τ y) ∈ Z.w715738 := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have w007866 : ∀ z : v506607 n, eval z Z.w739387 = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have w579418 : ∀ z ∈ U, w765188 (z, τ z) P = 0 := fun z hz => by
    rw [w426176, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : w492717 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have w758293 := w403472 t D hD P
  rw [hPK, map_zero] at w758293
  have e₁ : D (aeval ξ Δ * s) = D (w492717 ξ t S) := by rw [hS]
  rw [Derivation.leibniz, w403472 t D hD S, w936188 D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : w288685 ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      w288685 ξ t (Polynomial.C Δ * Polynomial.derivative P * w741437 j S -
        Polynomial.C Δ * Polynomial.derivative S * w741437 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, w916771, w293528, hS', hS]
    linear_combination (aeval ξ Δ * w492717 ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * w492717 ξ t (Polynomial.derivative S)) * w758293
  have w167635 := w512847.w789641 key hp
  simp only [map_mul, map_sub, w913473] at w167635
  have w663008 : aeval y Δ ≠ 0 := by
    rw [← w007866]
    exact hp.2
  have w646614 : w765188 (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (w765188 (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, w913473, w579418 y hy, h0, mul_zero, add_zero] at this
    exact w663008 this.symm
  obtain ⟨w689893, hLP, w380510⟩ := w848086 j hτ P
  have w013688 : w689893 = 0 := by
    have w000881 : (fun z : v506607 n => w765188 (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) w579418
    exact (hLP.congr_of_eventuallyEq w000881.symm).unique (hasFDerivAt_const 0 y)
  rw [w013688, zero_apply] at w380510
  obtain ⟨w164282, w147088, w938777⟩ := w848086 j hτ S
  obtain ⟨w947519, w136170, w780181⟩ := w658788 j Δ y
  have w990265 : (fun z => w021680 (w379750 S) (z, τ z) / eval z Z.w739387) =
      fun z => w765188 (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← w426176, w007866, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv w663008).comp y w136170
  have hq : HasFDerivAt (fun z => w765188 (z, τ z) S * (aeval z Δ)⁻¹) _ y := w147088.mul hinv
  rw [w990265, hq.fderiv, ← w426176, w007866]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, w938777, w780181]
  have h₂ : w765188 (y, τ y) S' * aeval y Δ = (w765188 (y, τ y) (w741437 j S) +
      w765188 (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (w984732 j)) * aeval y Δ -
      w765188 (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ w646614
    linear_combination w167635 + aeval y Δ * w765188 (y, τ y) (Polynomial.derivative S) * w380510
  field_simp
  linear_combination -h₂

end w439130.w772194
