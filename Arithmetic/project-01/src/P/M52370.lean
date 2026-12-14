import P.M63090

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open w341306.w776185

namespace w675311.w776185.w971503

theorem v233583 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (w921594 : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (w559121 : ⁅N, Λ⁆ = 0) (w274389 : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (w015879 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have w325677 : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, w921594, w274389, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have w362124 : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, w559121, w015879, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, w921594, w325677, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, w015879, w274389, w325677, w362124, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, w015879, w274389, w325677, w362124, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem w415429 {ε : ℂ} (w921594 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (w559121 : Commute N Λ) (w274389 : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (w015879 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact v233583 (𝔤 := A) w921594 hΛ (sub_eq_zero.2 w559121.eq) (sub_eq_zero.2 w274389.eq) hX w015879 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem w376154 (w921594 : L * Λ - Λ * L = h) (w098477 : Commute N L) (w559121 : Commute N Λ) (sq : d * d = 0) (w449706 : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (w102596 : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := w921594 ▸ ((w098477.mul_right w559121).sub_right (w559121.mul_right w098477)).eq
  have w859874 : Commute L c := hc ▸ (w098477.symm.mul_right w449706).sub_right (w449706.mul_right w098477.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have w685942 : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * w685942 - w685942 * N - d * w102596 - w102596 * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (w449706.add_right w859874).smul_right _, (w449706.sub_right w859874).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • w685942 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • w685942 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • w102596 - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • w102596) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem w125940 (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem w670995 (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem w012132 (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have w391106 : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, w391106, pp, mul_zero, zero_mul], by rw [hp, w391106, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, w391106, w391106]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem w309198 : v393366 (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem w085152 (a : v393366 X X') (b : v393366 Y Y') : v393366 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem w448358 (a : v393366 X X') (b : v393366 Y Y') : v393366 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem w487337 (a : v393366 X X') (b : v393366 Y Y') : v393366 (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem w393367 (c : ℂ) (a : v393366 X X') : v393366 (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem w152333 (c : ℝ) (a : v393366 X X') : v393366 ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := w393367 c a
  rwa [conj_ofReal] at b
theorem w474475 {N L Λ : Module.End ℂ S} (a : v393366 N N) (b : v393366 L Λ) : v393366 (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := w085152 a (w393367 I (w448358 b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem w853133 (a : v393366 X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem w142498 (a : v393366 X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := w085152 a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem v044035 {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (w921594 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (w098477 : Commute N L) (w559121 : Commute N Λ) (sq : d * d = 0) (w449706 : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (w102596 : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (w466947 : v393366 N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (w156362 q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := w376154 w921594 w098477 w559121 sq w449706 hd hc w102596 hp hq
  obtain ⟨w456038, w475049⟩ := w415429 w921594 hΛ w559121 r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨w303567, w824431⟩ := w415429 w921594 hΛ w559121 r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at w456038
  rw [sub_self, zero_smul, sub_eq_zero] at w475049
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at w303567
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at w824431
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ w670995 s (s0 _ w303567) (s2 _ w824431)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ w125940 s (s1 _ w456038) (s0 _ w475049)
  obtain ⟨w087246, w105579, w358612, w862949, w343697, w330112⟩ := w012132 pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : v393366 d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have w563784 : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((w098477.sub_right w559121).smul_right I)).symm.eq)
  have ac : v393366 c (σ * c * σ) := by
    have z := w448358 (w487337 w466947 ad) (w487337 ad w466947)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * w563784) - w563784 * d * σ
    rwa [← hc, y] at z
  have w755921 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : v393366 p p' := by
    have z := w152333 (1 / 2) (w085152 ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [w755921, ← hp, y] at z
  have w564880 : v393366 q q' := by
    have z := w152333 (1 / 2) (w448358 ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [w755921, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + w105579 - qq - w087246 + w330112
  have w079641 : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + w358612 + w862949 + w343697
  refine ⟨⟨⟨w564880, qq, ap, pp, w087246, w105579, qp, w358612, w862949, w343697, w330112⟩, e, e'⟩, r, a, b, fun u =>
    ⟨w853133 ad sq u, w853133 w564880 qq u, w853133 ap pp u, ?_, ?_⟩⟩
  · have z := w142498 ad u
    rw [w079641, LinearMap.add_apply (_ * _), inner_add_right, ← w142498 w564880 u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := w142498 ap u
    rw [l1, ← w142498 w564880 u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end w675311.w776185.w971503
