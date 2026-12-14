import P.M73713
set_option autoImplicit false

noncomputable section
namespace w228282.w080348
open Matrix Complex w810138 w810138.w468798
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : w300491 G}

theorem v585129 (w568345 : w939296) {τ s : w300491 g} (h : τ ∈ w499241 g) (hs : s ∈ w739387 τ) {x : w300491 g} (e : x = s * (τ - v888293 τ)) :
    ∃ k : w300491 g, k.PosDef ∧ ((1 - v888293 x * x) * k).PosDef ∧ ((1 - x * v888293 x) * k).PosDef := by
  have z := ((w568345 g τ h).1 τ h).1.2
  have p := hs.2
  rw [(w568345 g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - v888293 τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : v888293 ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - v888293 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, w843325, ← neg_sub τ, b, show v888293 s = sᴴ from congrArg v888293 hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (v888293 ((1 - v888293 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, w843325, c] at q
  exact ⟨_, z, p, q⟩
theorem w272533 (w568345 : w939296) {τ τ' : w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) : IsUnit (τ' - v888293 τ).det := by
  have := ((w568345 g τ h).2.1 _ ((w568345 g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem w255389 {n : ℕ} (A : w300491 G) (L : (Fin n → ℂ) →ₗ[ℂ] w300491 G) (s : Set (Fin n → ℂ)) :
    w906474 ℂ (fun w => A + L w) s ∧ ∀ w y, w069117 ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem v460242 {n : ℕ} {Φ : (Fin n → ℂ) → w300491 G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = w069117 ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def w892880 (E : Matrix (Fin G) (Fin g) ℂ) : Set (w300491 G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ w499241 g}
abbrev w219224 (E : Matrix (Fin G) (Fin g) ℂ) (T' T : w300491 G) : w300491 G := 1 - E * Eᵀ - (T' - v888293 T) * (E * Eᵀ)
def w041028 (E : Matrix (Fin G) (Fin g) ℂ) (y : w300491 g) : w300491 G →ₗ[ℂ] w300491 g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def w161820 (H : v460876 G ℂ) (W : Submodule ℂ (v460876 G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, v888293 A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (w568345 : w939296) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem w670865 (A : w300491 G) : v888293 (Eᵀ * A * E) = Eᵀ * v888293 A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem w555564 : Eᵀ * (T' - v888293 T) * E = Eᵀ * T' * E - v888293 (Eᵀ * T * E) := by rw [w670865 hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem w347235 : Eᵀ * w219224 E T' T = -((Eᵀ * T' * E - v888293 (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← w555564 hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem w458033 (rel : (T' - T) * (1 + E * Eᵀ * X) = w219224 E T T * X) :
    (Eᵀ * T' * E - v888293 (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - v888293 (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (w219224 E T T), w347235 hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include w568345
theorem w166817 (h : T ∈ w892880 E) (h' : T' ∈ w892880 E) : IsUnit (w219224 E T' T) := by
  have n : -(E * (Eᵀ * T' * E - v888293 (Eᵀ * T * E))⁻¹ * Eᵀ) * w219224 E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, w347235 hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (w272533 w568345 h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - v888293 (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - v888293 T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, w219224]; abel)
theorem w967120 (h : T ∈ w892880 E) (w419095 : (w219224 E T T * X).IsSymm) : (w041028 E (Eᵀ * T * E - v888293 (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - v888293 (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : w041028 E (Eᵀ * T * E - v888293 (Eᵀ * T * E)) X = -((Eᵀ * T * E - v888293 (Eᵀ * T * E))⁻¹ * (Eᵀ * (w219224 E T T * X) * E) *
      (Eᵀ * T * E - v888293 (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, w347235 hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (w272533 w568345 h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, w419095.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem v779970 (h : T ∈ w892880 E) (w419095 : (w219224 E T T * X).IsSymm) (hs : w041028 E (Eᵀ * T * E - v888293 (Eᵀ * T * E)) X ∈ w739387 (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = w219224 E T T * X → T' ∈ w892880 E := by
  have u := w272533 w568345 h.2 h.2
  obtain ⟨a, -, b⟩ := (w568345 g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - v888293 (Eᵀ * T * E))⁻¹ + w041028 E _ X) * (Eᵀ * T * E - v888293 (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have w368920 : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := w419095.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, w368920, h.1.eq,
      show (v888293 T)ᵀ = v888293 T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, w368920, w219224] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := w458033 hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ w499241 g)) a
theorem v403300 (h : T ∈ w892880 E) (h' : T' ∈ w892880 E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = w219224 E T T * X ∧
    w041028 E (Eᵀ * T * E - v888293 (Eᵀ * T * E)) X ∈ w739387 (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, w219224 E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (w166817 w568345 hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = w219224 E T T * X := by
    simp only [w219224] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - v888293 (Eᵀ * T * E))⁻¹) (w458033 hE hc rel)
  simp only [mul_nonsing_inv _ (w272533 w568345 h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ w739387 _)) ((w568345 g _ h.2).1 _ h'.2).1⟩

theorem w667821 (u1 : w383021) (w780697 : w851666) {H : w300491 G → v460876 G ℂ}
    (hH : ∀ T ∈ w892880 E, IsUnit (v099498 (E * Eᵀ) T).det ∧ H T * v099498 (E * Eᵀ) T = v099498 (E * Eᵀ) T * v019152) (h : T ∈ w892880 E)
    {W : Submodule ℂ (v460876 G ℂ)} (w113447 : w161820 (H T) W) (w419095 : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → w300491 G) (Ξ : Fin n → w300491 G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ w892880 E | H T' - H T ∈ W}) ∧ w906474 ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : w300491 G, k.det ≠ 0 ∧ w073643 (Φ w) * k = v099498 (E * Eᵀ) T * fromRows (1 : w300491 G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', w161820 (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ w892880 E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := w166817 w568345 hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, w161820 (H T) W → ∀ X, w219224 E T T * X ∈ W.map (ev T) ↔ w391106 (v099498 (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [w889202 u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, w161820 (H T) W → ∀ T' ∈ w892880 E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = w219224 E T T * X → w041028 E _ X ∈ w739387 (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ w391106 (v099498 (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (v585129 w568345 h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (w272533 w568345 h.2 h.2)).symm).elim fun k ⟨w456038, w475049, w303567⟩ =>
      v957874 u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          w709195 w456038 w475049 w303567 (by rw [w670865 hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] w300491 G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (w219224 E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (w219224 E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have w556393 : ∀ w, w219224 E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have w129794 : ∀ X, w391106 (v099498 (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W w113447 X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, w321856, ⟨O, w802905, w538570⟩, -⟩ := w568345 g _ h.2
  let S := w041028 E (Eᵀ * T * E - v888293 (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' w739387 (Eᵀ * T * E)) => v779970 w568345 hE hc h (w419095 _ (w556393 w)) a
  have z : 0 ∈ S ⁻¹' w739387 (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ w739387 _)) ((w568345 g _ h.2).1 _ h.2).1
  have a1 := w255389 T (LinearMap.mulLeft ℂ (v888293 T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := w255389 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨w464246, w293545⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at w293545
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → w300491 G, Φ = fun w => (T + (v888293 T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace w464246 : w906474 ℂ Φ _ := hΦ ▸ w464246
  have rel : ∀ w ∈ S ⁻¹' w739387 (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = w219224 E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, w219224]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' w739387 (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      w219224 E (Φ w) T * L y := fun w a y => by
    rw [v460242 fun i j => w464246 i j w a, hΦ]
    refine (congrArg (· * _) (w293545 w a y)).trans ?_
    rw [(w780697 ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, w219224]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((v888293 T * e + (1 - e)) * L y - (T + (v888293 T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' w739387 (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, w321856.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, w464246,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((w166817 w568345 hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (w219224 E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert w802905.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [w538570]; exact and_iff_left (w967120 w568345 hE hc h (w419095 _ (w556393 w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W w113447 _ (m w a) _ (rel w a) a).2 ((e0 W w113447 _).1 (w556393 w))⟩
    · obtain ⟨X, r, s⟩ := v403300 w568345 hE hc h a
      obtain ⟨w, rfl⟩ := w129794 X ((ln W w113447 _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (w767986 (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : w300491 G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [w889202 u (rel w a) w113447.1 hT w113447.2.2 ((e0 W w113447 _).1 (w556393 w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (w129794 ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W w113447 _).1 (w556393 y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (w219224 E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (w300491 G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = w219224 E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := w577534 u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W w113447 X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end w228282.w080348
