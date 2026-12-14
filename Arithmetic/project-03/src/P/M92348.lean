import P.M17601

noncomputable section

namespace w439130.w611278.Dual

namespace w387226

open MvPolynomial

variable {F : Type} [Field F]

def w584075 (W : WeierstrassCurve.Projective F) : Cubic (MvPolynomial (Fin 2) F) :=
  ⟨-1, -(C W.a₂ * X 1), C W.a₁ * X 0 * X 1 - C W.a₄ * X 1 ^ 2,
    X 0 ^ 2 * X 1 + C W.a₃ * X 0 * X 1 ^ 2 - C W.a₆ * X 1 ^ 3⟩

theorem w302958 (W : WeierstrassCurve.Projective F) :
    finSuccEquiv F 2 W.polynomial = (w584075 W).toPoly := by
  have h0 : finSuccEquiv F 2 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : finSuccEquiv F 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have h2 : finSuccEquiv F 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have hC : ∀ a : F, finSuccEquiv F 2 (C a) = Polynomial.C (C a) := fun a => by
    have := (finSuccEquiv F 2).commutes a
    rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at this
  rw [WeierstrassCurve.Projective.polynomial]
  simp only [map_sub, map_add, map_mul, map_pow, h0, h1, h2, hC, w584075, Cubic.toPoly, map_neg,
    map_one]
  ring

theorem w738878 (W : WeierstrassCurve.Projective F) : Irreducible (w584075 W).toPoly := by
  have ha : (w584075 W).a ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hP : (Ideal.span {(X 1 : MvPolynomial (Fin 2) F)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ ?_
  · rw [Cubic.leadingCoeff_of_a_ne_zero ha]
    intro h
    have h' : (-1 : MvPolynomial (Fin 2) F) ∈ Ideal.span {X 1} := h
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using neg_mem h'))
  · intro n hn
    rw [Cubic.degree_of_a_ne_zero ha] at hn
    have hn3 : n < 3 := by exact_mod_cast hn
    interval_cases n
    · rw [Cubic.coeff_eq_d, Ideal.mem_span_singleton]
      exact ⟨X 0 ^ 2 + C W.a₃ * X 0 * X 1 - C W.a₆ * X 1 ^ 2, by simp only [w584075]; ring⟩
    · rw [Cubic.coeff_eq_c, Ideal.mem_span_singleton]
      exact ⟨C W.a₁ * X 0 - C W.a₄ * X 1, by simp only [w584075]; ring⟩
    · rw [Cubic.coeff_eq_b, Ideal.mem_span_singleton]
      exact ⟨-C W.a₂, by simp only [w584075]; ring⟩
  · rw [Cubic.degree_of_a_ne_zero ha]; norm_num
  · rw [Cubic.coeff_eq_d, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hq' : (X 0 ^ 2 * X 1 + C W.a₃ * X 0 * X 1 ^ 2 - C W.a₆ * X 1 ^ 3 : MvPolynomial (Fin 2) F) =
        X 1 ^ 2 * q := hq
    have h1 : (X 1 : MvPolynomial (Fin 2) F) * (X 1 * q - C W.a₃ * X 0 * X 1 + C W.a₆ * X 1 ^ 2) =
        X 1 * X 0 ^ 2 := by linear_combination -hq'
    have h2 := congrArg (eval ![1, 0]) (mul_left_cancel₀ (X_ne_zero 1) h1)
    simp at h2
  · intro r ⟨g, hg⟩
    have h := congrArg (fun p => Polynomial.coeff p 3) hg
    simp only [Cubic.coeff_eq_a, Polynomial.coeff_C_mul] at h
    have h' : (-1 : MvPolynomial (Fin 2) F) = r * g.coeff 3 := h
    exact isUnit_iff_exists_inv.mpr ⟨-g.coeff 3, by linear_combination h'⟩

theorem w283487 (W : WeierstrassCurve.Projective F) : Prime W.polynomial := by
  have h := w738878 W
  rw [← w302958] at h
  exact ((MulEquiv.irreducible_iff (finSuccEquiv F 2)).mp h).prime

theorem w743904 [IsAlgClosed F] (W : WeierstrassCurve.Projective F)
    (p : MvPolynomial (Fin 3) F) (hp : ∀ y, W.Equation y → eval y p = 0) : W.polynomial ∣ p := by
  have hprime : (Ideal.span {W.polynomial}).IsPrime :=
    (Ideal.span_singleton_prime (w283487 W).ne_zero).mpr (w283487 W)
  have hmem : p ∈ vanishingIdeal F (zeroLocus F (Ideal.span {W.polynomial})) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    exact hp y (hy W.polynomial (Ideal.subset_span rfl))
  rwa [vanishingIdeal_zeroLocus_eq_radical, hprime.radical, Ideal.mem_span_singleton] at hmem

theorem w057492 (W : WeierstrassCurve.Projective F) [W.IsElliptic] {y : Fin 3 → F}
    (hy : y ≠ 0) (he : W.Equation y) : W.Nonsingular y := by
  by_cases hz : y 2 = 0
  · have hx : y 0 = 0 :=
      pow_eq_zero_iff three_ne_zero |>.mp ((WeierstrassCurve.Projective.equation_of_Z_eq_zero hz).mp he)
    have h1 : y 1 ≠ 0 := by
      intro h1; apply hy; funext i; fin_cases i <;> simp [hx, h1, hz]
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨he, Or.inr ?_⟩
    simpa [hx] using pow_ne_zero 2 h1
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp he)

open Classical in
theorem w253708 [IsAlgClosed F] [CharZero F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] : Nat.card {P : W.Point // 2 • P = 0} = 4 := by
  set ψ := W.twoTorsionPolynomial
  have ha : ψ.a ≠ 0 := by simp [ψ, WeierstrassCurve.twoTorsionPolynomial]
  have hd : ψ.discr ≠ 0 := W.twoTorsionPolynomial_discr_ne_zero
    (isUnit_iff_ne_zero.mpr two_ne_zero) W.isUnit_Δ
  have h3 := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id F) ha (IsAlgClosed.splits _) hd
  have w428092 : Cubic.map (RingHom.id F) ψ = ψ := rfl
  rw [w428092] at h3
  have hmem : ∀ x, x ∈ ψ.roots.toFinset ↔ 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    intro x
    rw [Multiset.mem_toFinset, Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero ha)]
    rfl
  have two : (2 : F) ≠ 0 := two_ne_zero
  have hns : ∀ x, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 →
      W.Nonsingular x (-(W.a₁ * x + W.a₃) / 2) := fun x hx => by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx
    linear_combination (-1 / 4 : F) * hx
  have htwo : ∀ x y (h : W.Nonsingular x y),
      (2 • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ 2 * y + W.a₁ * x + W.a₃ = 0) := by
    intro x y h
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY]
    constructor
    · rintro ⟨-, h⟩; linear_combination h
    · intro h'; exact ⟨rfl, by linear_combination h'⟩
  let f : Option {x // x ∈ ψ.roots.toFinset} → {P : W.Point // 2 • P = 0}
    | none => ⟨0, smul_zero _⟩
    | some x => ⟨.some x.1 _ (hns x.1 ((hmem x.1).mp x.2)),
        (htwo _ _ _).mpr (by ring)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | ⟨x, hx⟩) (_ | ⟨x', hx'⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · exact absurd (congrArg Subtype.val h) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · have h1 := congrArg Subtype.val h
        simp only [f, WeierstrassCurve.Affine.Point.some.injEq] at h1
        simp [h1.1]
    · rintro ⟨_ | ⟨x, y, h⟩, hP⟩
      · exact ⟨none, rfl⟩
      · have h2 := (htwo x y h).mp hP
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        have hx : x ∈ ψ.roots.toFinset := (hmem x).mpr (by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination (2 * y + W.a₁ * x + W.a₃) * h2 - 4 * heq)
        refine ⟨some ⟨x, hx⟩, Subtype.ext ?_⟩
        simp only [f, WeierstrassCurve.Affine.Point.some.injEq, true_and]
        linear_combination (-1 / 2 : F) * h2
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe, h3]

open Classical in
theorem w987867 [IsAlgClosed F] [CharZero F] (W : WeierstrassCurve.Projective F)
    [W.IsElliptic] : Nat.card {P : W.Point // 2 • P = 0} = 4 := by
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv W
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv fun P => ?_), w253708]
  change 2 • P = 0 ↔ 2 • e P = 0
  rw [← map_nsmul, e.map_eq_zero_iff]

end w387226

theorem w239535 : w387226 := fun W _ =>
  ⟨w387226.w283487 W, w387226.w743904 W,
    fun _ hy he => w387226.w057492 W hy he, w387226.w987867 W⟩

end w439130.w611278.Dual
