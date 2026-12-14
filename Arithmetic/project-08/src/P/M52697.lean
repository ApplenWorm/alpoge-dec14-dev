module
public import P.M05031

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def w202729 {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma w444743 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (w202729 P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma w135821 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma w220889 (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

open Classical in
private lemma w963491 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have w315725 : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ w315725
    have w713276 : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ w713276
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have w180603 : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl w180603, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have w713276 : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ w713276
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have w507174 : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => w507174 h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne w507174, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

open Classical in
private lemma w329549 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, w667708, w607306, hxy'⟩ := w963491 τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, w731926⟩ := Point.some.inj hsum
  rw [w667708, map_addX] at hx₃
  rw [w667708, map_addY] at w731926
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have w445233 : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ w731926).symm
  exact w135821 (by rw [w607306, map_addX, ex]) (by rw [w607306, map_addY, w445233])

open Classical in
private lemma w711933 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

open Classical in
private lemma w810502 (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (w077334 : WeierstrassCurve K) (hW : W.map τ = w077334) (T : w077334.toAffine.Point) (w472461 : addOrderOf T = p)
    (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := w077334.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : (W.map σ).toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW
  have w733272 : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero w733272).mp (w220889 τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact w329549 τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← w472461, addOrderOf_nsmul_eq_zero]
  exact w711933 τ σ W hτ _ _ hsum

end Transfer

section w180110

private noncomputable def w771859 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private noncomputable def w988822 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : R :=
  (w771859 W x h p).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W (x k)) ^ 2

open Classical in
private lemma w497880 {R F : Type} [CommRing R] [Field F] (σ : R →+* F) (W : WeierstrassCurve R)
    (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R) (hh : h * 2 = 1) (p : ℕ)
    (T : WF.toAffine.Point) (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    (w955988 WF p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 WF ((k • T).xRep 0)) ^ 2 =
      σ (w988822 W x h p) := by
  subst hW
  have w845741 : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : w605643 (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [w605643, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : w413811 (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [w413811, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  have hq : w955988 (W.map σ) p T = (w771859 W x h p).map σ := by
    ext <;> simp only [w955988, w771859, ht, hw, w845741, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring
  rw [hq, map_Δ, w988822, map_mul, map_pow, map_prod]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [hx k hk]
  simp [w526547, map_b₂, map_b₄, map_b₆, map_ofNat σ]

end w180110

open Classical in
private lemma w649458 (hQ : w177429) {A K : Type} [CommRing A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [Nontrivial A] [Field K] (τ : A →+* K) (hτ : Function.Injective τ)
    (w700302 : WeierstrassCurve A) (W : WeierstrassCurve K) (w712313 : w700302.map τ = W) (p : ℕ)
    (hp : p.Prime) (h5 : 5 ≤ p) (T : W.toAffine.Point) (w472461 : addOrderOf T = p) (xA w989778 : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := W.toAffine) (τ (xA k)) (τ (w989778 k)) h)
    (w752557 : IsUnit w700302.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (w989778 k - w700302.toAffine.negY (xA k) (w989778 k)) ≠ 0 →
      IsUnit (w989778 k - w700302.toAffine.negY (xA k) (w989778 k))) :
    ¬IsUnit (w988822 w700302 xA (algebraMap ℚ A 2⁻¹) p - w700302.Δ ^ p) := by
  intro hunit
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let σ : A →+* A ⧸ M := Ideal.Quotient.mk M
  obtain ⟨T', hT', w977229⟩ := w810502 τ σ w700302 hτ p hp W w712313 T w472461 xA w989778 hxy w752557
    hu₁ hu₂
  have w701094 : (w700302.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (w752557.map σ).ne_zero
  have hL := hQ (A ⧸ M) (w700302.map σ) p T' w701094 hp h5 hT'
  have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have w263956 := w497880 σ w700302 (w700302.map σ) rfl xA _ hh p T' fun k hk => by
    rw [Finset.mem_Ico] at hk
    exact w977229 k (by omega) hk.2
  have h0 := (hunit.map σ).ne_zero
  rw [map_sub, ← w263956, hL, map_pow, map_Δ, sub_self] at h0
  exact h0 rfl

open Classical in
theorem w684368 : w164088 := by
  intro hQ K _ _ W p T hΔ hp h5 w472461
  by_contra w713276
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => w202729 (k • T) with hY
  set d := (w955988 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 -
    W.Δ ^ p with w760176
  have hd : d ≠ 0 := sub_ne_zero.mpr w713276
  set S₀ : Set K := {W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ⁻¹, d⁻¹} with w209012
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - W.toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have w704948 : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite w704948
  have m₀ : ∀ e ∈ S₀, e ∈ A := fun e he => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ he))))
  have w125775 : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have w117776 : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have w475709 : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have w132396 : ∀ k < p, (Y k - W.toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let w700302 : WeierstrassCurve A :=
    ⟨⟨W.a₁, m₀ _ (by simp [w209012])⟩, ⟨W.a₂, m₀ _ (by simp [w209012])⟩, ⟨W.a₃, m₀ _ (by simp [w209012])⟩,
      ⟨W.a₄, m₀ _ (by simp [w209012])⟩, ⟨W.a₆, m₀ _ (by simp [w209012])⟩⟩
  have w712313 : w700302.map τ = W := rfl
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, w125775 k h⟩ else 0
  let w989778 : ℕ → A := fun k => if h : k < p then ⟨Y k, w117776 k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (w989778 k) = Y k := fun k hk => by simp [w989778, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := W.toAffine) (τ (xA k)) (τ (w989778 k)) h := by
    intro k hk hkp
    have w713276 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [w472461]; exact hkp)
    obtain ⟨h, e⟩ := w444743 _ w713276
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp w713276
    rw [map_sub, hxA k hkp, hxA 1 hp1] at w713276
    refine IsUnit.of_mul_eq_one ⟨_, w475709 k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ w713276
  have hu₂ : ∀ k, 0 < k → k < p → τ (w989778 k - w700302.toAffine.negY (xA k) (w989778 k)) ≠ 0 →
      IsUnit (w989778 k - w700302.toAffine.negY (xA k) (w989778 k)) := by
    intro k _ hkp w713276
    rw [map_sub, ← map_negY, hxA k hkp, hyA k hkp] at w713276
    refine IsUnit.of_mul_eq_one ⟨_, w132396 k hkp⟩ (Subtype.ext ?_)
    change τ (w989778 k - w700302.toAffine.negY (xA k) (w989778 k)) * (Y k - W.toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ w713276
  have w752557 : IsUnit w700302.Δ := by
    refine IsUnit.of_mul_eq_one ⟨W.Δ⁻¹, m₀ _ (by simp [w209012])⟩ (Subtype.ext ?_)
    change τ w700302.Δ * W.Δ⁻¹ = 1
    rw [← map_Δ, w712313]
    exact mul_inv_cancel₀ hΔ
  have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have w118537 := w497880 τ w700302 W w712313 xA _ hh p T fun k hk => by
    rw [Finset.mem_Ico] at hk
    rw [hxA k hk.2]
  refine w649458 hQ τ hτ w700302 W w712313 p hp h5 T w472461 xA w989778 hxy w752557 hu₁ hu₂
    (IsUnit.of_mul_eq_one ⟨d⁻¹, m₀ _ (by simp [w209012])⟩ (Subtype.ext ?_))
  change τ (w988822 w700302 xA (algebraMap ℚ A 2⁻¹) p - w700302.Δ ^ p) * d⁻¹ = 1
  rw [map_sub, ← w118537, map_pow, ← map_Δ, w712313]
  exact mul_inv_cancel₀ hd

end w387988
