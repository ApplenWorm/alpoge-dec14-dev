import Mathlib

set_option autoImplicit false
noncomputable section
namespace w299695.v715206
open MvPolynomial IntermediateField

section
variable {σ κ : Type} [Field κ]
theorem w355342 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (q : Ideal (Polynomial R)) (hq : q.IsPrime) (h0 : q ≠ ⊥) (h : ∀ r : R, Polynomial.C r ∈ q → r = 0) :
    ∃ f, Irreducible f ∧ ∀ g, g ∈ q ↔ f ∣ g := by
  classical
  obtain ⟨f, hfq, hf⟩ := hq.exists_mem_prime_of_ne_bot h0
  have w795580 : f.natDegree ≠ 0 := by
    intro hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hfq hf
    exact hf.ne_zero (by rw [h _ hfq, map_zero])
  have hprim : f.IsPrimitive := hf.irreducible.isPrimitive w795580
  have hirr : Irreducible (f.map (algebraMap R (FractionRing R))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.1 hf.irreducible
  refine ⟨f, hf.irreducible, fun g => ⟨fun hg => ?_, fun hd => Ideal.mem_of_dvd _ hd hfq⟩⟩
  rcases dvd_or_isCoprime _ (g.map (algebraMap R (FractionRing R))) hirr with hd | ⟨a, b, hab⟩
  · exact hprim.dvd_of_fraction_map_dvd_fraction_map hd
  · exfalso
    obtain ⟨c, hc, hca⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
    obtain ⟨d, hd, hdb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
    have key : Polynomial.C d * IsLocalization.integerNormalization (nonZeroDivisors R) a * f +
        Polynomial.C c * IsLocalization.integerNormalization (nonZeroDivisors R) b * g =
        Polynomial.C (c * d) := by
      apply Polynomial.map_injective (algebraMap R (FractionRing R)) (IsFractionRing.injective R _)
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hca hdb
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hca, hdb, map_mul]
      linear_combination (Polynomial.C (algebraMap R (FractionRing R) c) *
        Polynomial.C (algebraMap R (FractionRing R) d)) * hab
    have hmem : Polynomial.C (c * d) ∈ q := key ▸
      q.add_mem (q.mul_mem_left _ hfq) (q.mul_mem_left _ hg)
    exact mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd) (h _ hmem)

theorem w457511 [Finite σ] (p : Ideal (MvPolynomial σ κ)) (hp : p.IsPrime) (h0 : p ≠ ⊥) (s : σ)
    (h : ∀ P ∈ p, s ∉ P.vars → P = 0) : ∃ C, Irreducible C ∧ ∀ P, P ∈ p ↔ C ∣ P := by
  classical
  let e : MvPolynomial σ κ ≃ₐ[κ] Polynomial (MvPolynomial {t // t ≠ s} κ) :=
    (renameEquiv κ (Equiv.optionSubtypeNe s)).symm.trans (optionEquivLeft κ {t // t ≠ s})
  have he : ∀ r, e.symm (Polynomial.C r) = rename Subtype.val r := by
    intro r
    simp only [e, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, optionEquivLeft_symm_apply,
      Polynomial.aevalTower_C, renameEquiv_apply, rename_rename]
    rfl
  have hC : ∀ r, Polynomial.C r ∈ p.comap e.symm.toRingHom → r = 0 := by
    intro r hr
    have hr' : rename Subtype.val r ∈ p := by simpa [he] using hr
    have hs : s ∉ (rename Subtype.val r).vars := by
      intro hs
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (vars_rename _ _ hs)
      exact t.2 ht
    exact rename_injective _ Subtype.val_injective (by simpa using h _ hr' hs)
  have w713276 : p.comap e.symm.toRingHom ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine fun hb => hx0 (e.injective ?_)
    have : e x ∈ p.comap e.symm.toRingHom := by simpa using hx
    rw [hb, Ideal.mem_bot] at this
    rw [this, map_zero]
  obtain ⟨f, hf, hq⟩ := w355342 _ (Ideal.comap_isPrime _ _) w713276 hC
  refine ⟨e.symm f, (MulEquiv.irreducible_iff e.symm.toMulEquiv).2 hf, fun P => ?_⟩
  have := hq (e P)
  rw [Ideal.mem_comap] at this
  change e.symm (e P) ∈ p ↔ _ at this
  rw [AlgEquiv.symm_apply_apply] at this
  rw [this, ← map_dvd_iff e.symm, AlgEquiv.symm_apply_apply]
end

variable {A E : Type} [Field A] [Algebra A ℂ] [Field E] [Algebra E ℂ] {n n' : ℕ} {B B' : Set ℂ}

def v893965 (A : Type) [Field A] [Algebra A ℂ] (n : ℕ) (B : Set ℂ) : Prop :=
  ∃ L : IntermediateField A ℂ, FiniteDimensional A L ∧ Module.finrank A L ≤ n ∧ B ⊆ L

theorem v893965.over (h : v893965 A n B) (hE : ∀ a, algebraMap A ℂ a ∈ (algebraMap E ℂ).fieldRange) : v893965 E n B := by
  obtain ⟨L, h1, h2, h3⟩ := h
  letI : Algebra A E := ((algebraMap E ℂ).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap A ℂ).codRestrict _ hE)).toAlgebra
  haveI : IsScalarTower A E ℂ := .of_algebraMap_eq fun a =>
    (RingHom.rangeRestrictFieldEquiv_apply_symm_apply (algebraMap E ℂ) ⟨_, hE a⟩).symm
  have h4 := adjoin_rank_le_of_isAlgebraic_right E L
  rw [← Module.finrank_eq_rank A L] at h4
  exact ⟨adjoin E L, Module.rank_lt_aleph0_iff.1 (h4.trans_lt Cardinal.natCast_lt_aleph0),
    (Module.finrank_le_of_rank_le h4).trans h2, h3.trans (subset_adjoin _ _)⟩

theorem v893965.trans (h : v893965 A n B) (h' : ∀ L : IntermediateField A ℂ, B ⊆ L → v893965 L n' B') : v893965 A (n * n') B' := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', h4, h5, w911673⟩ := h' L h3
  refine ⟨L'.restrictScalars A, Module.Finite.trans (R := A) L L', ?_, w911673⟩
  exact (Module.finrank_mul_finrank A L L').symm.trans_le (Nat.mul_le_mul h2 h5)

theorem v893965.v807101 (h : v893965 A n B) : FiniteDimensional A (adjoin A B) ∧ Module.finrank A (adjoin A B) ≤ n := by
  obtain ⟨L, h1, h2, h3⟩ := h
  have h4 : IntermediateField.adjoin A B ≤ L := adjoin_le_iff.2 h3
  exact ⟨.of_injective (inclusion h4).toLinearMap (inclusion_injective h4), (finrank_le_of_le_right h4).trans h2⟩

theorem w139191 {ζ : ℂ} {z : ℕ} (hz : 0 < z) (h : ζ ^ z = 1) : v893965 A z {ζ} := by
  have hm := Polynomial.monic_X_pow_sub_C (1 : A) hz.ne'
  have h0 : Polynomial.aeval ζ (Polynomial.X ^ z - Polynomial.C (1 : A)) = 0 := by simp [h]
  have hi : IsIntegral A ζ := ⟨_, hm, h0⟩
  refine ⟨A⟮ζ⟯, adjoin.finiteDimensional hi, ?_, subset_adjoin _ _⟩
  rw [adjoin.finrank hi]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd A ζ h0) hm.ne_zero).trans_eq Polynomial.natDegree_X_pow_sub_C

theorem w953023 {ν σ : Type} [Fintype σ] {c : ν → ℂ} {q : σ → ℂ} (h : ∀ s, q s ∈ adjoin A (Set.range c)) :
    ∃ (P : σ → MvPolynomial ν A) (t : ℂ), t ≠ 0 ∧ ∀ s, aeval c (P s) = t * q s := by
  classical
  have : ∀ s, ∃ r u : MvPolynomial ν A, aeval c u ≠ 0 ∧ aeval c r = aeval c u * q s := fun s => by
    obtain ⟨r, u, e⟩ := (mem_adjoin_range_iff _ _ _).1 (h s)
    by_cases h0 : aeval c u = 0
    · exact ⟨0, 1, by simp, by simp [e, h0]⟩
    · exact ⟨r, u, h0, by rw [e, mul_div_cancel₀ _ h0]⟩
  choose r u h1 h2 using this
  refine ⟨fun s => r s * ∏ j ∈ Finset.univ.erase s, u j, ∏ j, aeval c (u j),
    Finset.prod_ne_zero_iff.2 fun j _ => h1 j, fun s => ?_⟩
  rw [map_mul, map_prod, h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  ring

variable {w : ℕ}

theorem w266614 (l : Fin (w + 1)) (P : MvPolynomial (Fin w) A) : l ∉ (rename l.succAbove P).vars := fun h => by
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Fin.succAbove_ne l t ht

theorem w283604 (y : Fin (w + 1) → ℂ) (l : Fin (w + 1)) (h : v893965 (adjoin A (Set.range (y ∘ l.succAbove))) n {y l}) :
    ∃ Q : MvPolynomial (Fin (w + 1)) A, Q ≠ 0 ∧ Q.degreeOf l ≤ n ∧ aeval y Q = 0 := by
  obtain ⟨h1, h2⟩ := h.v807101
  have hi : IsIntegral (adjoin A (Set.range (y ∘ l.succAbove))) (y l) :=
    (isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic
      (AdjoinSimple.gen (adjoin A (Set.range (y ∘ l.succAbove))) (y l)))).isIntegral
  rw [adjoin.finrank hi] at h2
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = minpoly (adjoin A (Set.range (y ∘ l.succAbove))) (y l) := ⟨_, rfl⟩
  obtain ⟨H, t, ht, hH⟩ := w953023 (A := A) (c := y ∘ l.succAbove)
    (q := fun i : Fin (χ.natDegree + 1) => (χ.coeff i : ℂ)) fun i => (χ.coeff i).2
  have key : ∀ T, aeval (Function.update y l T) (∑ i, rename l.succAbove (H i) * X l ^ (i : ℕ)) =
      t * Polynomial.aeval T χ := fun T => by
    have e : Function.update y l T ∘ l.succAbove = y ∘ l.succAbove :=
      funext fun i => Function.update_of_ne (Fin.succAbove_ne l i) _ _
    simp only [map_sum, map_mul, map_pow, aeval_rename, e, hH, aeval_X, Function.update_self,
      Polynomial.aeval_eq_sum_range, Finset.sum_range, Finset.mul_sum, mul_assoc]
    rfl
  refine ⟨∑ i, rename l.succAbove (H i) * X l ^ (i : ℕ), fun h0 => ?_, ?_, ?_⟩
  · refine ((minpoly.monic hi).map (algebraMap _ ℂ)).ne_zero (Polynomial.funext fun T => ?_)
    have := key T
    rw [h0, map_zero, eq_comm, mul_eq_zero, or_iff_right ht, hχ] at this
    rw [Polynomial.eval_map_algebraMap, this, Polynomial.eval_zero]
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => (degreeOf_mul_le _ _ _).trans ?_)
    rw [not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 (w266614 l _)), zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    have := i.2
    rw [← hχ] at h2
    simp only [degreeOf_X, if_true]
    omega
  · have := key (y l)
    rwa [Function.update_eq_self, show Polynomial.aeval (y l) χ = 0 by rw [hχ, minpoly.aeval], mul_zero] at this

theorem w243654 (y : Fin (w + 1) → ℂ) (l : Fin (w + 1)) : AlgebraicIndependent A (y ∘ l.succAbove) ↔
    ∀ P : MvPolynomial (Fin (w + 1)) A, aeval y P = 0 → l ∉ P.vars → P = 0 := by
  rw [algebraicIndependent_iff]
  refine ⟨fun h P h0 hl => ?_, fun h Q h0 => rename_injective _ l.succAbove_right_injective ?_⟩
  · obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P l.succAbove l.succAbove_right_injective fun a ha =>
      Fin.exists_succAbove_eq (by rintro rfl; exact hl ha)
    rw [h Q (by rwa [aeval_rename] at h0), map_zero]
  · rw [map_zero]
    exact h _ (by rwa [aeval_rename]) (w266614 l Q)

theorem w424925 {κ : Type} (x : κ → ℂ) (hj : ∃ j : Fin w → κ, AlgebraicIndependent A (x ∘ j))
    (h : ∀ j : Fin w → κ, AlgebraicIndependent A (x ∘ j) → ∀ c, v893965 (adjoin A (Set.range (x ∘ j))) n {x c})
    (i : Fin (w + 1) → κ) : ∃ R : MvPolynomial (Fin (w + 1)) A, R ≠ 0 ∧ R.totalDegree ≤ (w + 1) * n ∧ aeval (x ∘ i) R = 0 := by
  classical
  obtain ⟨j, hj⟩ := hj
  have hex : ∃ k, ∃ (i' : Fin (w + 1) → κ) (l : Fin (w + 1)), AlgebraicIndependent A ((x ∘ i') ∘ l.succAbove) ∧
      i' l = i l ∧ (Finset.univ.filter fun a => i' a ≠ i a).card = k := ⟨_, Fin.cons (i 0) j, 0, hj, rfl, rfl⟩
  obtain ⟨i', l₀, h1, h2, h3⟩ := Nat.find_spec hex
  have hQ := fun l hl => w283604 (x ∘ i') l (h (i' ∘ l.succAbove) hl (i' l))
  obtain ⟨R, hR, hd⟩ := w457511 (RingHom.ker (aeval (x ∘ i') : MvPolynomial _ A →ₐ[A] ℂ)) (RingHom.ker_isPrime _)
    (fun h0 => by
      obtain ⟨Q, w087246, -, w358612⟩ := hQ l₀ h1
      exact w087246 (h0.le w358612)) l₀ ((w243654 _ _).1 h1)
  have hle : ∀ P, P ≠ 0 → aeval (x ∘ i') P = 0 → ∀ l, R.degreeOf l ≤ P.degreeOf l := fun P h0 hP l => by
    obtain ⟨Q, rfl⟩ := (hd P).1 hP
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    omega
  have hind : ∀ l ∈ R.vars, AlgebraicIndependent A ((x ∘ i') ∘ l.succAbove) := fun l hl =>
    (w243654 _ _).2 fun P hP hl' => by_contra fun h0 => by
      have := hle P h0 hP l
      rw [mem_vars_iff_degreeOf_ne_zero] at hl hl'
      omega
  refine ⟨R, hR.ne_zero, Finset.sup_le fun m hm => ?_, ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    refine (Finset.sum_le_card_nsmul _ _ n fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans (by simp)
    by_cases hl : l ∈ R.vars
    · obtain ⟨Q, w087246, w105579, w358612⟩ := hQ l (hind l hl)
      exact (hle Q w087246 w358612 l).trans w105579
    · rw [mem_vars_iff_degreeOf_ne_zero] at hl
      omega
  · refine Eq.trans (hom_congr_vars (f₁ := (aeval (x ∘ i) : MvPolynomial _ A →ₐ[A] ℂ).toRingHom)
      (f₂ := (aeval (x ∘ i') : MvPolynomial _ A →ₐ[A] ℂ).toRingHom) (by ext; simp) (fun l hl _ => ?_) rfl) ((hd R).2 dvd_rfl)
    suffices i' l = i l by simp [this]
    by_contra w713276
    refine Nat.find_min hex (m := (Finset.univ.filter fun a => Function.update i' l (i l) a ≠ i a).card) ?_
      ⟨_, l, ?_, Function.update_self .., rfl⟩
    · rw [← h3]
      refine Finset.card_lt_card ⟨fun a ha => ?_, fun hs => by simpa using @hs l (by simpa using w713276)⟩
      by_cases w789970 : a = l
      · simp [w789970] at ha
      · simpa [w789970] using ha
    · convert hind l hl using 1
      exact funext fun a => congrArg x (Function.update_of_ne (Fin.succAbove_ne l a) _ _)

theorem v134199 {k : ℕ} (R : MvPolynomial (Fin k) A) (hR : R ≠ 0) : ∃ P : MvPolynomial (Fin (k + 1)) A, P ≠ 0 ∧
    P.IsHomogeneous R.totalDegree ∧ ∀ y : Fin k → ℂ, aeval (Fin.cons 1 y : Fin (k + 1) → ℂ) P = aeval y R := by
  have key : ∀ (S : Type) [CommRing S] [Algebra A S] (y : Fin k → S), aeval (Fin.cons 1 y : Fin (k + 1) → S)
      (∑ i ∈ Finset.range (R.totalDegree + 1), X 0 ^ (R.totalDegree - i) * rename Fin.succ (homogeneousComponent i R)) =
        aeval y R := fun S _ _ y => by
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [map_sum, map_mul, map_pow, aeval_X, Fin.cons_zero, one_pow, one_mul, aeval_rename]
    rfl
  refine ⟨_, fun h0 => hR ?_, IsHomogeneous.sum _ _ _ fun i hi => ?_, key ℂ⟩
  · have := key _ (X : Fin k → MvPolynomial (Fin k) A)
    rwa [h0, map_zero, aeval_X_left_apply, eq_comm] at this
  · have := (isHomogeneous_X_pow (R := A) (0 : Fin (k + 1)) (R.totalDegree - i)).mul
      ((homogeneousComponent_isHomogeneous i R).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this

end w299695.v715206
