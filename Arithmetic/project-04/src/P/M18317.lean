module
public import P.M40439
public import P.M76378
public import P.M86454
public import P.M76744
public import P.M08320
public import P.M00961
public import P.M29589
public import P.M98743
public import P.M94054

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma w278680 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma w884909 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (w520342 k p W P) =
      w520342 k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [w520342, w278680, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma w614897 {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma w944632 {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact w573381 ((smul_eq_zero.1 this).resolve_left hB)

private lemma w277442 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : w891620 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    have w795422 := congrArg Complex.re h0
    simp at w588651 w795422
    have hc : g 1 0 = 0 := by
      rcases w588651 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using w795422
    have w557112 := g.2
    rw [Matrix.det_fin_two] at w557112
    simp [hc, hd] at w557112
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma w094877 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : w891620 X τ σ)
    (hY : w891620 Y σ ρ) : w891620 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma w115304 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : w891620 A τ τ) : w891620 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  w094877 (w094877 (w277442 g⁻¹ (inv_smul_smul g τ)) h) (w277442 g rfl)

private lemma w518893 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : w891620 X τ τ) :
    w891620 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma w973950 {c : ℕ} (hc : c = 0 ∨ c = 1728) : w949631 (w130661 c) = c := by
  rcases hc with rfl | rfl
  · have h : w130661 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [w130661, UpperHalfPlane.ρ]
    rw [h, w002640]
    simp
  · have h : w130661 1728 = UpperHalfPlane.I := by simp [w130661]
    rw [h, w308344]
    norm_num

private lemma w381707 {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    w420111 (W.map f) = f (w420111 W) := by
  simp [w420111, map_div₀, map_pow]

private lemma w386365 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • w130661 c) = g • w130661 c) :
    ∃ U₀ ∈ w270725 c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (w976367 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem w706153 (hT : w434199) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (w420111 W = 0 ∧ l % 3 = 1) ∨ (w420111 W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (w632122 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w067073 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (w632122.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ w891620 A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = w632122 := by
  classical
  have w122007 : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, w455007, -⟩ := id hτ
  have w843004 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have w610478 : w949631 τ = (ι.comp (algebraMap K L)) (w420111 W) := by
    rw [w432647 hT.w383786 _ w843004 Λ hΛ τ w455007, w381707]
  obtain ⟨c, hc, hjc, w005232⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ w420111 W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • w130661 c = τ :=
    (hT.w084097.2 _ _).1 (by rw [w973950 hc, w610478, hjc, map_natCast])
  obtain ⟨A₀, hA₀, w391915⟩ := w302380 c l hl w005232
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with w948971
  have hA : A.det = l := by
    rw [w948971, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have w807303 : w891620 A τ τ := by
    rw [← hg]
    exact w115304 g w391915
  set k := w944130 c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => w520342 k p W (e v) with w248233
  have w943557 : ∀ v, v ≠ 0 → ι (Ξ v) = w258430 k p * w709496 k p v τ := fun v w573381 =>
    w476850 ι p W e he τ hτ hΔ k v w573381
  have w815067 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 w159769)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have w911673 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have w258551 : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro w911673
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' w911673
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ w815067) (Ideal.mul_mem_right _ _ w911673)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v w573381 =>
    w499350 hT ι p w hl τ A hA w807303 k v w573381 _ (w943557 v w573381)
  have w779677 : ∀ v, σ (Ξ v) = Ξ (w632122.mulVec v) := fun v => by
    simp only [w248233, w884909, w067073]
  have w713276 : ∀ v, v ≠ 0 → w632122.mulVec v ≠ 0 := by
    intro v w573381 h
    have h1 := w067073 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact w573381 (he.1 (by rw [h2, map_zero]))
  have w613992 : ∀ v, v ≠ 0 → w.valuation L (Ξ (w632122.mulVec v) - Ξ v ^ l) < 1 := fun v w573381 => by
    rw [← w779677 v]
    exact hσ _ (hint v w573381)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (w984049 hT ι p w122007 w w258551 c g Ξ
      (fun v w573381 => by rw [hg]; exact w943557 v w573381) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (w270725 c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have w955638 : μ.card ≤ 6 := Finset.card_image_le.trans (w542371 c)
  have w380722 : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := w386365 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (w351488 c)⟩
  have w563267 : ∀ V ∈ μ, ∃ U : SL(2, ℤ), w891620 U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, w277442 _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (w976367 c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have w493342 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have w428092 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have w907695 : B.det = l := by
    rw [hB, w428092, ← RingHom.map_det, hA]
    simp
  have w068587 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v w573381 =>
    w944632 (w907695 ▸ w493342) w573381
  have w166132 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [w428092, w428092, w428092, map_mul]
  rcases w779747 hT ι p l hl w356582 w159769 w w815067 τ A hA w807303 k Ξ w943557 with h1 | h2
  ·
    have w167635 : ∀ a, ∃ U ∈ μ, w632122.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (w632122.mulVec a)) < 1 :=
        w614897 _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact w613992 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (w068587 a ha) (w713276 a ha) hc
      exact ⟨_, w380722 U hU, heq⟩
    obtain ⟨V, hV, w940844⟩ := hT.linear p μ w632122 B w122007 w955638 w167635
    obtain ⟨U, w289783, rfl⟩ := w563267 V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      w094877 w807303 w289783, ?_⟩
    rw [w166132, w940844]
  ·
    have w167635 : ∀ a, ∃ U ∈ μ, (w632122 * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero w493342 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (w632122.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact w614897 _ (w613992 _ (w068587 a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (w713276 _ (w068587 a ha)) hc
      refine ⟨_, w380722 U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, w940844⟩ := hT.linear p μ (w632122 * B) _ w122007 w955638 w167635
    have w651705 : w632122 = V * B.adjugate := by
      have h3 : (l : ZMod p) • w632122 = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) w940844
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, w907695, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ w493342 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, w428092, w428092, RingHom.map_adjugate]
    have w142861 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, w289783, rfl⟩ := w563267 V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, w142861, one_mul],
      w094877 (w518893 w807303) w289783, ?_⟩
    rw [w166132, hadj, w651705]

end w387988
