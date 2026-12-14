module
public import P.M35595
public import P.M55220
public import P.M21616
public import P.M85986
public import P.M06321

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w663736

open Polynomial IntermediateField
open w439130.w843312 (v022011 v607959 w358831 w189505 w520575
  w327568)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem w914292 [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : w358831 F K O) (w290170 : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, v022011 K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := w439130.w843312.w003775.w557687 hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c ↦
    (w439130.w843312.w003775.w809040 s c).2 c.2 O hO w290170
  let φ : C →+* O := (algebraMap C K).codRestrict O w731079
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, w538510⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply w538510
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have w539633 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact w055743
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b w539633, div_one]
    exact (O.valuation_le_one_iff _).2 (w731079 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have w462571 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have w762077 : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := w462571 a ha0
    obtain ⟨n, hn⟩ := w462571 b w055743
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 w055743)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have w151901 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := w462571 c hc0
  have w591162 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have w143865 : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at w151901; exact lt_irrefl _ w151901
  have w528902 : O.valuation π ≠ 0 := by
    intro h
    have w697155 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow w143865] at hn
    exact w697155 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne w591162 fun h ↦ by
    rw [hn, h, one_pow] at w151901; exact lt_irrefl _ w151901
  exact ⟨π, w439130.w843312.w790076.w050839 (ψ ϖ).2 hlt
    (fun h ↦ w528902 (by rw [h, map_zero])) w762077, w762077⟩

private theorem w652336 {O : ValuationSubring K} {π x : K} (w452736 : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have w961853 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr w961853) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ w961853) hab

private theorem v827835 [CharZero F] {O : ValuationSubring K} (hO : w358831 F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine w439130.w843312.w666997.w904435
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem w864504 [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = w189505 F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    w439130.w843312.w666997.w355651 ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem w112508 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : w358831 F K O) {π : K}
    (hπ : v022011 K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have w628411 := w439130.w843312.w867230.w437477 hO hπ
  have := w439130.w843312.w477040.v805912 ht hfin w628411
  exact (w439130.w843312.w666997.w738760 w628411).1

private theorem w833958 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : v607959 F K t p O) {π : K}
    (hπ : v022011 K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have w190203 : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, w322930, hw1, w683248⟩ :=
    w439130.w843312.w666997.w871312 hO hp w190203 hπ
  refine ⟨m + 1, w, m.succ_pos, w322930, hw1, w683248, ?_⟩
  have w378312 := (w439130.w843312.w666997.w738760 (K := K) ht).1
  have w372603 : D π = w189505 F K t π := by
    rw [w864504 ht D w378312 π, hD, mul_one]
  have w452736 : π ≠ 0 := hπ.2.1
  have w961853 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  have hs0 : w189505 F K t π ≠ 0 := by
    intro h0
    apply w112508 ht hfin hO.1 hπ
    rw [w439130.w843312.w666997.w355651 ht w378312 π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := w327568 w520575 F K t p O π ht hfin hp hO hπ
  have w966046 : w189505 F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 w190203) w452736
  have hX := w439130.w843312.w666997.w904435 w966046 h1 (by rwa [inv_div])
  rw [← w372603, w683248, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq w961853] at hX
  exact hX

private theorem w302486 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : w358831 F K O) {π : K} (hπ : v022011 K O π) {e : ℕ}
    (w036682 : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [w864504 ht D (w112508 ht hfin hO hπ) u, map_mul, mul_assoc, w036682]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (w520575 F K t ht hfin O π hO hπ u hu))

private theorem w150548 (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem w322006 (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem w778758 (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem w851769 {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (w722735 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have w110784 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic w110784.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, w722735]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem w275134 {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : v607959 F K t p O)
    (w190203 : aeval t p ≠ 0) {π : K} (hπ : v022011 K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (w683248 : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨w997113, w452736, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π w997113).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have w026012 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [w683248, map_mul, hw1, mul_one, map_pow]
  have w713276 : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij w862095 heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have w041014 : (d : K) ≠ 0 := by exact_mod_cast hd
    have w621862 : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i w026012) heq, mul_comm]
    have w107972 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr w041014) hcd
    rcases w439130.w843312.w666997.w381417 hO hp w190203 (SetLike.coe_mem _) w621862
      with h1 | h1
    · rw [w107972] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [w107972, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr w026012) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have w163131 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact w713276 _ _ _ _ hgn w163131 hl j.2
      · exact (w713276 _ _ _ _ w163131 hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast w163131) (pow_ne_zero _ w452736) heq
  simpa using hli.fintype_card_le_finrank

private theorem w536196 {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : w358831 F K O) (w686547 : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (w187995.w149252 hfin hO w686547 (fun p hp => not_lt.mpr (h p hp)) x)

private theorem w623822 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (w022361 : w887255 P t y) (w295639 : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : w358831 F K O) (w686547 : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := w022361.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (w022361.natDegree_eq ▸ w022361.natDegree_pos)
  by_cases w264725 : ∀ x : K, x ∈ O
  · exact w264725 _
  push Not at w264725
  obtain ⟨x₀, hx₀⟩ := w264725
  obtain ⟨p, hp, w964017⟩ := w536196 hfin hO w686547 hx₀
  have w175621 : v607959 F K t p O := ⟨hO, w686547, w964017⟩
  obtain ⟨π, hπ, w762077⟩ := w914292 ht hO w686547 ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, w322930, hw1, w683248, w036682⟩ := w833958 ht hfin D hD hp w175621 hπ
  have w152060 := w112508 ht hfin hO hπ
  have w452736 : π ≠ 0 := hπ.2.1
  have w922674 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have w961853 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at w036682
    have w372603 : O.valuation (D π) = 1 := mul_right_cancel₀ w961853 (w036682.trans (one_mul _).symm)
    rw [w864504 ht D w152060 f]
    exact mul_mem (w520575 F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp w372603.le)
  obtain ⟨c, hc⟩ := hdisc
  have w515693 : aeval t c ∈ O := w439130.w843312.w666997.w713358 hO w686547 c
  have w008085 : aeval t P.discr ∈ O := w439130.w843312.w666997.w713358 hO w686547 _
  have w289730 : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr w008085) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr w515693)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have w598112 : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => w439130.w843312.w666997.w713358 hO w686547 g)
    have hint : IsIntegral O y := ⟨P.map ψ, w295639.map ψ, by rw [eval₂_map]; exact w022361.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have w722735 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨w686547, Set.singleton_subset_iff.mpr w598112⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := w022361.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), w295639.leadingCoeff, mul_one] at hab
  have w000881 := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, w022361.root, zero_mul, zero_add, eval₂_C] at w000881
  have hbO : b.eval₂ φ y ∈ O := w722735 (w322006 t y b)
  have w204069 : u ∈ O := w722735 (w322006 t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation w000881
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, w289730] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr w204069) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have w868228 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨w686547,
      Set.insert_subset_iff.mpr ⟨w598112, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have w412798 : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have w051693 : D t ∈ B := by rw [hD]; exact B.one_mem
  have w722649 : D y ∈ B := by
    have h := w778758 D hD y P
    rw [w022361.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem w412798) (hsub h)
  have w634234 : D u ∈ B := w150548 D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact w051693
      · rw [Set.mem_singleton_iff.mp hs]; exact w722649)
    (w322006 t y (derivative P))
  have w634891 : ∀ z ∈ B, D z ∈ B := fun z hz => w150548 D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact w051693
      · exact w722649
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem w412798 2)) w634234) hz
  have w472461 : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h w659220 w735866
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have w767044 : h ≠ 0 := by rintro rfl; rw [map_zero] at w735866; exact pow_ne_zero N w961853 w735866.symm
    set g := h / π ^ N with hg
    have w922449 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N w452736)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, w735866, map_pow, div_self (pow_ne_zero _ w961853)]
    have w964395 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := w520575 F K t ht hfin O π hO hπ g w964395
    have w706330 : D h = π ^ (N - 1) * D π * ((N : K) * g + π * w189505 F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [w922449, Derivation.leibniz, Derivation.leibniz_pow, w864504 ht D w152060 g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := v827835 hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * w189505 F K π g) = 1 := by
      have hlt : O.valuation (π * w189505 F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) w922674
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have w889214 : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [w706330, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, w036682, ← pow_succ,
        Nat.sub_add_cancel hN]
    have w360823 : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at w889214; exact pow_ne_zero N w961853 w889214.symm
    obtain ⟨a', b', hab'⟩ := w762077 (D h) w360823
    have hM := w652336 w452736 w922674 (w868228 _ (w634891 h w659220)) hab'
    rw [hM, ← pow_add] at w889214
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr w961853) w922674.ne w889214
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (w634891 h w659220) hM) dvd_rfl
  obtain ⟨w128421, w917417, w940494⟩ := w851769 hfin w022361.adjoin_eq π
  obtain ⟨j, hj⟩ := w439130.w843312.w666997.w252420 w175621 hp w917417
  have w573381 : O.valuation (aeval t w128421 * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, w683248, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := w472461 _ _ (hsub w940494) w573381
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem w825250 [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (w022361 : w887255 P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : w358831 F K O) (w686547 : t ∈ O) (w581739 : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := w022361.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (w022361.natDegree_eq ▸ w022361.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have w889340 : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [w439130.w843312.w666997.w904435 hr0
      (w439130.w843312.w666997.w713358 hO w686547 r) h] at w581739
    exact lt_irrefl _ w581739
  obtain ⟨p, hp, w964017⟩ := w536196 hfin hO w686547 w889340
  have w175621 : v607959 F K t p O := ⟨hO, w686547, w964017⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [w439130.w843312.w666997.w233384 w175621
      ((hp.coprime_iff_not_dvd).mpr h)] at w581739
    exact lt_irrefl _ w581739
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    w439130.w843312.w666997.w233384 w175621 ((hp.coprime_iff_not_dvd).mpr hps)
  have w290170 : aeval t s ∈ O := w439130.w843312.w666997.w713358 hO w686547 s
  obtain ⟨π, hπ, w762077⟩ := w914292 ht hO w686547 ⟨_, w889340⟩
  obtain ⟨e, w, he, w322930, hw1, w683248, w036682⟩ := w833958 ht hfin D hD hp w175621 hπ
  have w452736 : π ≠ 0 := hπ.2.1
  have w922674 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have w961853 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  set W := w * aeval t s with hW
  have w076686 : aeval t (p * s) = π ^ e * W := by rw [map_mul, w683248, hW]; ring
  have w537358 : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have w214008 : W ∈ O := mul_mem w322930 w290170
  refine ⟨e, π, he, ?_, w452736, w922674, ?_, ?_, ?_⟩
  · rw [w022361.natDegree_eq]
    exact w275134 hfin hp w175621 (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 w683248
  · intro f hf
    obtain ⟨a, b, hab⟩ := w762077 f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ w961853, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ w961853)]
    exact hab
  · rw [w076686, map_mul, w537358, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m w452736
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ w961853)]
    have w964395 : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have w634891 : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ w452736, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with w672386
    have w484963 : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', w076686, hfg, Derivation.leibniz, w634891, Derivation.leibniz, Derivation.leibniz_pow,
        w672386]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have w872254 : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [w672386, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have w242314 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have w053551 := w302486 ht hfin D hO hπ w036682 w964395
      have w571209 := w302486 ht hfin D hO hπ w036682 w214008
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, w537358, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt w053551 w922674
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr w872254)).trans
          w571209) w922674
    rw [w484963, map_mul, map_zpow₀, ← hvf]
    have w029106 : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr w029106) w242314

end w663736

open w663736 in
public theorem w111168 : w448849 := by
  intro _ F K _ _ _ _ P t y r D k O _ w022361 w295639 hD hr hdisc hO w686547
  exact ⟨fun h1 f hf => w623822 D w022361 w295639 hD hdisc hO w686547 h1 hf,
    fun hlt => w825250 D w022361 hD hr hO w686547 hlt⟩

end w387988.w897473
