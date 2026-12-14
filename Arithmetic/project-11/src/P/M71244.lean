import P.M66992

section

noncomputable section
namespace w403962.w759676
open NumberField IsDedekindDomain

section w930170
variable {K : Type} [Field K] [NumberField K]

private theorem w491595 (v : w897378 K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    w481559 v (y * z) = w481559 v y + w481559 v z := by
  unfold w481559
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem w160026 (v : w897378 K) (y : K) (m : ℤ) : w481559 v (y ^ m) = m *
    w481559 v y := by
  unfold w481559
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem w146381 (v : w897378 K) (y : K) : w481559 v y⁻¹ = -w481559 v y :=
    by
  simpa using w160026 v y (-1)

private theorem w071339 (v : w897378 K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < w481559 v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold w481559
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem w946193 (P : w897378 K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-w481559 P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -w481559 P y := by
    unfold w481559
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem w708251 (P : w897378 K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (w481559 P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [w946193 P (inv_ne_zero hx), w146381, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem w597448 (v : w897378 K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < w481559 v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (w071339 v (Nat.cast_ne_zero.2 hq)).1 h1

end w930170

private theorem w713923 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : w897378 F) (w : w897378 L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → w481559 w (ι y) = e * w481559 P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have w350228 : w481559 P π = 1 := by
    unfold w481559
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < w481559 w (ι u) ↔ 0 < w481559 P u) := fun u hu => by
    rw [← w071339 w ((map_ne_zero ι).2 hu), ← hS,
      w071339 P hu]
  have hunit : ∀ u : F, u ≠ 0 → w481559 P u = 0 → w481559 w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, w146381, w146381] at h2
    omega
  refine ⟨w481559 w (ι π), (hpos π w452736).2 (by omega), fun y hy => ?_⟩
  set k := w481559 P y
  have w381439 : π ^ (-k) ≠ 0 := zpow_ne_zero _ w452736
  have w333658 : y * π ^ (-k) ≠ 0 := mul_ne_zero hy w381439
  have hzw := hunit _ w333658 (by rw [w491595 P hy w381439, w160026, w350228]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ w452736, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, w491595 w ((map_ne_zero ι).2 w333658) ((map_ne_zero ι).2 (zpow_ne_zero _ w452736)),
    hzw, map_zpow₀, w160026]
  ring

private theorem w755493 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem w893183 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra w713276
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 w713276)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section w262670
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w097252 (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem w828783 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  let : Algebra F L := (σ : F →+* L).toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let : Algebra F ℂ := φ.toAlgebra
  have : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := fun g g' h =>
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (DFunLike.congr_fun h y))
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, AlgHom.card F L ℂ] at hle
  rw [← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hle

private theorem w624300 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (w828783 σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ w523038 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => w828783 σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem w064360 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast w624300 σ τ φ

private theorem w107099 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have w220495 : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => w220495 g,
    w064360 σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    w097252 (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end w262670

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w261479 {P P' : w897378 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem w462663 (P : w897378 F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  w755493 P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem w451753 (w528673 : w249676) (σ : F →ₐ[ℚ] L) (w : w897378 L) (q : ℕ)
    (hw : v367619 w q) (P : w897378 F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (w397832 w q (g (σ x))) 0 * Real.log q := by
  have w169367 : (0 : ℝ) < w481559 P (q : F) := by
    exact_mod_cast w597448 P hw.1.ne_zero hq
  have w330382 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      w397832 w q (g (σ x)) = (w481559 P x : ℝ) / w481559 P (q : F) := fun g hg => by
    obtain ⟨e, he, w472461⟩ :=
      w713923 P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : w481559 w (g (σ x)) = e * w481559 P x := w472461 x hx
    have h2 : w481559 w (q : L) = e * w481559 P (q : F) := by
      simpa using w472461 (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have w681963 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold w397832
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ w681963]
  have w368124 := w528673 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at w368124
  have hm : max ((w481559 P x : ℝ) / w481559 P (q : F)) 0 * w481559 P (q : F) = max
      (w481559 P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ w169367.le, div_mul_cancel₀ _ w169367.ne', zero_mul]
  rw [w708251 P hx, Finset.sum_congr rfl fun g hg => by rw [w330382 g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((w481559 P x : ℝ) / w481559 P (q : F)) 0)) * w368124 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem w746540 {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (w827376 : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, w827376 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → w827376 v₁ = w827376 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (w827376 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have w063746 : Set.InjOn (fun p : (Σ _ : α, β) => (w827376 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (w827376 p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (w827376 v) g = ∑ p ∈ T.sigma S, H (w827376 p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (w827376 p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (w827376 p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) w063746).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem w359495 (σ : F →ₐ[ℚ] L) (w : Nat.Primes → w897378 L)
    (hw : ∀ q : Nat.Primes, v367619 (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (w397832 (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have w088411 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (w893183 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage w088411.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have w330382 : 0 < w397832 (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have w024174 : (0 : ℝ) < w481559 (w q) ((q : ℕ) : L) := by
    exact_mod_cast w597448 (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < w481559 (w q) (g (σ x)) := by
    unfold w397832 at w330382
    exact (div_pos_iff_of_pos_right w024174).1 w330382
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [w946193 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem w130598 (w528673 : w249676) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → w897378 L) (hw : ∀ q : Nat.Primes, v367619 (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (w397832 (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have w825123 : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact w573381 (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at w825123
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (w462663 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose w010739 hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (w397832 (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (w010739 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (w010739 v) g := fun v => by
    have h := w451753 w528673 σ (w (w010739 v)) (w010739 v) (hw (w010739 v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have w076396 := w359495 σ w hw hx
  rw [w825123, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := w076396.toFinset ∪ T.image w010739)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (w076396.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine w746540 T A w010739 c _ c0
    (fun v w573381 => Finset.mem_union_right _ (Finset.mem_image_of_mem _ w573381)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    w261479 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem w034998 : w384596 := by
  intro w528673 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := w130598 w528673 σ w hw hx
  have hinf := w107099 σ τ x
  unfold w351061.ht w039379
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end w403962.w759676
