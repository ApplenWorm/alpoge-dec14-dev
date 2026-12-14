module
public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial IntermediateField Module w387988.w897473

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w914094 {t : K} (ht : t ≠ 0) {p : k[X]} {E : ℕ}
    (hp : p.natDegree ≤ E) : aeval t p * t⁻¹ ^ E = aeval t⁻¹ (reflect E p) := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (algebraMap k K) t E p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

private theorem w241421 {p : k[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_reflect]
  have : revAt N i = i := by
    change (if i ≤ N then N - i else i) = i
    simp [not_le.mpr hi]
  rw [this]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)

private theorem w950542 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

private theorem w129262 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ :=
  fun h => ht (by simpa using h.inv)

private theorem w184419 {t : K} (ht : Transcendental k t) {p q : k[X]} {D : ℕ}
    (h : aeval t p = aeval t⁻¹ q * t ^ D) : p.natDegree ≤ D := by
  by_cases hp : p = 0
  · simp [hp]
  have h1 := w914094 (inv_ne_zero (w950542 ht))
    (le_refl q.natDegree)
  rw [inv_inv] at h1
  have key : aeval t (p * X ^ q.natDegree) = aeval t (reflect q.natDegree q * X ^ D) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, h, ← h1]
    ring
  have heq := (transcendental_iff_injective.1 ht) key
  have h2 := natDegree_mul_X_pow q.natDegree hp
  have h3 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ D)
  have h4 := w241421 (le_refl q.natDegree)
  rw [heq] at h2
  have h5 : (X ^ D : k[X]).natDegree ≤ D := natDegree_X_pow_le D
  omega

private theorem w341737 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))

private theorem w211969 {F₁ F₂ : IntermediateField k K} (h : F₁ = F₂) (x : K) :
    (Algebra.trace F₁ K x : K) = Algebra.trace F₂ K x := by
  subst h
  rfl

private theorem w395495 {ω : Ω[K⁄k]} (hω : ω ∈ w097822 k K)
    (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) :
    ω ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u} :=
  Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hω O) hO

private theorem w723704 [CharZero k] (w637352 : w187995) {t s b : K} {N : ℕ}
    (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hs : s • KaehlerDifferential.D k K t ∈ w097822 k K)
    (hb : IsIntegral (Algebra.adjoin k {t}) b)
    (w369194 : IsIntegral (Algebra.adjoin k {t⁻¹}) (b / t ^ N)) :
    (Algebra.trace k⟮t⟯ K (s * b) : K) ∈ (degreeLT k N).map (aeval t).toLinearMap := by
  have w846707 := w950542 ht
  have hfd : FiniteDimensional k⟮t⁻¹⟯ K := (w341737 (k := k) t) ▸ ‹FiniteDimensional k⟮t⟯ K›
  have hD : s • KaehlerDifferential.D k K t =
      (-(s * t ^ 2)) • KaehlerDifferential.D k K t⁻¹ := by
    rw [(KaehlerDifferential.D k K).leibniz_of_mul_eq_one (mul_inv_cancel₀ w846707), smul_smul,
      mul_neg]
  obtain ⟨p, hp⟩ : ∃ p : k[X], aeval t p = (Algebra.trace k⟮t⟯ K (s * b) : K) := by
    have h := (w637352 k K t s ht ‹_›).1
      (fun O hO _ => w395495 hs O hO) b hb
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨q, hq⟩ : ∃ q : k[X],
      aeval t⁻¹ q = (Algebra.trace k⟮t⁻¹⟯ K (-(s * t ^ 2) * (b / t ^ N)) : K) := by
    have h := (w637352 k K t⁻¹ _ (w129262 ht) hfd).1
      (fun O hO _ => hD ▸ w395495 hs O hO) _ w369194
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at h
  have hc : -(s * t ^ 2) * (b / t ^ N) =
      (-(AdjoinSimple.gen k t ^ 2 / AdjoinSimple.gen k t ^ N) : k⟮t⟯) • (s * b) := by
    rw [Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_neg,
      IntermediateField.coe_div, IntermediateField.coe_pow, AdjoinSimple.coe_gen]
    ring
  have key : aeval t⁻¹ q = -(t ^ 2 / t ^ N) * aeval t p := by
    rw [hq, w211969 (w341737 t), hc, LinearMap.map_smul, smul_eq_mul,
      IntermediateField.coe_mul, hp]
    simp only [IntermediateField.coe_neg, IntermediateField.coe_div, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen]
  have w795580 := w184419 ht (p := p * X ^ 2) (q := -q) (D := N) (by
    rw [map_mul, map_pow, aeval_X, map_neg, key]
    field_simp)
  refine ⟨p, mem_degreeLT.2 ?_, hp⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [natDegree_mul hp0 (pow_ne_zero 2 X_ne_zero), natDegree_X_pow] at w795580
  rw [degree_eq_natDegree hp0]
  exact_mod_cast (by omega : p.natDegree < N)

private theorem w518430 [CharZero k] {t s : K} {ι : Type} {b : ι → K}
    [FiniteDimensional k⟮t⟯ K] (hb : Submodule.span k⟮t⟯ (Set.range b) = ⊤)
    (h : ∀ i, Algebra.trace k⟮t⟯ K (s * b i) = 0) : s = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hle : Submodule.span k⟮t⟯ (Set.range b) ≤
      LinearMap.ker ((Algebra.trace k⟮t⟯ K).comp (LinearMap.mulLeft k⟮t⟯ s)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using h i
  rw [hb, top_le_iff, LinearMap.ker_eq_top] at hle
  exact (traceForm_nondegenerate k⟮t⟯ K).1 s fun y => by
    simpa [Algebra.traceForm_apply] using LinearMap.congr_fun hle y

theorem w046865 : w342564 := by
  intro w637352 w694793 k K _ _ _ _ t ι _ b N ht w477261 hint w355346
  classical
  have : FiniteDimensional k⟮t⟯ K :=
    ⟨⟨Finset.univ.image b, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, w477261]⟩⟩
  let L : K →ₗ[k] Ω[K⁄k] :=
    (LinearMap.toSpanSingleton K Ω[K⁄k] (KaehlerDifferential.D k K t)).restrictScalars k
  let V := (w097822 k K).comap L
  let Φ : K →ₗ[k] ι → K := LinearMap.pi fun i => k⟮t⟯.val.toLinearMap.comp
    (((Algebra.trace k⟮t⟯ K).restrictScalars k).comp (LinearMap.mulRight k (b i)))
  let W := (degreeLT k N).map (aeval t).toLinearMap
  have : Module.Finite k (degreeLT k N) := Module.Finite.equiv (degreeLTEquiv k N).symm
  have hW : finrank k W ≤ N := (Submodule.finrank_map_le _ _).trans
    ((degreeLTEquiv k N).finrank_eq.trans (Module.finrank_fin_fun k)).le
  have hmaps (s : V) (i : ι) : Φ s i ∈ W :=
    w723704 w637352 ht s.2 (hint i) (w355346 i)
  let Ψ : V →ₗ[k] ι → W := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp (Φ.comp V.subtype)).codRestrict W fun s => hmaps s i
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    refine Subtype.ext (w518430 w477261 fun i => ?_)
    have h : (Algebra.trace k⟮t⟯ K (s * b i) : K) = 0 := congr_arg Subtype.val (congr_fun hs i)
    exact_mod_cast h
  have : Module.Finite k V := Module.Finite.of_injective Ψ hΨ
  have hV : finrank k V ≤ Fintype.card ι * N :=
    calc finrank k V ≤ finrank k (ι → W) := LinearMap.finrank_le_finrank_of_injective hΨ
      _ = Fintype.card ι * finrank k W := by simp [Module.finrank_pi_fintype]
      _ ≤ Fintype.card ι * N := Nat.mul_le_mul_left _ hW
  let ρ : V →ₗ[k] w097822 k K := (L.domRestrict V).codRestrict _ fun s => s.2
  have hρ : Function.Surjective ρ := by
    rintro ⟨ω, hω⟩
    obtain ⟨s, rfl⟩ := w694793 k K t ht ‹_› ω
    exact ⟨⟨s, hω⟩, rfl⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hρ).trans hV

end w387988.w623502
