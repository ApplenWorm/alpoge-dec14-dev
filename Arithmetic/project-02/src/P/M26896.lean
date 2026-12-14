module
public import P.M96793
import P.M56140
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial IsDedekindDomain w439130.w408040

section Helpers
variable {k : Type} [Field k] {r : ℕ}

private def w787519 (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L) :
    Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {p | aeval x p = 0 ∧ ∑ l, y l * aeval x (pderiv l p) = 0}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨by simp [hp, hq], ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp', hq', add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro a p ⟨hp, hp'⟩
    have h : ∀ l, aeval x (pderiv l (a * p)) = aeval x a * aeval x (pderiv l p) := by
      intro l; simp [Derivation.leibniz, hp]
    refine ⟨by simp [hp], ?_⟩
    simp only [smul_eq_mul, h, mul_left_comm _ (aeval x a), ← Finset.mul_sum, hp', mul_zero]

private lemma w573130 {R : Type} [CommSemiring R] {ι ι' : Type} {ρ : ι → R}
    {ρ' : ι' → R} (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (J : Ideal R) :
    (∀ i, ρ i ∈ J) ↔ ∀ j, ρ' j ∈ J := by
  have key : ∀ {κ : Type} (σ : κ → R), (∀ i, σ i ∈ J) ↔ Ideal.span (Set.range σ) ≤ J :=
    fun σ => by rw [Ideal.span_le, Set.range_subset_iff]; rfl
  rw [key, key, h]

private lemma w571793 {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {L : Type} [Field L]
    [Algebra k L] (x y : Fin (r + 1) → L) : v732650 ρ x y ↔ v732650 ρ' x y :=
  and_congr_right' (w573130 h (w787519 L x y))

private lemma w303572 {ι : Type} (σ : ι → MvPolynomial (Fin (r + 1)) k) {m : k}
    (hm : m ≠ 0) : Ideal.span (Set.range fun i => C m * σ i) = Ideal.span (Set.range σ) := by
  simp_rw [← smul_eq_mul, ← Set.smul_set_range]
  exact Submodule.span_smul_eq_of_isUnit _ _ ((isUnit_iff_ne_zero.mpr hm).map C)

private lemma w128999 {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ s : Finset ι, Ideal.span (Set.range fun i : s => ρ i) = Ideal.span (Set.range ρ) := by
  have hc := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup (fun i => Ideal.span {ρ i})
    (by rw [Ideal.span, Submodule.span_range_eq_iSup])
  refine ⟨s, le_antisymm (Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)) (hs.trans ?_)⟩
  exact iSup₂_le fun i hi => Ideal.span_mono (by rintro _ rfl; exact ⟨⟨i, hi⟩, rfl⟩)

private lemma w042835 (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    w809924 θ (p + q) = w809924 θ p + w809924 θ q :=
  map_add _ _ _

private lemma w660545 (θ : k) (p q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    w809924 θ (p * q) = w809924 θ p * w809924 θ q :=
  map_mul _ _ _

private lemma w654082 (θ : k) (n : ℕ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    w809924 θ (C (n : ℤ) * q) = C (n : k) * w809924 θ q := by
  simp [w809924, map_natCast]

private lemma w959431 [NumberField k] (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (x : k) : ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, w809924 θ q = C ((m : k) * x) := by
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ θ), hθ]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, one_pos, X none, by simp [w809924]⟩
  | algebraMap c =>
    refine ⟨c.den, c.den_pos, C c.num, ?_⟩
    have hc : (c.den : k) * algebraMap ℚ k c = (c.num : k) := by
      rw [eq_ratCast]; exact_mod_cast Rat.den_mul_eq_num c
    rw [hc]
    simp [w809924]
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [w042835, w654082, w654082, hp, hq, ← C_mul, ← C_mul,
      ← C_add]
    congr 1
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, p, hp⟩ := hx
    obtain ⟨n, hn, q, hq⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, p * q, ?_⟩
    rw [w660545, hp, hq, ← C_mul]
    congr 1
    push_cast
    ring

private lemma w883977 [NumberField k] (θ : k)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, w809924 θ q = C (m : k) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm, q, hq⟩ := w959431 (r := r) θ hθ a
    exact ⟨m, hm, q, by rw [hq, C_mul]⟩
  | add P Q hP hQ =>
    obtain ⟨m, hm, p, hp⟩ := hP
    obtain ⟨n, hn, q, hq⟩ := hQ
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * p + C (m : ℤ) * q, ?_⟩
    rw [w042835, w654082, w654082, hp, hq]
    push_cast
    simp only [C_mul]
    ring
  | mul_X P l hP =>
    obtain ⟨m, hm, p, hp⟩ := hP
    refine ⟨m, hm, p * X (some l), ?_⟩
    rw [w660545, hp, mul_assoc]
    simp [w809924]

private lemma w781105 [NumberField k] {τ : Type} [Finite τ]
    (θ : k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (P : τ → MvPolynomial (Fin (r + 1)) k) :
    ∃ m : ℕ, 0 < m ∧ ∀ j,
      ∃ q : MvPolynomial (Option (Fin (r + 1))) ℤ, w809924 θ q = C (m : k) * P j := by
  classical
  have := Fintype.ofFinite τ
  choose m hm q hq using fun j => w883977 θ hθ (P j)
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j,
    fun j => ⟨C ((∏ i ∈ Finset.univ.erase j, m i : ℕ) : ℤ) * q j, ?_⟩⟩
  rw [w654082, hq j, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc,
    ← C_mul]
  push_cast
  rfl

end Helpers

section Transfer
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ρ' : ι' → MvPolynomial (Fin (r + 1)) k}

private def w352902.transfer (ω : w352902 ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) (m : k) (hm : m ≠ 0) :
    w352902 ρ' where
  M := ω.M
  g := ω.g
  c a b l := C m * ω.c a b l
  homogeneous a b l := by simpa using (ω.homogeneous a b l).C_mul m
  glue L _ _ x y hxy a b b' := by
    have := ω.glue L x y ((w571793 h x y).2 hxy) a b b'
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, this, mul_left_comm]
  w611696 L _ _ x y hxy := by
    have hm' : algebraMap k L m ≠ 0 := (map_ne_zero_iff _ (algebraMap k L).injective).mpr hm
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, mul_eq_zero, hm', false_or]
    exact ω.w611696 L x y ((w571793 h x y).2 hxy)

private lemma w352902.w438599 (ω : w352902 ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0)
    (hω : ω.v556251) : (ω.transfer h m hm).v556251 := by
  intro L _ _ x y y' hy hy' a b hb hyb w342608
  have := hω L x y y' ((w571793 h x y).2 hy)
    ((w571793 h x y').2 hy') a b hb hyb w342608
  simp only [w352902.transfer, pderiv_C_mul, map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, this,
    mul_zero]

private lemma w352902.w091091 (ω : w352902 ρ)
    (h : Ideal.span (Set.range ρ) = Ideal.span (Set.range ρ')) {m : k} (hm : m ≠ 0) {E : Type}
    [Field E] [Algebra k E] {z : Fin (r + 1) → E} (hz : (ω.transfer h m hm).w733592 z) :
    ω.w733592 z := by
  obtain ⟨b, K, _, _, ξ, hzb, hξ, hadj, hρ, hG, hpos, w477261⟩ := hz
  unfold w352902.w733592
  refine ⟨b, K, inferInstance, inferInstance, ξ, hzb, hξ, hadj, ?_, hG, hpos, ?_⟩
  · have := w573130 h
      (RingHom.ker ((aeval ξ).toRingHom.comp (map (algebraMap k E))))
    simp only [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      at this
    exact this.2 hρ
  · have he : algebraMap k E m ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr hm
    have w573381 : (fun a => ∑ l, aeval ξ (map (algebraMap k E) ((ω.transfer h m hm).c a b l)) •
        KaehlerDifferential.D E K (ξ l)) = fun a => algebraMap k E m • ∑ l,
          aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l) := by
      funext a
      simp only [w352902.transfer, map_mul, map_C, aeval_C, mul_smul, Finset.smul_sum,
        algebraMap_smul]
    rw [w573381] at w477261
    change finrank E (Submodule.span E (Set.range fun a : Fin ω.g => algebraMap k E m • ∑ l,
      aeval ξ (map (algebraMap k E) (ω.c a b l)) • KaehlerDifferential.D E K (ξ l))) = _ at w477261
    rwa [← Set.smul_set_range,
      Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr he)] at w477261

end Transfer

section Count
open IsDedekindDomain.HeightOneSpectrum

private lemma w245201 {F : Type} [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (hT : ∀ v ∈ T, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log m := by
  have w713276 : ∀ v ∈ T, ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod w713276, ← Real.log_pow]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v w573381 => ?_
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hT v w573381
  have hle := Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hle
  apply Real.log_le_log
    (Finset.prod_pos fun v w573381 => lt_of_le_of_ne (Nat.cast_nonneg _) (w713276 v w573381).symm)
  exact_mod_cast hle

private lemma w165706 {r : ℕ} {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (t : F) (e : ℕ) {m : ℕ} (hm : 0 < m) :
    w166684 z ((m : F) * t) e ≤ w166684 z t e + finrank ℚ F * Real.log m := by
  classical
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set A := {v : HeightOneSpectrum (𝓞 F) |
    ∃ b, v.valuation F ((m : F) * t) < v.valuation F (z b) ^ e}
  set B := {v : HeightOneSpectrum (𝓞 F) | ∃ b, v.valuation F t < v.valuation F (z b) ^ e}
  have hf : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have w463900 : 0 ≤ finrank ℚ F * Real.log m :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hBA : B ⊆ A := by
    rintro v ⟨b, hb⟩
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact mul_le_of_le_one_left' (by
      rw [← map_natCast (algebraMap (𝓞 F) F)]; exact v.valuation_le_one _)
  have hAB : ∀ v ∈ A, v ∉ B → (m : 𝓞 F) ∈ v.asIdeal := by
    rintro v ⟨b, hb⟩ w573381
    rw [← valuation_lt_one_iff_mem (K := F)]
    by_contra h1
    have w860464 : 1 ≤ v.valuation F (m : F) := by simpa using not_lt.mp h1
    apply w573381
    refine ⟨b, lt_of_le_of_lt ?_ hb⟩
    rw [map_mul]
    exact le_mul_of_one_le_left' w860464
  change ∑ᶠ v ∈ A, f v ≤ ∑ᶠ v ∈ B, f v + _
  have hB0 : 0 ≤ ∑ᶠ v ∈ B, f v := finsum_nonneg fun v => finsum_nonneg fun _ => hf v
  by_cases hA : A.Finite
  · have hBf := hA.subset hBA
    rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hBf,
      ← Finset.sum_sdiff ((Set.Finite.toFinset_subset_toFinset (hs := hBf) (ht := hA)).mpr hBA),
      add_comm]
    gcongr
    refine w245201 _ hm fun v w573381 => ?_
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at w573381
    exact hAB v w573381.1 w573381.2
  · have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun v => by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
      have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    rw [finsum_mem_eq_zero_of_infinite (by rwa [hsupp, Set.inter_univ])]
    linarith

end Count

section w991617

private def size {σ : Type} (q : MvPolynomial σ ℤ) : ℕ :=
  q.totalDegree + w439130.V.w618655.w526300 q

private lemma w408006 {σ : Type} {q : MvPolynomial σ ℤ} {g : ℕ} (h : size q ≤ g) :
    w439130.V.w618655.v992012 g q := by
  unfold size at h
  have := Nat.lt_two_pow_self (n := g)
  exact w439130.V.w618655.w712935.mpr ⟨by omega, by omega⟩

private lemma w212412 (k : Type) [Field k] [NumberField k] :
    ∃ θ : k, IntermediateField.adjoin ℚ {θ} = ⊤ ∧
      ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aeval (fun _ => θ) μ = 0 := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ θ)
  refine ⟨θ, hθ, (uniqueAlgEquiv ℤ Unit).symm p,
    (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hp0, ?_⟩
  rw [MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv_symm, ← Polynomial.aeval_def, hp]

private lemma w103195 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (hμ : aeval (fun _ => θ) μ = 0) (ω : w352902 ρ)
    (g₀ : ℕ) :
    ∃ (S : Finset ι) (m₁ : ℕ) (w477261 : Ideal.span (Set.range ρ) =
        Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i)) (m : k) (hm : m ≠ 0) (g : ℕ),
      g₀ ≤ g ∧ w605312 g θ (fun i : S => C (m₁ : k) * ρ i) (ω.transfer w477261 m hm) := by
  classical
  obtain ⟨S, hS⟩ := w128999 ρ
  obtain ⟨m₁, hm₁, hq₁⟩ := w781105 θ hθ fun i : S => ρ i
  choose q₁ hq₁ using hq₁
  obtain ⟨m₂, hm₂, hq₂⟩ := w781105 θ hθ
    fun x : Fin ω.g × Fin (r + 1) × Fin (r + 1) => ω.c x.1 x.2.1 x.2.2
  choose q₂ hq₂ using hq₂
  have w477261 : Ideal.span (Set.range ρ) =
      Ideal.span (Set.range fun i : S => C (m₁ : k) * ρ i) := by
    rw [w303572 _ (Nat.cast_ne_zero.mpr hm₁.ne'), hS]
  let g := g₀ + size μ + ∑ i, size (q₁ i) + ∑ x, size (q₂ x) + S.card + (r + 1) + ω.M + ω.g
  have h₁ : ∀ i, size (q₁ i) ≤ g := fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₁ j))) (Finset.mem_univ i)
    omega
  have h₂ : ∀ x, size (q₂ x) ≤ g := fun x => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q₂ j))) (Finset.mem_univ x)
    omega
  refine ⟨S, m₁, w477261, m₂, Nat.cast_ne_zero.mpr hm₂.ne', g, by omega, hθ,
    ⟨μ, hμ0, w408006 (by omega), hμ⟩, by simp only [Fintype.card_coe]; omega,
    by omega, by simp only [w352902.transfer]; omega, by simp only [w352902.transfer]; omega,
    fun i => ⟨q₁ i, w408006 (h₁ i), hq₁ i⟩,
    fun a b l => ⟨q₂ (a, b, l), w408006 (h₂ _), hq₂ (a, b, l)⟩⟩

end w991617

theorem w272872 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (h : w246333 A B) :
    w585372 := by
  classical
  intro k _ _ r ι ρ deg w795580 ⟨ω⟩ s e he hs d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := w212412 k
  obtain ⟨m₃, w881370, q₃, w339513⟩ := w883977 θ hθ s
  obtain ⟨S, m₁, w477261, m, hm, g, hg, w270241⟩ := w103195 hθ hμ0 hμ ω (size q₃ + e)
  have hhom : (w809924 θ q₃).IsHomogeneous e := by rw [w339513]; exact hs.C_mul _
  refine ⟨A g + A g * d * Real.log m₃ + B g d, fun F _ _ _ w995398 z hz w240261 => ?_⟩
  have w107972 : aeval z (w809924 θ q₃) = (m₃ : F) * aeval z s := by simp [w339513]
  have hsz' : aeval z (w809924 θ q₃) ≠ 0 := by
    rw [w107972]; exact mul_ne_zero (Nat.cast_ne_zero.mpr w881370.ne') w240261
  have w137697 := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (w795580 i).C_mul _) (ω.transfer w477261 m hm) w270241 q₃ e
    (w408006 (by omega)) he (by omega) hhom F z (fun i => by simp [hz]) hsz'
  have w725415 := w165706 z (aeval z s) e w881370
  rw [w107972] at w137697
  rw [w995398] at w137697 w725415
  have hL := w441119 F
  have w512847 := w560223 z (aeval z s) e
  have hlm : 0 ≤ Real.log m₃ := Real.log_natCast_nonneg _
  have hA : (0 : ℝ) ≤ A g := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B g d := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w057948 : 0 ≤ (A g : ℝ) * d * Real.log m₃ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w725415 hA, mul_nonneg w057948 (add_nonneg w512847 hL),
    mul_nonneg hA (add_nonneg w512847 hL), mul_nonneg hB w512847, mul_nonneg hA w512847]

theorem w221828 (B : ℕ → ℕ → ℕ) (h : w089930 B) : w682861 := by
  classical
  intro k _ _ r ι ρ deg w795580 ω hω d
  obtain ⟨θ, hθ, μ, hμ0, hμ⟩ := w212412 k
  obtain ⟨S, m₁, w477261, m, hm, g, -, w270241⟩ := w103195 hθ hμ0 hμ ω 0
  refine ⟨B g d, fun F _ _ _ w995398 z w333658 hz w217862 => ?_⟩
  have w137697 := h g k θ r S (fun i : S => C (m₁ : k) * ρ i) (fun i => deg i)
    (fun i => (w795580 i).C_mul _) (ω.transfer w477261 m hm) (ω.w438599 w477261 hm hω) w270241 F
    z w333658 (fun i => by simp [hz]) fun h' => w217862 (ω.w091091 w477261 hm h')
  rwa [w995398] at w137697

end w387988.w607049
