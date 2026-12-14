module
public import P.M58374
public import P.M12515
public import P.M89501

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w621832 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (x : F) :
    w698702 w (algebraMap F E x) = w.asIdeal.ramificationIdx (𝓞 F) * w698702 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [w698702, w698702, ← HeightOneSpectrum.valuation_liesOver E v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul, mul_neg]

private lemma w183794 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : w698702 v x = 0) : v.valuation F x = 1 := by
  unfold w698702 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma w094826 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 2 → R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P) =
      MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (f (a k))) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add,
      MvPolynomial.map_C]

private lemma w966436 {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (P : MvPolynomial (Fin 2) M)
    (hP : ∀ s, w'.valuation M (P.coeff s) ≤ 1) (a : Fin 2 → M) (ha : ∀ k, w'.valuation M (a k) ≤ 1)
    (s : Fin 2 →₀ ℕ) :
    w'.valuation M
      ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P).coeff s) ≤ 1 := by
  obtain ⟨P', rfl⟩ : P ∈ Set.range (MvPolynomial.map (w'.valuation M).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP n⟩, rfl⟩
  have h := w094826 (w'.valuation M).integer.subtype (fun k => ⟨a k, ha k⟩) P'
  rw [show (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) = fun k =>
    MvPolynomial.X k + MvPolynomial.C ((w'.valuation M).integer.subtype ⟨a k, ha k⟩) from rfl, ← h,
    MvPolynomial.coeff_map]
  exact (((MvPolynomial.aeval fun k => MvPolynomial.X k +
    MvPolynomial.C (⟨a k, ha k⟩ : (w'.valuation M).integer)) P').coeff s).2

open Classical in
theorem w018271 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (w150613 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = w996617 p)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      (∃ x : M, ιM x = w949631 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : w698702 q ϖ = 1)
    (hgen : ∀ i, w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧
      w698702 q (w420111 (W i) - 1728) = 0)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (w352057 : ∀ i, w891620 (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (w095346 : ∀ i, ιM (j₀ i) = w949631 (τ₀ i))
    (w337904 : ∀ i, w'.valuation M ((algebraMap L M (algebraMap K L (w420111 (W i))) - j₀ i) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ)))
    (w159470 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = w258430 k p * w709496 k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (w520342 k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (w640087 : w891620 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (w619434 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → w109447 ψ ((k : ℤ) • X₀)) :
    (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ w698702 w ρ := by
  have hwq : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have w680484 : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have w599972 : ∀ x : K, w'.valuation M (algebraMap L M (algebraMap K L x)) =
      (q.valuation K x ^ q.asIdeal.ramificationIdx' w.asIdeal) ^ w.asIdeal.ramificationIdx' w'.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w]
  have hunit : ∀ x : K, x ≠ 0 → w698702 q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := by
    intro x hx h
    rw [w599972, w183794 hx h, one_pow, one_pow]
  have hxu : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (w420111 (W i)))) = 1 :=
    fun i => hunit _ (hgen i).1 (hgen i).2.2.1
  have w682932 : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (w420111 (W i))) - 1728) = 1 := by
    intro i
    have h := hunit _ (sub_ne_zero.2 (hgen i).2.1) (hgen i).2.2.2
    rwa [map_sub, map_sub, map_ofNat, map_ofNat] at h
  have w845218 : ϖ ≠ 0 := by
    rintro rfl
    simp [w698702] at hϖ
  have w451938 : q.valuation K ϖ = WithZero.exp (-1) := by
    have h0 : q.valuation K ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 w845218
    rw [← WithZero.exp_log h0]
    unfold w698702 at hϖ
    congr 1
    omega
  have w717177 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
    rw [w599972, w451938]
    have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have hdiff : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (w420111 (W i))) - j₀ i) < 1 := by
    intro i
    have h2 : w'.valuation M (algebraMap L M (algebraMap K L (w420111 (W i))) - j₀ i) ^ 2 < 1 := by
      rw [← map_pow]
      exact (w337904 i).trans_lt w717177
    by_contra w112245
    push Not at w112245
    exact absurd h2 (not_lt.2 (one_le_pow₀ w112245))
  have w259817 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1 := by
    intro i
    have e₁ : j₀ i = algebraMap L M (algebraMap K L (w420111 (W i))) -
        (algebraMap L M (algebraMap K L (w420111 (W i))) - j₀ i) := by ring
    have e₂ : j₀ i - 1728 = (algebraMap L M (algebraMap K L (w420111 (W i))) - 1728) -
        (algebraMap L M (algebraMap K L (w420111 (W i))) - j₀ i) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu i]; exact hdiff i), hxu i]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [w682932 i]; exact hdiff i), w682932 i]
  obtain ⟨Q, w801325, w544475, w153896, htP, w432456, hbound⟩ := w952021 hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl w356582 w159769 ιM w976501 hζ w672386 q hq w hw w' hw' τ₀ A₀ hA₀ w352057 j₀ w095346 w259817 w159470 X₀ w640087 K₀
    w619434
  have w242663 : ∀ i, w949631 (τ₀ i) ≠ 0 ∧ w949631 (τ₀ i) ≠ 1728 := by
    intro i
    rw [← w095346 i]
    have a₀ : j₀ i ≠ 0 := fun h => by
      have h' := (w259817 i).1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ i - 1728 ≠ 0 := fun h => by
      have h' := (w259817 i).2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  have w800715 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (j₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * (N * K₀) ≤ s 0 + s 1 := by
    intro i s hs
    by_contra hlt
    push Not at hlt
    apply hs
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, w094826]
    simp only [w095346]
    exact w662599 hT _ τ₀ w242663 _ (hbound i) s hlt
  have w755716 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 w150613
  have w902770 : w801325 ≠ 0 := by
    rintro rfl
    simp at htP
  have w768866 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 w845218)
  have key := w181297 hT.w509322 w' (N * K₀) j₀
    (fun i => algebraMap L M (algebraMap K L (w420111 (W i)))) Q (algebraMap L M ρ * w801325) w544475
    (fun k => ⟨(w259817 k).1.le, (hxu k).le⟩)
    (fun i s => w966436 w' (Q.coeff i) (w153896 i) j₀ (fun k => (w259817 k).1.le) s)
    w800715 w432456 _ w768866 w337904 (mul_ne_zero w755716 w902770)
  have hy : w698702 w' (algebraMap L M ρ * w801325) = w698702 w' (algebraMap L M ρ) := by
    simp only [w698702, Valuation.map_mul, htP, mul_one]
  rw [hy, w621832 w w' hw' (algebraMap K L ϖ), w621832 w w' hw' ρ,
    w621832 q w hw ϖ, hϖ] at key
  have he₂ : (0 : ℝ) < w'.asIdeal.ramificationIdx (𝓞 L) := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  push_cast at key
  have h₂ : (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) ≤ 2 * w698702 w ρ := by
    refine le_of_mul_le_mul_left ?_ he₂
    linarith
  have h₀ : 0 ≤ (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) := by positivity
  linarith

end w387988
