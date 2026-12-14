module
public import P.M74179
public import P.M78785
public import P.M17146
public import P.M58472
public import P.M73806
public import P.M70140

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma w465418 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ w698702 w x := by
  by_cases hx : x = 0
  · simp [hx, w698702]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [w698702, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma w597516 {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma w578776 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem w696828 [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (w710571 : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (w420111 W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = w546650 (W.baseChange L) p (eL (w939541 p c)))
    (hsum : ∑ c, w698702 v (ρ c) = -12 * w698702 v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), w939033 p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, w403388⟩ := w688638 (L := L) v
  have w472461 := w077312 v P w403388
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← w403388, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := w403388 ▸ w710571
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (w591027 F P) := by
    have h1 := (w297781 P hpp hpP).1
    rw [← map_natCast (algebraMap F L), w472461] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (w591027 F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have w107972 : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [w465418, w465418, w472461,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine w578776 P fun h => ?_
    exact w597516 v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) w710571 (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have w911673 : w698702 P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [w698702, h]
  have w005394 : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := by
    simp [w420111, baseChange, map_c₄, map_Δ]
  have w701094 : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have w431484 : (W.baseChange L).Δ ≠ 0 := by
    rw [w701094]
    exact (map_ne_zero _).2 hΔ
  have w044308 : P.valuation L (w420111 (W.baseChange L)) ≤ 1 := by
    rw [w005394, w107972]
    exact hj
  obtain ⟨W', φ, w926297, hx, hiso⟩ := w465455 (P.valuation L) (W.baseChange L)
    w431484 u (hu.trans w701094.symm) w044308 h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have w681963 : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, w939541 p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [w939541] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [w939541] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have w502249 : ∀ c, algebraMap F L (ρ c) = w546650 W' p (e' (w939541 p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (w939541 p c)) hpp (by omega) (horder e' w681963 _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { w982104 := hp
      good := w926297
      injective := w681963
      w134930 := w472461
      ratio := w502249
      w033390 := hsum
      w920478 := ?_
      w096277 := ?_
      scalar := ?_
      card_le := w609352 P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((w932757 L (W.baseChange L) p (eL (w939541 p c)) w431484 hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((w465418 P _).1 w044308)
    rw [w911673, mul_zero, ← hρ c, w472461] at hloc
    by_contra w713276
    have hpos := mul_pos hcard (not_le.1 w713276)
    omega
  · have h1 := (w297781 v hpp w710571).1
    omega
  · intro σ _ w831213
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have w689345 : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, w831213, w689345]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end w387988
