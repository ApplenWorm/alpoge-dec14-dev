import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M45720
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Pointwise
open IsDedekindDomain Polynomial

private lemma w582424 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : w777038 K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ w223195 K n ⊔ w507089.w836705.w186004 K p k)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) (hQp : Q.under (𝓞 K) = p)
    (σ : Gal(L/K)) (hσ : σ • Q = Q) : σ = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := hp.isPrime
  have := hQ.isPrime
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨g₁, g₂, hg₁, hg₂, w931373, hgk⟩ := (w507089.w836705.w306059 p k z).mp hz
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have w901455 : IsPrimitiveRoot (algebraMap K L ζ) (n' + 1) :=
    hζ.map_of_injective (algebraMap K L).injective
  have hw0 : (w : K) ≠ 0 := w.ne_zero
  have w689402 : α ^ (n' + 1) ≠ 0 := by
    rw [hα]; exact (_root_.map_ne_zero _).mpr hw0
  have hα0 : α ≠ 0 := fun h0 => w689402 (by rw [h0, zero_pow (Nat.succ_ne_zero n')])
  have w203449 : (σ α / α) ^ (n' + 1) = 1 := by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, ← hα, div_self w689402]
  obtain ⟨c, -, hc⟩ := w901455.eq_pow_of_pow_eq_one w203449
  have w979449 : σ α = algebraMap K L ζ ^ c * α := by rw [hc, div_mul_cancel₀ _ hα0]
  suffices hc1 : algebraMap K L ζ ^ c = 1 by
    apply h.2 σ
    rintro α' ⟨u, hu, hα'⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have h' : (α' / α) ^ (n' + 1) = 1 := by rw [div_pow, hα', ← hα, div_self w689402]
    obtain ⟨j, -, hj⟩ := w901455.eq_pow_of_pow_eq_one h'
    have w608995 : α' = algebraMap K L ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [w608995, map_mul, map_pow, w979449, hc1, one_mul, AlgEquiv.commutes]
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  have hwx : (w : K) = (x : K) ^ (n' + 1) * z := by
    rw [← hyz, Units.val_mul, powMonoidHom_apply, Units.val_pow_eq_pow_val]
  have w526626 : (algebraMap K L ((g₂ : K) / x) * α) ^ (n' + 1) =
      algebraMap K L (((g₂ ^ n' * g₁ : 𝓞 K)) : K) := by
    rw [mul_pow, hα, ← map_pow, ← map_mul, hwx]
    congr 1
    have e : ((g₂ ^ n' * g₁ : 𝓞 K) : K) = (g₂ : K) ^ n' * (g₁ : K) := by
      push_cast; ring
    rw [e, ← w931373, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
    ring
  have hint : IsIntegral ℤ (algebraMap K L ((g₂ : K) / x) * α) := by
    refine IsIntegral.of_pow (Nat.succ_pos n') ?_
    rw [w526626]
    exact IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe _)
  let B : 𝓞 L := ⟨_, hint⟩
  let Z : 𝓞 L := ⟨_, w901455.isIntegral (Nat.succ_pos n')⟩
  let G : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) g₂
  have w512847 : IsPrimitiveRoot Z (n' + 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) w901455 RingOfIntegers.coe_injective
  have w109975 : B ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * g₁) := by
    apply RingOfIntegers.ext
    exact (map_pow (algebraMap (𝓞 L) L) B (n' + 1)).trans (w526626.trans rfl)
  have hpne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have w759951 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  let w165243 : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpne⟩
  let w398590 : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ.isPrime, w759951⟩
  have w953168 : w398590.asIdeal.LiesOver w165243.asIdeal := ⟨hQp.symm⟩
  have hV1 : ∀ t : 𝓞 L, t ∉ Q → w398590.intValuation t = 1 :=
    fun t ht => (w398590.intValuation_eq_one_iff_mem_primeCompl t).mpr ht
  have w098788 : ∀ t : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) t ∈ Q → t ∈ p := by
    intro t ht; rw [← hQp]; exact ht
  have w048310 : w398590.intValuation G = 1 := hV1 G (fun hG => hg₂ (w098788 _ hG))
  have w677867 : w398590.intValuation Z = 1 := by
    refine hV1 Z (fun w073284 => hQ.ne_top ?_)
    have := Q.pow_mem_of_mem w073284 (n' + 1) (Nat.succ_pos _)
    rw [w512847.pow_eq_one] at this
    exact (Ideal.eq_top_iff_one _).mpr this
  have w221249 : w398590.intValuation B = 1 := by
    refine hV1 B (fun w898619 => ?_)
    have h1 := Q.pow_mem_of_mem w898619 (n' + 1) (Nat.succ_pos _)
    rw [w109975] at h1
    have h2 := w098788 _ h1
    rcases hp.isPrime.mem_or_mem h2 with h3 | h3
    · exact hg₂ (hp.isPrime.mem_of_pow_mem _ h3)
    · exact hg₁ h3
  obtain ⟨j₀, -, w095346⟩ := Finset.exists_min_image (Finset.range (n' + 1))
    (fun j => w398590.intValuation (B - Z ^ j * G)) ⟨0, by simp⟩
  have w159613 : ∀ j : ℕ, w398590.intValuation (B - Z ^ j₀ * G) ≤ w398590.intValuation (B - Z ^ j * G) := by
    intro j
    have hj : Z ^ j = Z ^ (j % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div j (n' + 1), pow_add, pow_mul, w512847.pow_eq_one, one_pow, mul_one]
    rw [hj]
    exact w095346 _ (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  set γ := B - Z ^ j₀ * G with hγ
  have w728137 : B ^ (n' + 1) - G ^ (n' + 1) =
      (∏ i ∈ Finset.range n', (B - Z ^ (i + 1) * (Z ^ j₀ * G))) * γ := by
    have e : (Z ^ j₀ * G) ^ (n' + 1) = G ^ (n' + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm j₀, pow_mul, w512847.pow_eq_one, one_pow, one_mul]
    have := congrArg (Polynomial.eval B) (X_pow_sub_C_eq_prod w512847 (Nat.succ_pos n') e)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at this
    rw [this, Finset.prod_range_succ', pow_zero, one_mul]
  have hfac : ∀ i, w398590.intValuation (1 - Z ^ (i + 1)) ≤
      w398590.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    intro i
    have e : (1 - Z ^ (i + 1)) * (Z ^ j₀ * G) = (B - Z ^ (i + 1) * (Z ^ j₀ * G)) - γ := by
      rw [hγ]; ring
    have h1 : w398590.intValuation ((1 - Z ^ (i + 1)) * (Z ^ j₀ * G)) = w398590.intValuation (1 - Z ^ (i + 1)) := by
      rw [map_mul, map_mul, map_pow, w677867, w048310, one_pow, mul_one, mul_one]
    rw [← h1, e]
    refine (Valuation.map_sub _ _ _).trans (max_le le_rfl ?_)
    have := w159613 (i + 1 + j₀)
    rwa [pow_add, mul_assoc] at this
  have w334602 : ((n' + 1 : ℕ) : 𝓞 L) = ∏ i ∈ Finset.range n', (1 - Z ^ (i + 1)) := by
    rw [w512847.prod_one_sub_pow_eq_order]; push_cast; ring
  have w143865 : ((n' + 1 : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
  have w992290 : w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤
      ∏ i ∈ Finset.range n', w398590.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    rw [w334602, map_prod]; exact Finset.prod_le_prod (fun i _ => hfac i)
  have hlt : w398590.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) <
      w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) ^ 2 := by
    have w489823 : B ^ (n' + 1) - G ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * (g₁ - g₂)) := by
      rw [w109975, ← map_pow, ← map_sub]; congr 1; ring
    have w941284 : ((n' + 1 : ℕ) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) ((n' + 1 : ℕ) : 𝓞 K) :=
      (map_natCast _ _).symm
    have he0 : w165243.asIdeal.ramificationIdx' w398590.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w398590.asIdeal hpne
    have hc : w165243.intValuation (g₂ ^ n' * (g₁ - g₂)) ≤ WithZero.exp (-(k : ℤ)) :=
      (w165243.intValuation_le_pow_iff_mem _ k).mpr (Ideal.mul_mem_left _ _ hgk)
    have w867565 : WithZero.exp (-((w507089.w836705.v490912 K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p : ℕ) : ℤ)) ≤
        w165243.intValuation ((n' + 1 : ℕ) : 𝓞 K) := by
      rw [w165243.exp_le_intValuation_iff_emultiplicity_le]
      have w217862 : Ideal.span {((n' + 1 : ℕ) : 𝓞 K)} ≠ 0 := by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors w165243.irreducible w217862,
        normalize_eq]
      exact le_rfl
    rw [w489823, w941284, ← HeightOneSpectrum.intValuation_liesOver w165243 w398590,
      ← HeightOneSpectrum.intValuation_liesOver w165243 w398590]
    set e := w165243.asIdeal.ramificationIdx' w398590.asIdeal with he
    set v := w507089.w836705.v490912 K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p with w573381
    calc w165243.intValuation (g₂ ^ n' * (g₁ - g₂)) ^ e ≤ WithZero.exp (-(k : ℤ)) ^ e :=
          pow_le_pow_left' hc e
      _ < (WithZero.exp (-(v : ℤ)) ^ e) ^ 2 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        have h1 : 2 * v * e < k * e := Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero he0)
        have h2 : ((2 * v * e : ℕ) : ℤ) < ((k * e : ℕ) : ℤ) := by exact_mod_cast h1
        simp only [smul_neg, nsmul_eq_mul]
        push_cast at h2 ⊢
        nlinarith
      _ ≤ (w165243.intValuation ((n' + 1 : ℕ) : 𝓞 K) ^ e) ^ 2 :=
          pow_le_pow_left' (pow_le_pow_left' w867565 e) 2
  have w248667 : w398590.intValuation γ < w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    by_contra w112245
    rw [not_lt] at w112245
    have e2 : w398590.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) =
        w398590.intValuation γ * ∏ i ∈ Finset.range n', w398590.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
      rw [w728137, map_mul, map_prod, mul_comm]
    have h3 := mul_le_mul' w112245 w992290
    rw [← e2, ← sq] at h3
    exact absurd hlt (not_lt.mpr h3)
  set m := multiplicity Q (Ideal.span {((n' + 1 : ℕ) : 𝓞 L)}) with hm
  have hVn : w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) = WithZero.exp (-(m : ℤ)) :=
    w398590.intValuation_eq_exp_neg_multiplicity w143865
  have w789273 : ∀ t : 𝓞 L, w398590.intValuation t < w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) →
      t ∈ Q ^ (m + 1) := by
    intro t ht
    rw [hVn] at ht
    have h1 : ¬ (WithZero.exp (-(m : ℤ)) ≤ w398590.intValuation t) := not_le.mpr ht
    rw [w398590.exp_le_intValuation_iff_emultiplicity_le] at h1
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ emultiplicity w398590.asIdeal (Ideal.span {t}) := by
      push_cast; exact Order.add_one_le_of_lt (not_le.mp h1)
    exact (w398590.intValuation_le_pow_iff_mem t (m + 1)).mp
      ((w398590.intValuation_le_exp_iff_le_emultiplicity).mpr h2)
  have w585298 : ∀ t : 𝓞 L, t ∈ Q ^ (m + 1) →
      w398590.intValuation t < w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    intro t ht
    have := (w398590.intValuation_le_pow_iff_mem t (m + 1)).mpr ht
    rw [hVn]
    refine lt_of_le_of_lt this ?_
    rw [WithZero.exp_lt_exp]; push_cast; omega
  have w498177 : σ • γ ∈ Q ^ (m + 1) := by
    have := Ideal.smul_mem_pointwise_smul σ γ _ (w789273 γ w248667)
    rwa [smul_pow', hσ] at this
  have w553526 : σ • B = Z ^ c * B := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ((g₂ : K) / x) * α) = algebraMap (𝓞 L) L (Z ^ c * B)
    rw [map_mul (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L)]
    change σ (algebraMap K L ((g₂ : K) / x) * α) =
      (algebraMap K L ζ) ^ c * (algebraMap K L ((g₂ : K) / x) * α)
    rw [map_mul, AlgEquiv.commutes, w979449]; ring
  have w174783 : σ • G = G := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L (g₂ : K)) = algebraMap K L (g₂ : K)
    exact AlgEquiv.commutes _ _
  have w504167 : σ • Z = Z := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ζ) = algebraMap K L ζ
    exact AlgEquiv.commutes _ _
  have w732700 : σ • γ = Z ^ c * B - Z ^ j₀ * G := by
    rw [hγ, smul_sub, smul_mul', smul_pow', w553526, w504167, w174783]
  have hdiff : (Z ^ c - 1) * B = σ • γ - γ := by rw [w732700, hγ]; ring
  have hVc : w398590.intValuation (Z ^ c - 1) < w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    have h1 : w398590.intValuation ((Z ^ c - 1) * B) = w398590.intValuation (Z ^ c - 1) := by
      rw [map_mul, w221249, mul_one]
    rw [← h1, hdiff]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (w585298 _ w498177) w248667)
  have hZc : Z ^ c = 1 := by
    by_contra w713276
    have hr : Z ^ c = Z ^ (c % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div c (n' + 1), pow_add, pow_mul, w512847.pow_eq_one, one_pow, mul_one]
    have hr0 : c % (n' + 1) ≠ 0 := fun h0 => w713276 (by rw [hr, h0, pow_zero])
    obtain ⟨s, hs⟩ : ∃ s, c % (n' + 1) = s + 1 := ⟨c % (n' + 1) - 1, by omega⟩
    have hs' : s < n' := by have := Nat.mod_lt c (by omega : 0 < n' + 1); omega
    have hdvd : (1 - Z ^ (s + 1)) ∣ ((n' + 1 : ℕ) : 𝓞 L) := by
      rw [w334602]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hs')
    obtain ⟨y', hy'⟩ := hdvd
    have h1 : w398590.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤ w398590.intValuation (Z ^ c - 1) := by
      rw [hy', map_mul, hr, hs, ← Valuation.map_neg, neg_sub]
      exact mul_le_of_le_one_right' (w398590.intValuation_le_one y')
    exact absurd hVc (not_lt.mpr h1)
  have := congrArg (algebraMap (𝓞 L) L) hZc
  rw [map_pow, map_one] at this
  exact this

theorem w875656 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : w777038 K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ w223195 K n ⊔ w507089.w836705.w186004 K p k) :
    ¬ w507089.w988379 K L p ∧ w507089.v254319 K L p = 1 := by
  have key : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∀ σ : Gal(L/K), σ • Q = Q → σ = 1 :=
    fun Q hQ hQp σ hσ => w582424 hn hζ h p hp k hk hw Q hQ hQp σ hσ
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hQp, w713276⟩
    apply w713276
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    exact key Q hQ hQp σ (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q hσ))
  · unfold w507089.v254319
    split_ifs with hex
    · obtain ⟨Q, hQ, hQp, hfr⟩ := hex.choose_spec
      have := hQ.isPrime
      exact key Q hQ hQp _ (MulAction.mem_stabilizer_iff.mp hfr.mem_stabilizer)
    · rfl

end

end v648205.w538264.w107924
