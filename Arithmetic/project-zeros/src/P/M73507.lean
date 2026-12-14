import Mathlib
import P.M51919
import P.M86306

namespace v648205

namespace w507089

namespace w836705

namespace v349236

namespace w938644

open NumberField

open IsDedekindDomain FractionalIdeal

private noncomputable def w194927 (M : Type) [Field M] [NumberField M] (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩

private noncomputable def v121985 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z : M) : ℤ :=
  count M v (spanSingleton (nonZeroDivisors (𝓞 M)) z)

private theorem v232594 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : v121985 M v (z * w) = v121985 M v z + v121985 M v w := by
  unfold v121985
  rw [← spanSingleton_mul_spanSingleton, count_mul M v (spanSingleton_ne_zero_iff.mpr hz)
    (spanSingleton_ne_zero_iff.mpr hw)]

private theorem v976526 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M)) :
    v121985 M v 1 = 0 := by
  unfold v121985
  rw [spanSingleton_one, count_one]

private theorem w620740 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : v121985 M v (z / w) = v121985 M v z - v121985 M v w := by
  have h := v232594 M v (z / w) w (div_ne_zero hz hw) hw
  rw [div_mul_cancel₀ z hw] at h
  omega

private theorem w844979 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (n : ℕ) (h1 : r ∈ v.asIdeal ^ n) (h2 : r ∉ v.asIdeal ^ (n + 1)) :
    v121985 M v (algebraMap (𝓞 M) M r) = n := by
  have hr : r ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hs : Ideal.span {r} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hr
  unfold v121985
  rw [← coeIdeal_span_singleton, count_coe M v hs,
    Ideal.count_associates_factors_eq hs v.isPrime v.ne_bot,
    Ideal.count_normalizedFactors_eq (p := v.asIdeal)
      ((Ideal.span_singleton_le_iff_mem _).mpr h1)
      (by rwa [Ideal.span_singleton_le_iff_mem])]

private theorem w211205 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (hr : r ≠ 0) : ∃ n : ℕ, r ∈ v.asIdeal ^ n ∧ r ∉ v.asIdeal ^ (n + 1) := by
  classical
  have hex : ∃ n : ℕ, r ∉ v.asIdeal ^ n := by
    by_contra h
    push Not at h
    apply hr
    have hb := Ideal.iInf_pow_eq_bot_of_isDomain (I := v.asIdeal) v.isPrime.ne_top
    rw [← Ideal.mem_bot, ← hb, Ideal.mem_iInf]
    exact h
  have hn : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at this
    exact this
  · rw [← Nat.succ_eq_add_one, ← hm]
    exact Nat.find_spec hex

private theorem w062027 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (I : Ideal (𝓞 M)) (r : 𝓞 M) (k : ℕ) :
    galRestrict (𝓞 K) K M (𝓞 M) σ r ∈ I ^ k ↔
      r ∈ (I.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ^ k := by
  set τ := galRestrict (𝓞 K) K M (𝓞 M) σ
  have e : ∀ J : Ideal (𝓞 M), J.comap τ = J.map (τ.symm : 𝓞 M →+* 𝓞 M) := by
    intro J
    exact (Ideal.map_comap_of_equiv (τ.symm : 𝓞 M ≃+* 𝓞 M)).symm
  rw [← Ideal.mem_comap, e, e, Ideal.map_pow]

private theorem w990882 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = v.asIdeal.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) (r : 𝓞 M) (hr : r ≠ 0) :
    v121985 M v (σ (algebraMap (𝓞 M) M r)) = v121985 M w (algebraMap (𝓞 M) M r) := by
  obtain ⟨n, h1, h2⟩ := w211205 M w r hr
  rw [← algebraMap_galRestrict_apply (𝓞 K) σ r, w844979 M w r n h1 h2]
  rw [hw, ← w062027] at h1 h2
  exact w844979 M v _ n h1 h2

private theorem w862272 (M : Type) [Field M] [NumberField M] {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : ι → HeightOneSpectrum (𝓞 M)) (hP : Function.Injective P) (i : ι) :
    ∃ y : 𝓞 M, y ≠ 0 ∧ ∀ j, v121985 M (P j) (algebraMap (𝓞 M) M y) = if j = i then 1 else 0 := by
  classical
  obtain ⟨π, w237831, w790510⟩ : ∃ π, π ∈ (P i).asIdeal ∧ π ∉ (P i).asIdeal ^ 2 := by
    have := Ideal.pow_lt_self (P i).asIdeal (P i).ne_bot (P i).isPrime.ne_top 2 le_rfl
    obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt this
    exact ⟨π, h1, h2⟩
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun j => (P j).asIdeal) (fun j => if j = i then 2 else 1)
    (fun j _ => Ideal.prime_of_isPrime (P j).ne_bot (P j).isPrime)
    (fun j _ k _ hjk h => hjk (hP (HeightOneSpectrum.ext h)))
    (fun j => if j.1 = i then π else 1)
  have hyi := hy i (Finset.mem_univ i)
  simp only [ite_true] at hyi
  have hy2 : y ∉ (P i).asIdeal ^ 2 := by
    intro h
    apply w790510
    have := Ideal.sub_mem _ h hyi
    simpa using this
  have hy0 : y ≠ 0 := fun h => hy2 (h ▸ Submodule.zero_mem _)
  refine ⟨y, hy0, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true]
    have hy1 : y ∈ (P j).asIdeal ^ 1 := by
      rw [pow_one]
      have h' := Ideal.pow_le_self (two_ne_zero) hyi
      have := Ideal.add_mem _ h' w237831
      simpa using this
    exact_mod_cast w844979 M (P j) y 1 hy1 hy2
  · have w931535 := hy j (Finset.mem_univ j)
    simp only [hj, ite_false, pow_one] at w931535
    simp only [hj, ite_false]
    have w286368 : y ∉ (P j).asIdeal ^ (0 + 1) := by
      intro h
      rw [zero_add, pow_one] at h
      have := Ideal.sub_mem _ h w931535
      simp only [sub_sub_cancel] at this
      exact (P j).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have := w844979 M (P j) y 0 (by simp) w286368
    exact_mod_cast this

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w585352 (σ : Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
    (hπ : ∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    ∃ φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ),
      Function.Surjective φ ∧
      (∀ x : Mˣ, φ x = 1 ↔ ∀ Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
        x ∈ w186004 M Q.1 0) ∧
      ∀ x : Mˣ, φ (Units.map (σ : M →* M) x) =
        Multiplicative.ofAdd (Multiplicative.toAdd (φ x) ∘ π) := by
  classical
  let h : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → HeightOneSpectrum (𝓞 M) :=
    fun Q => w194927 M Q.1 Q.2.1
  have hinj : Function.Injective h := fun Q Q' e =>
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal e)
  have w725743 : Function.Injective (algebraMap (𝓞 M) M) := IsFractionRing.injective (𝓞 M) M
  let φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun Q => v121985 M (h Q) (x : M))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_one, Units.val_one, v976526, Pi.zero_apply]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, Units.val_mul]
        exact v232594 M _ _ _ x.ne_zero y.ne_zero }
  have hφ : ∀ x Q, Multiplicative.toAdd (φ x) Q = v121985 M (h Q) (x : M) := fun _ _ => rfl
  have hp0 : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ 0 := by
    have hpb : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [Ne, Submodule.zero_eq_bot]
    exact Ideal.map_ne_bot_of_ne_bot hpb
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have := (Ideal.finite_factors hp0).to_subtype
    refine Finite.of_injective
      (β := {v : HeightOneSpectrum (𝓞 M) | v.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p})
      (fun Q => ⟨h Q, ?_⟩) ?_
    · show Q.1 ∣ _
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact Q.2.2.ge
    · intro Q Q' e
      exact hinj (congrArg Subtype.val e)
  let _ := Fintype.ofFinite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f
    choose y hy0 hy using fun Q => w862272 M h hinj Q
    let u : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → Mˣ := fun Q =>
      Units.mk0 (algebraMap (𝓞 M) M (y Q)) ((map_ne_zero_iff _ w725743).mpr (hy0 Q))
    have hu : ∀ Q, φ (u Q) = Multiplicative.ofAdd (Pi.single Q 1) := by
      intro Q
      apply Multiplicative.toAdd.injective
      funext Q'
      rw [hφ, toAdd_ofAdd, Pi.single_apply]
      exact hy Q Q'
    refine ⟨∏ Q, u Q ^ (Multiplicative.toAdd f Q), ?_⟩
    rw [map_prod]
    simp only [map_zpow, hu, ← ofAdd_zsmul, ← ofAdd_sum]
    apply Multiplicative.toAdd.injective
    funext Q'
    simp [Finset.sum_apply, Pi.single_apply]
  · intro x
    have e1 : φ x = 1 ↔ ∀ Q, v121985 M (h Q) (x : M) = 0 := by
      rw [← funext_iff (g := fun _ => (0 : ℤ))]
      constructor
      · intro e
        funext Q
        rw [← hφ, e]
        rfl
      · intro e
        apply Multiplicative.toAdd.injective
        funext Q
        rw [hφ]
        exact congrFun e Q
    rw [e1]
    exact forall_congr' fun Q => (v502187.w471137 (h Q) x).symm
  · intro x
    apply Multiplicative.toAdd.injective
    funext Q
    rw [toAdd_ofAdd, Function.comp_apply, hφ, hφ]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (𝓞 M) M b ≠ 0 := (map_ne_zero_iff _ w725743).mpr w055743
    have ha' : algebraMap (𝓞 M) M a ≠ 0 := by
      intro e
      rw [e, zero_div] at hab
      exact x.ne_zero hab.symm
    have ha0 : a ≠ 0 := fun e => ha' (by rw [e, map_zero])
    have hσ : ((Units.map (σ : M →* M) x : Mˣ) : M) = σ (algebraMap (𝓞 M) M a) / σ (algebraMap (𝓞 M) M b) := by
      change σ (x : M) = _
      rw [← hab, map_div₀]
    rw [hσ, ← hab, w620740 M _ _ _ ((map_ne_zero σ).mpr ha') ((map_ne_zero σ).mpr hb'),
      w620740 M _ _ _ ha' hb', w990882 σ (h Q) (h (π Q)) (hπ Q) a ha0,
      w990882 σ (h Q) (h (π Q)) (hπ Q) b w055743]

end w938644

end v349236

end w836705

end w507089

end v648205
