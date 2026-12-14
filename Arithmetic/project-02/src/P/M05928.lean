import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w620543

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev w648824 : Type := AdicCompletion (maximalIdeal O) O

lemma w423977 : maximalIdeal (w648824 O) = (maximalIdeal O).map (algebraMap O (w648824 O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (w648824 O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma w306083 {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (w648824 O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (w648824 O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma w045986 {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (w648824 O) = Ideal.span {algebraMap O (w648824 O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (w648824 O)) =
      Ideal.span {algebraMap O (w648824 O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, w423977]

lemma v075329 {ϖ : O} (hϖ : Irreducible ϖ) (x : w648824 O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : w648824 O), IsUnit u ∧ x = u * algebraMap O (w648824 O) ϖ ^ k := by
  have w462571 : ∀ k, maximalIdeal (w648824 O) ^ k = Ideal.span {algebraMap O (w648824 O) ϖ ^ k} := by
    intro k; rw [w045986 O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (w648824 O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (w648824 O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, w159613⟩ : ∃ n, x ∉ maximalIdeal (w648824 O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (w648824 O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have w143865 : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w143865
  have hxk := w159613 k (Nat.lt_succ_self k)
  rw [w462571, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [w462571, pow_succ, Ideal.mem_span_singleton]
  rw [w045986 O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma v951006 : IsDomain (w648824 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (w648824 O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := v075329 O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := v075329 O hϖ b hb
    have : (u * w) * (algebraMap O (w648824 O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact w306083 O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma w195505 [IsDomain (w648824 O)] : IsDiscreteValuationRing (w648824 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (w648824 O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (w648824 O) ϖ ≠ 0 := by simpa using w306083 O hϖ 1
    have hp : Prime (algebraMap O (w648824 O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← w045986 O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := v075329 O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : w648824 O) :
    ∃ x, y - algebraMap O (w648824 O) x ∈ maximalIdeal (w648824 O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (w648824 O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (w648824 O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← w423977] at h
  exact h

end w620543

theorem w620543 : v124744 := by
  intro O _ _ _
  have := w620543.v951006 O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨w620543.w648824 O, inferInstance, inferInstance, w620543.w195505 O,
    inferInstance, inferInstance, (w620543.w423977 O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, w620543.approx O⟩

end w439130.w285463
