import Mathlib
import P.M55061
import P.M79655
import P.M82355

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open v648205.w507089.w413431

private lemma w149091 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : w871372 K M F 1 u = u :=
  Units.ext (by change v089970 K M F 1 (u : F ⊗[K] M) = u; exact v834731 _)

private lemma w384618 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((w272462 (w871372 K M F σ)) ^ i) x = Additive.ofMul (w871372 K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, w149091]; rfl
  | succ i ih =>
    rw [pow_succ' (w272462 (w871372 K M F σ)) i, pow_succ' σ i, w364134]
    change (w272462 (w871372 K M F σ)) (((w272462 (w871372 K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma w956830 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma w892802 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    w917488 (w272462 (w871372 K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, w871372 K M F (σ ^ i) u) := by
  rw [w917488, w956830]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [w384618]
  rfl

private lemma w151341 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), v089970 K M F (σ ^ i) x = w225675 K M F x := by
  classical
  rw [w225675, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma w467219 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : w225675 K M F 1 = 1 := by
  simp only [w225675, map_one, Finset.prod_const_one]

private lemma w195212 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    w225675 K M F (x * y) = w225675 K M F x * w225675 K M F y := by
  simp [w225675, map_mul, Finset.prod_mul_distrib]

private lemma w250385 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ w390714 K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        w225675 K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, w467219]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, w195212, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : w225675 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← w195212, Units.inv_mul, w467219]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = w225675 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = w225675 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem w686960 (hcyc : IsCyclic Gal(M/K)) :
    (w390714 K M v).index = Module.finrank K M / w308719 K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have w581550 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := w202974 (v := v) σ hσ
  have hm1 : Nat.card (w881043 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - w272462 (w871372 K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (w917488 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change w917488 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [w892802] at hx'
    have w728137 : ∏ i ∈ Finset.range (orderOf σ), v089970 K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := w046798 σ hσ x.toMul w728137
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (w871372 K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / w871372 K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - w272462 (w871372 K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - w272462 (w871372 K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (w554598 σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - w272462 (w871372 K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : w871372 K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - w272462 (w871372 K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : v089970 K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have w264725 : ∀ τ : Gal(M/K),
        v089970 K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [w000423]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := w593063 _ w264725
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((w917488 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - w272462 (w871372 K M (v.adicCompletion K) σ)).ker).comap π =
        (w390714 K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ w390714 K M v
    rw [w250385]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : w917488 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [w892802] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← w151341 σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (w892802 σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← w151341 σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), w871372 K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (v019152 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (w390714 K M v).index := by
    change ((w917488 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - w272462 (w871372 K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [w020314, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (v019152 (w272462 (w871372 K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / w308719 K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, w581550]

end v349236

end w836705

end w507089

end v648205
