import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w745346
open Polynomial

theorem gen {K G : Type} [Field K] [Fintype G] (c : G → K) (hc : Function.Injective c) (m : G → ℤ) (τ : G)
    (h : m τ ≠ 0) : {x : K | (∀ t, x + c t ≠ 0) ∧ ∏ t, (x + c t) ^ m t = 1}.Finite := by
  classical
  have k : ∀ (e : G → ℕ) x, (∏ t, (X + C (c t)) ^ e t).eval x = ∏ t, (x + c t) ^ e t := fun e x => by simp [eval_prod]
  have z : ∀ e : G → ℕ, ∏ t, (-c τ + c t) ^ e t = 0 ↔ e τ ≠ 0 := fun e => by
    simp [Finset.prod_eq_zero_iff, neg_add_eq_zero, hc.eq_iff]
  have n : ∏ t, (X + C (c t)) ^ (m t).toNat - ∏ t, (X + C (c t)) ^ (-m t).toNat ≠ 0 := fun e => by
    have := congrArg (eval (-c τ) · = 0) (sub_eq_zero.1 e)
    simp only [k, z, eq_iff_iff] at this
    omega
  refine (Multiset.finite_toSet _).subset fun x ⟨a, b⟩ => (mem_roots n).2 ?_
  rw [IsRoot.def, eval_sub, k, k, sub_eq_zero, ← div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun t _ =>
    pow_ne_zero _ (a t)), ← Finset.prod_div_distrib, ← b]
  exact Finset.prod_congr rfl fun t _ => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (a t), Int.toNat_sub_toNat_neg]

theorem w532367 {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K] (R : Set K) [Finite R]
    (hR : ∀ σ : Gal(K/ℚ), ∀ a ∈ R, σ a ∈ R) : ∃ χ : K → K, (∀ (σ : Gal(K/ℚ)) a, σ (χ (σ⁻¹ a)) = χ a) ∧ Set.InjOn χ R ∧
      ∀ a ∈ R, χ a ≠ 0 ∧ ∀ b ∈ R, a + b ∈ R → χ (a + b) = χ a * χ b := by
  classical
  obtain ⟨φ, h1⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun p : {p : R × R // p.1 ≠ p.2} => (p.1.1 - p.1.2 : K)) fun p => sub_ne_zero.2 (Subtype.coe_ne_coe.2 p.2)
  obtain ⟨⟨d, d0⟩, h2⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun a : R => φ a
  obtain ⟨m, hm⟩ : ∃ m : K → ℤ, ∀ a ∈ R, (m a : ℚ) = d • φ a := ⟨fun a => (d • φ a).num, fun a h => by
    obtain ⟨z, e⟩ := h2 ⟨a, h⟩
    replace e : (z : ℚ) = d • φ a := e
    simp only [← e, Rat.num_intCast]⟩
  obtain ⟨b, w747348, w583709⟩ : ∃ b : Gal(K/ℚ) → K, Function.Injective b ∧ ∀ σ t, b (σ * t) = σ (b t) :=
    ⟨IsGalois.normalBasis ℚ K, Module.Basis.injective _, fun σ t => by
      rw [IsGalois.normalBasis_apply, IsGalois.normalBasis_apply t, AlgEquiv.mul_apply]⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (Set.infinite_range_of_injective (Rat.cast_injective (α := K))).exists_notMem_finite
    ((Set.finite_range fun t => -b t).union (Set.finite_iUnion fun p : {p : R × R // p.1 ≠ p.2} =>
      gen b w747348 (fun t => m (t⁻¹ p.1.1) - m (t⁻¹ p.1.2)) 1 fun e => h1 p (by
        have := congrArg (Int.cast : ℤ → ℚ) e
        simp only [inv_one, AlgEquiv.one_apply, Int.cast_sub, hm _ p.1.1.2, hm _ p.1.2.2, ← smul_sub, ← map_sub,
          Int.cast_zero] at this
        exact (smul_eq_zero.1 this).resolve_left (nonZeroDivisors.ne_zero d0))))
  have x0 : ∀ t, (x : K) + b t ≠ 0 := fun t e => hx (.inl ⟨t, (eq_neg_of_add_eq_zero_left e).symm⟩)
  have c0 : ∀ a, ∏ t, ((x : K) + b t) ^ m (t⁻¹ a) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (x0 t)
  refine ⟨fun a => ∏ t, (x + b t) ^ m (t⁻¹ a), fun σ a => ?_, fun a h a' h' e => by_contra fun n =>
    hx (.inr (Set.mem_iUnion.2 ⟨⟨(⟨a, h⟩, ⟨a', h'⟩), fun k => n (congrArg Subtype.val k)⟩, x0, ?_⟩)),
    fun a h => ⟨c0 a, fun a' h' k => ?_⟩⟩
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun t => by
      rw [map_zpow₀, map_add, map_ratCast, Equiv.coe_mulLeft]
      simp only [w583709, mul_inv_rev, AlgEquiv.mul_apply]
  · simp only [zpow_sub₀ (x0 _), Finset.prod_div_distrib]
    exact (div_eq_one_iff_eq (c0 a')).2 e
  · simp only [← Finset.prod_mul_distrib, ← zpow_add₀ (x0 _)]
    refine Finset.prod_congr rfl fun t _ => congrArg _ (Int.cast_injective (α := ℚ) ?_)
    rw [Int.cast_add, hm _ (hR _ _ h), hm _ (hR _ _ h'), hm _ (hR _ _ k), map_add, map_add, smul_add]

theorem w344779 : w540499 := by
  intro f w085608
  obtain ⟨K, _, _, s⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K), IsSplittingField ℚ K f :=
    ⟨f.SplittingField, _, inferInstance, by
      have := IsSplittingField.splittingField f
      convert this⟩
  have := IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  have hR : ∀ σ : Gal(K/ℚ), ∀ a ∈ f.rootSet K, σ a ∈ f.rootSet K := fun σ a h => rootSet_mapsTo (σ : K →ₐ[ℚ] K) h
  obtain ⟨χ, c1, c2, w915672⟩ := w532367 (f.rootSet K) hR
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun a : f.rootSet K => (a : K)) fun a =>
    χ a / Fintype.card Gal(K/ℚ)).2 fun _ _ e => by rw [e]
  obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap ℚ K)
    (∑ σ : Gal(K/ℚ), p.map (σ : K →+* K))).2 fun k => ⟨Algebra.trace ℚ K (p.coeff k), by
      rw [trace_eq_sum_automorphisms]; simp⟩)
  have e : ∀ a ∈ f.rootSet K, aeval a P = χ a := fun a h => by
    rw [← eval_map_algebraMap, hP, eval_finsetSum, Finset.sum_congr (g := fun _ => χ a / Fintype.card Gal(K/ℚ)) rfl
      fun σ _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _
        (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    rw [← c1 σ a, ← map_natCast σ, ← map_div₀, ← hp ⟨_, hR σ⁻¹ a h⟩]
    exact (congrArg (eval · _) (σ.apply_symm_apply a).symm).trans (eval_map_apply (σ : K →+* K) _)
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have i : Function.Injective ι := ι.toRingHom.injective
  rw [← (IsSplittingField.splits K f).image_rootSet ι]
  refine ⟨P, ?_, ?_⟩
  · rintro _ ⟨a, h, rfl⟩ _ ⟨b, h', rfl⟩ k
    simp only [aeval_algHom_apply, e a h, e b h'] at k
    rw [c2 h h' (i k)]
  · rintro _ ⟨a, h, rfl⟩
    refine ⟨by rw [aeval_algHom_apply, e a h]; exact (map_ne_zero ι).2 (w915672 a h).1, ?_⟩
    rintro _ ⟨b, h', rfl⟩ k
    rw [← map_add] at k ⊢
    replace k := i.mem_set_image.1 k
    simp only [aeval_algHom_apply, e a h, e b h', e _ k, (w915672 a h).2 b h' k, map_mul]

end w581521.w234091.w745346
