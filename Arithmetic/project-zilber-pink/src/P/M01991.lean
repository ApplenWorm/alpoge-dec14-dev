import P.M28702

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.v080436
open Matrix w581521.w063846 w581521.H w581521.L w581521.w234091 IntermediateField Module NumberField
open w810138 (w478944)
open w810138.F (v343061)
variable {M : ℕ} {D : w063846}

theorem w867645 (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem v302180 (D : w063846) (M0 : 0 < M) : ∃ Δ : Finset (w473129 D.n), ∀ γ ∈ D.w499190 3, ∃ δ ∈ Δ, δ ∈ D.w499190 3 ∧ γ * δ⁻¹ ∈ D.w499190 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : w427199 D.n (ZMod M)) (h : ∃ γ ∈ D.w499190 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (w257436 g (r1 _ ⟨γ, g, rfl⟩)).2 (w014140.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem w796925 (C : D.v410370) {a : ℕ} {𝒜 : Fin a → w427199 D.n ℚ} (L : w816164 M 𝒜) {γ x} (g : γ ∈ D.w499190 M) (m : x ∈ D.X) (c₀) :
    v066965 C M 𝒜 c₀ (v089970 γ x) = v066965 C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact w772619 (w031811 (C.base M L.1 (v395425 L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := w772619 (w031811 (w462446 C) d (w430380 (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← w442933, ← w873907, ← e, w873907, w442933] at this
  exact this
theorem w956837 (σ : ℂ ≃+* ℂ) : ∃ F : w870640, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem v952775 (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R w160042 w669257 d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have w916073 : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two w916073 m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) w858269 (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have w911673 : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 w911673
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have w376869 : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have w004267 : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) w911673
  have w754179 : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right w916073 (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem w420516 (f1 : w230523.w459039) (w444202 : w810138.w527224.w248785) (w566004 : w810138.w527224.w164138) (r2 : w757445) (ga : w994896) (fr : w098449) : w494866 := by
  intro D C M a 𝒜 L
  classical
  have w654583 := v395425 L
  obtain ⟨N, w314287, hN⟩ := fr D C M L.1 w654583
  obtain ⟨Δ, hΔ⟩ := v302180 D L.1
  obtain ⟨e, he⟩ := w566004
  haveI := adjoin.finiteDimensional (C.base M L.1 w654583).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have w492572 := mul_ne_zero w314287.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (v952775 (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I w570589 x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((w462446 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.w499190 3,
      w810138.F.v089376 D.X (C.θ M) σ x (v089970 γ x) ∧ ∀ c₀ j, σ (v066965 C M 𝒜 c₀ x j) = v066965 C M 𝒜 c₀ (v089970 γ x) j := fun σ s w966821 => by
    obtain ⟨γ, g, u, a1, a2⟩ := w374647 C L.1 w654583 (s _ I.2.2.1) w966821 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (w772619 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 w654583 w966821).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) w966821 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (v066965 C M 𝒜 c₀ x) (Δ.image fun δ => v066965 C M 𝒜 c₀ (v089970 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← w796925 C L d3 (w308752 d2 m), ← w964983.P.w963817, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (v066965 C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI w086941 : NumberField (adjoin ℚ (Set.range (v066965 C M 𝒜 c₀ x))) := {}
  have w553964 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, w086941, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => w553964 q)
    (Finset.sum_empty.ge.trans (w570589 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ w839332 C y O]
  refine add_le_add (w570589 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => w553964 q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, w492572⟩
  obtain ⟨O, σ, v, w711549, b, w747348, w583709⟩ := w444202 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v w711549 ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v w711549 ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := w372730 O ((C.base M L.1 w654583).1.model.ne x m)
  obtain ⟨K', _, -, -, w513889⟩ := fin s
  have w285131 := hN x m γ g O s (w867645 O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, w823203⟩ => h' (.inr ⟨O, v, t, by simpa only [w772619 p] using t1, (w854379 p t).1 t2,
      by simpa only [w772619 p] using w823203⟩)) s1 ((w949594 j s).2 s1) fun i => ⟨s2 i, by
        rw [← w217535 j]
        exact w711549 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, w513889 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := w956837 σ
  exact w583709 ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (w796925 C L w285131 m c₀) i))) w747348))

end w581521.Z.v080436
