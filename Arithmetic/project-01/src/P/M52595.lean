import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial Set

namespace w675311.w590152

theorem w475112 {E R σ : Type} [CommRing E] [CommRing R] [Algebra E R] (x : σ → R) (l : σ) (hl : x l = 1)
    (f : MvPolynomial σ E) : ∃ k₀, ∀ k ≥ k₀, ∃ f' : MvPolynomial σ E, f'.IsHomogeneous k ∧ aeval x f' = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun k _ => ⟨C c * X l ^ k, ?_, by simp [hl]⟩⟩
    simpa using (isHomogeneous_C σ c).mul ((isHomogeneous_X E l).pow k)
  | add p q hp hq =>
    obtain ⟨k₁, h₁⟩ := hp
    obtain ⟨k₂, h₂⟩ := hq
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    obtain ⟨p', hp, f670928⟩ := h₁ k (le_of_max_le_left hk)
    obtain ⟨q', hq, eq⟩ := h₂ k (le_of_max_le_right hk)
    exact ⟨p' + q', hp.add hq, by rw [map_add, map_add, f670928, eq]⟩
  | mul_X p u hp =>
    obtain ⟨k₁, h₁⟩ := hp
    refine ⟨k₁ + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨p', hp, f670928⟩ := h₁ k' (by omega)
    exact ⟨p' * X u, hp.mul (isHomogeneous_X E u), by rw [map_mul, map_mul, f670928]⟩

theorem v489398 {E σ : Type} [CommRing E] {k : ℕ} {u v : MvPolynomial σ E} (hu : u.IsHomogeneous k) (w573381 : v.IsHomogeneous k)
    (p : Polynomial E) : ∃ F : MvPolynomial σ E, F.IsHomogeneous (k * p.natDegree) ∧ ∀ (Ω : Type) [Field Ω]
      (θ : MvPolynomial σ E →+* Ω), θ v ≠ 0 → θ F = θ v ^ p.natDegree * p.eval₂ (θ.comp C) (θ u / θ v) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * (u ^ i * v ^ (p.natDegree - i)), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    have h := (isHomogeneous_C σ (p.coeff i)).mul ((hu.pow i).mul (w573381.pow (p.natDegree - i)))
    rwa [zero_add, ← mul_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at h
  · intro Ω _ θ h
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [hj, Nat.add_sub_cancel_left, map_mul, map_mul, map_pow, map_pow, RingHom.comp_apply, div_pow, pow_add]
    field_simp

theorem v537254 {E R K σ : Type} [Field E] [Field R] [Algebra E R] [Field K] [IsAlgClosed K] [Algebra E K] (x : σ → R)
    (l : σ) (hl : x l = 1) (hx : IntermediateField.adjoin E (range x) = ⊤) (I : Ideal (MvPolynomial σ E))
    (hI : ∀ (f : MvPolynomial σ E) k, f.IsHomogeneous k → (f ∈ I ↔ aeval x f = 0)) (P : Ideal (MvPolynomial σ K))
    [P.IsPrime] (h1 : ∀ f, map (algebraMap E K) f ∈ P ↔ f ∈ I)
    (h2 : ∀ u v β, map (algebraMap E K) u - map (algebraMap E K) v * C β ∈ P → ∃ c : E, u - v * C c ∈ I) (α : R)
    (hα : IsAlgebraic E α) : α ∈ (⊥ : IntermediateField E R) := by
  by_cases h0 : α = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff E x α).1 (hx ▸ IntermediateField.mem_top)
  obtain ⟨k₁, hr⟩ := w475112 x l hl r
  obtain ⟨k₂, hs⟩ := w475112 x l hl s
  obtain ⟨u, hu, w012213⟩ := hr _ (le_max_left k₁ k₂)
  obtain ⟨v, w573381, ev⟩ := hs _ (le_max_right k₁ k₂)
  rw [← w012213, ← ev] at h
  have w961853 : aeval x v ≠ 0 := fun e => h0 (by rw [h, e, div_zero])
  obtain ⟨p, hp, f670928⟩ := hα
  obtain ⟨F, hF, w772004⟩ := v489398 hu w573381 p
  have hFI : F ∈ I := by
    refine (hI F _ hF).2 ?_
    have h3 := w772004 R (aeval x : MvPolynomial σ E →ₐ[E] R) w961853
    have h4 : ((aeval x : MvPolynomial σ E →ₐ[E] R) : MvPolynomial σ E →+* R).comp C = algebraMap E R := by
      ext c; simp
    rw [h4, RingHom.coe_coe, ← h, ← Polynomial.aeval_def, f670928, mul_zero] at h3
    exact h3
  let Ω := FractionRing (MvPolynomial σ K ⧸ P)
  let η : MvPolynomial σ K →+* Ω := (algebraMap (MvPolynomial σ K ⧸ P) Ω).comp (Ideal.Quotient.mk P)
  have hη : ∀ f, η f = 0 ↔ f ∈ P := fun f => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial σ K ⧸ P) Ω)
  clear_value η
  have hv1 : η (map (algebraMap E K) v) ≠ 0 := fun e => w961853 ((hI v _ w573381).1 ((h1 v).1 ((hη _).1 e)))
  have h5 := w772004 Ω (η.comp (map (algebraMap E K))) hv1
  rw [RingHom.comp_apply, (hη _).2 ((h1 F).2 hFI)] at h5
  have w911673 := (mul_eq_zero.1 h5.symm).resolve_left (pow_ne_zero _ hv1)
  have h7 : (η.comp (map (algebraMap E K))).comp C = (η.comp C).comp (algebraMap E K) := by
    ext c; simp
  rw [h7, ← Polynomial.eval₂_map, ← Polynomial.eval_map] at w911673
  have hp' : p.map (algebraMap E K) ≠ 0 := Polynomial.map_ne_zero hp
  have w376869 := (Polynomial.mem_roots (Polynomial.map_ne_zero (f := η.comp C) hp')).2 w911673
  rw [(IsAlgClosed.splits _).roots_map] at w376869
  obtain ⟨β, -, hβ⟩ := Multiset.mem_map.1 w376869
  obtain ⟨c, hc⟩ := h2 u v β ((hη _).1 (by
    rw [map_sub, map_mul]
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply] at hβ
    rw [hβ, mul_div_cancel₀ _ hv1, sub_self]))
  have w004267 := (hI _ _ (hu.sub (by simpa using w573381.mul (isHomogeneous_C σ c)))).1 hc
  rw [map_sub, map_mul, aeval_C, sub_eq_zero] at w004267
  rw [h, w004267, mul_div_cancel_left₀ _ w961853]
  exact IntermediateField.algebraMap_mem _ c

theorem const {E K σ : Type} [Field E] [Field K] [Algebra E K] (π : K →ₗ[E] E) (β : K) (g : MvPolynomial σ E)
    (h : ∀ α, g.coeff α = π ((C β : MvPolynomial σ K).coeff α)) : g = C (π β) := by
  classical
  ext α
  rw [h, coeff_C, coeff_C]
  split_ifs <;> simp

theorem proj (E K : Type) [Field E] [Field K] [Algebra E K] : ∃ π : K →ₗ[E] E, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap E K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap E K).injective)
  exact ⟨π, by simpa using LinearMap.congr_fun hπ 1⟩

theorem v485831 (k L : Type) [Field k] [Field L] [Algebra k L] (M : ℕ) (s : L) (hM : 0 < M) : ∃ (L' : Type) (_ : Field L')
    (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (ω : L'),
      FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) s) hM
  exact ⟨IntermediateField.adjoin L {w}, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨w, IntermediateField.mem_adjoin_simple_self L w⟩,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w), Subtype.ext hw⟩

theorem up {L L' : Type} [Field L] [Field L'] (f : L →+* L') (O : ValuationSubring L') {M : ℕ} (hM : 0 < M) {a b : L}
    {w : L'} (hw : w ^ M = f a) (h : (O.comap f).valuation a ≤ 1 * (O.comap f).valuation b ^ M) :
    O.valuation w ≤ O.valuation (f b) := by
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at h
  obtain ⟨c, hc⟩ := h
  refine le_of_pow_le_pow_left₀ hM.ne' zero_le ?_
  rw [← map_pow, ← map_pow, hw, ValuationSubring.valuation_le_iff]
  exact ⟨⟨f c, c.2⟩, by rw [← hc, map_mul, map_pow]⟩

end w675311.w590152
