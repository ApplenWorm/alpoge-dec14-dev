import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial Set

namespace w675311.E.v461021

theorem v481252 {k A B σ : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (x : σ → A) (p : MvPolynomial σ k) : φ (aeval x p) = aeval (fun i => φ (x i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem v393700 {k A σ : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype σ] (f : MvPolynomial σ k) :
    ∃ a : σ → MvPolynomial (σ ⊕ σ) k,
      (∀ x x' : σ → A, aeval x f - aeval x' f = ∑ i, aeval (Sum.elim x x') (a i) * (x i - x' i)) ∧
        ∀ (x : σ → A) i, aeval (Sum.elim x x) (a i) = aeval x (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, h1, h2⟩ := hp
    obtain ⟨b, h3, h4⟩ := hq
    refine ⟨a + b, fun x x' => ?_, fun x i => by simp [h2, h4]⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← h1, ← h3]
    ring
  | mul_X p u hp =>
    obtain ⟨a, h1, h2⟩ := hp
    refine ⟨fun i => a i * X (.inl u) + if i = u then rename .inr p else 0, fun x x' => ?_, fun x i => ?_⟩
    · have h3 : ∀ i, aeval (Sum.elim x x') (a i * X (.inl u) + if i = u then rename .inr p else 0) * (x i - x' i) =
          aeval (Sum.elim x x') (a i) * (x i - x' i) * x u + if i = u then aeval x' p * (x u - x' u) else 0 := by
        intro i
        split_ifs with h
        · subst h
          simp [aeval_rename]
          ring
        · simp
          ring
      simp only [h3, Finset.sum_add_distrib, ← Finset.sum_mul, ← h1]
      simp
      ring
    · by_cases h : i = u
      · subst h
        simp [aeval_rename, h2]
        ring
      · simp [h2, h, pderiv_X, Pi.single_eq_of_ne' h]
        ring

theorem delta {k Ω σ γ : Type} [CommRing k] [Field Ω] [Algebra k Ω] [Fintype σ] [Fintype γ] [DecidableEq γ]
    (κ : γ → σ) (G : γ → MvPolynomial σ k) : ∃ Δ : MvPolynomial (σ ⊕ σ) k,
      (∀ x : σ → Ω, aeval (Sum.elim x x) Δ = aeval x (Matrix.of fun i j => pderiv (κ j) (G i)).det) ∧
      ∀ x x' : σ → Ω, (∀ j, aeval x (G j) = 0) → (∀ j, aeval x' (G j) = 0) → (∀ i ∉ range κ, x i = x' i) → x ≠ x' →
        aeval (Sum.elim x x') Δ = 0 := by
  classical
  choose a h1 h2 using fun j => v393700 (A := Ω) (G j)
  refine ⟨(Matrix.of fun i j => a i (κ j)).det, fun x => ?_, fun x x' hx hx' h h0 => ?_⟩
  · rw [AlgHom.map_det, AlgHom.map_det]
    congr 1
    ext i j
    exact h2 i x (κ j)
  rw [AlgHom.map_det]
  by_cases hκ : Function.Injective κ
  · by_contra hd
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero hd (v := fun m => x (κ m) - x' (κ m)) (funext fun j => by
      have h4 := h1 j x x'
      rw [hx, hx', sub_self] at h4
      rw [Pi.zero_apply, h4]
      exact Finset.sum_of_injOn κ hκ.injOn (fun _ _ => Finset.mem_univ _)
        (fun i _ hi => by rw [h i (by simpa using hi), sub_self, mul_zero]) fun m _ => rfl)
    refine h0 (funext fun i => ?_)
    by_cases hi : i ∈ range κ
    · obtain ⟨m, rfl⟩ := hi
      exact sub_eq_zero.1 (congrFun h3 m)
    · exact h i hi
  · obtain ⟨m, m', e, w713276⟩ := Function.not_injective_iff.1 hκ
    exact Matrix.det_zero_of_column_eq w713276 fun j => by simp [e]

theorem v729879 {k A K L Ω σ : Type} [Field k] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Field Ω] [IsAlgClosed Ω] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Algebra k L]
    [Algebra k Ω] [IsScalarTower k L Ω] (B : Subalgebra k L) (hB : ∀ a, algebraMap A L a ∈ B) (ξ : σ → L)
    (h1 : ∀ i, ξ i ∈ B) (h2 : ∀ i, IsIntegral A (ξ i)) (Δ : MvPolynomial (σ ⊕ σ) k) : ∀ w : L, IsIntegral A w →
      ∃ b ∈ B, algebraMap L Ω b =
        ∑ s : L →ₐ[K] Ω, aeval (Sum.elim (fun i => algebraMap L Ω (ξ i)) fun i => s (ξ i)) Δ * s w := by
  induction Δ using MvPolynomial.induction_on with
  | C c =>
    intro w hw
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := K) hw)
    refine ⟨algebraMap k L c * algebraMap A L t, mul_mem (B.algebraMap_mem c) (hB t), ?_⟩
    simp only [aeval_C, ← Finset.mul_sum]
    rw [← trace_eq_sum_embeddings Ω, ← ht, map_mul, ← IsScalarTower.algebraMap_apply k,
      IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply K L Ω]
  | add p q hp hq =>
    intro w hw
    obtain ⟨b, hb, e⟩ := hp w hw
    obtain ⟨b', hb', e'⟩ := hq w hw
    exact ⟨b + b', add_mem hb hb', by simp only [map_add, add_mul, Finset.sum_add_distrib, e, e']⟩
  | mul_X p u hp =>
    intro w hw
    rcases u with i | i
    · obtain ⟨b, hb, e⟩ := hp w hw
      refine ⟨b * ξ i, mul_mem hb (h1 i), ?_⟩
      rw [map_mul, e, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [map_mul, aeval_X, Sum.elim_inl, mul_right_comm]
    · obtain ⟨b, hb, e⟩ := hp (ξ i * w) ((h2 i).mul hw)
      refine ⟨b, hb, e.trans (Finset.sum_congr rfl fun s _ => ?_)⟩
      rw [map_mul, map_mul, aeval_X, Sum.elim_inr, mul_assoc]

theorem v537254 {k A K L σ γ : Type} [Field k] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [CharZero K]
    [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra k K]
    [Algebra k L] [IsScalarTower k K L] [Fintype σ] [Fintype γ] [DecidableEq γ] (ξ : σ → L) (κ : γ → σ)
    (G : γ → MvPolynomial σ k) (w : L) (ht : IntermediateField.adjoin k (range ξ) = ⊤) (hG : ∀ j, aeval ξ (G j) = 0)
    (hB : ∀ a, algebraMap A L a ∈ Algebra.adjoin k (range ξ)) (hK : ∀ i ∉ range κ, ∃ c, algebraMap K L c = ξ i)
    (h2 : ∀ i, IsIntegral A (ξ i)) (hw : IsIntegral A w) :
    aeval ξ (Matrix.of fun i j => pderiv (κ j) (G i)).det * w ∈ Algebra.adjoin k (range ξ) := by
  have ht' : IntermediateField.adjoin K (range ξ) = ⊤ := IntermediateField.adjoin_eq_top_of_adjoin_eq_top k ht
  have : FiniteDimensional K L := by
    have h := IntermediateField.finiteDimensional_adjoin (K := K) (S := range ξ) (by
      rintro _ ⟨i, rfl⟩
      exact (h2 i).tower_top)
    rw [ht'] at h
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨Δ, d1, d2⟩ := delta (Ω := AlgebraicClosure L) κ G
  obtain ⟨b, hb, e⟩ := v729879 (K := K) (Ω := AlgebraicClosure L) _ hB ξ (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) h2 Δ w hw
  have h3 : ∀ (s : L →ₐ[K] AlgebraicClosure L) j, aeval (fun i => s (ξ i)) (G j) = 0 := fun s j =>
    (v481252 (s.restrictScalars k) ξ (G j)).symm.trans (by rw [hG, map_zero])
  rw [Finset.sum_eq_single (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) (fun s _ hs => ?_) (by simp)] at e
  · have e' : b = aeval ξ (Matrix.of fun i j => pderiv (κ j) (G i)).det * w := by
      refine (algebraMap L (AlgebraicClosure L)).injective (e.trans ?_)
      rw [map_mul, ← aeval_algebraMap_apply]
      exact congrArg (· * _) (d1 _)
    exact e' ▸ hb
  · refine mul_eq_zero_of_left (d2 _ _ (h3 (IsScalarTower.toAlgHom K L _)) (h3 s) (fun i hi => ?_) fun h => hs ?_) _
    · obtain ⟨c, hc⟩ := hK i hi
      rw [← hc, s.commutes, AlgHom.commutes]
    · ext z
      obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff K ξ z).1 (ht' ▸ IntermediateField.mem_top)
      rw [map_div₀, map_div₀, v481252, v481252, v481252, v481252, ← h]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem v044035 {k L σ γ τ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [Fintype γ] [DecidableEq γ]
    (ξ : σ → L) (κ : γ → σ) (G : γ → MvPolynomial σ k) (w : L) (t : τ → L)
    (ht : IntermediateField.adjoin k (range ξ) = ⊤) (hG : ∀ j, aeval ξ (G j) = 0) (hi : AlgebraicIndependent k t)
    (e : ξ '' (range κ)ᶜ = range t) (h2 : ∀ i, IsIntegral (Algebra.adjoin k (ξ '' (range κ)ᶜ)) (ξ i))
    (hw : IsIntegral (Algebra.adjoin k (range ξ)) w) :
    aeval ξ (Matrix.of fun i j => pderiv (κ j) (G i)).det * w ∈ Algebra.adjoin k (range ξ) := by
  have : IsIntegrallyClosed (Algebra.adjoin k (ξ '' (range κ)ᶜ)) := by
    rw [e]; exact IsIntegrallyClosed.of_equiv hi.aevalEquiv.toRingEquiv
  have h3 : Algebra.adjoin k (range ξ) ≤
      (integralClosure (Algebra.adjoin k (ξ '' (range κ)ᶜ)) L).restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h2 i)
  have h4 : IsIntegral (integralClosure (Algebra.adjoin k (ξ '' (range κ)ᶜ)) L) w :=
    hw.map_of_comp_eq ((algebraMap (Algebra.adjoin k (range ξ)) L).codRestrict _ fun a => h3 a.2) (RingHom.id L)
      (RingHom.ext fun _ => rfl)
  have : CharZero (IntermediateField.adjoin k (ξ '' (range κ)ᶜ)) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  exact v537254 (K := IntermediateField.adjoin k (ξ '' (range κ)ᶜ)) ξ κ G w ht hG
    (fun a => Algebra.adjoin_mono (image_subset_range _ _) a.2)
    (fun i hi => ⟨⟨ξ i, IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩⟩, rfl⟩) h2 (isIntegral_trans w h4)

end w675311.E.v461021
