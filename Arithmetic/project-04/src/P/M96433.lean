import P.M43963

set_option autoImplicit false
noncomputable section
namespace w803620.w451569
open Set MvPolynomial TensorProduct
variable {k F L K S L' : Type} [Field k] [Field F] [Field L] [Field K] [Field S] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L] [Algebra k K] [Algebra k L'] (j : K →ₐ[k] L) (j' : K →ₐ[k] L')

theorem w271675 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] F) (hi : Function.Injective i) (i' : A →ₐ[k] L')
    (li : ∀ (ι : Type) (f : ι → K), LinearIndependent k f → LinearIndependent F (j ∘ f)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (α : A →ₐ[k] T) (β : K →ₐ[k] T) (φ : T →ₐ[k] L) (ψ : T →ₐ[k] L'),
      (∀ a, φ (α a) = algebraMap F L (i a)) ∧ (∀ x, φ (β x) = j x) ∧ (∀ a, ψ (α a) = i' a) ∧ (∀ x, ψ (β x) = j' x) ∧
        ∀ t, φ t = 0 → t = 0 := by
  refine ⟨A ⊗[k] K, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k F L).comp i) j fun _ _ => .all _ _,
    Algebra.TensorProduct.lift i' j' fun _ _ => .all _ _, fun a => by simp, fun a => by simp, fun a => by simp,
    fun a => by simp, fun t h => ?_⟩
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right (Module.Basis.ofVectorSpace k K) t
  have := linearIndependent_iff'.1 (li _ _ (Module.Basis.ofVectorSpace k K).linearIndependent) c.support (fun l => i (c l)) (by
    rw [← h, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]; rfl)
  exact Finset.sum_eq_zero fun l m => by
    rw [hi ((this l m).trans (map_zero i).symm)]
    exact zero_tmul _ _

theorem w968666 {p : L} (hp : p ∈ Algebra.adjoin F (range j)) :
    p ∈ Submodule.span F (range (j ∘ Module.Basis.ofVectorSpace k K)) := by
  have h : p ∈ Subalgebra.toSubmodule (Algebra.adjoin F (range j)) := hp
  rw [Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun y hy => ?_) h
  obtain ⟨x, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange j)).2 (fun _ h => h) hy
  refine Submodule.span_subset_span k F _ ?_
  rw [range_comp]
  exact Submodule.apply_mem_span_image_of_mem_span j.toLinearMap ((Module.Basis.ofVectorSpace k K).mem_span x)

variable [Algebra k S] [Algebra S L'] [IsScalarTower k S L']
theorem w931903 (w848696 : ValuationSubring F) [Algebra k w848696] (hk : ∀ c, (algebraMap k w848696 c : F) = algebraMap k F c) (r : w848696 →ₐ[k] S)
    (hr : ∀ a : w848696, w848696.valuation a < 1 → r a = 0)
    (li : ∀ (ι : Type) (f : ι → K), LinearIndependent k f → LinearIndependent F (j ∘ f))
    (w341340 : ∀ (ι : Type) (f : ι → K), LinearIndependent k f → LinearIndependent S (j' ∘ f)) :
    ∃ O : ValuationSubring L, O.comap (algebraMap F L) = w848696 ∧
      (∀ (τ σ : Type) (u : τ → w848696) (z : σ → K) (P : MvPolynomial (τ ⊕ σ) k),
        aeval (Sum.elim (algebraMap S L' ∘ fun n => r (u n)) (j' ∘ z)) P ≠ 0 →
          O.valuation (aeval (Sum.elim (algebraMap F L ∘ fun n => (u n : F)) (j ∘ z)) P) = 1) ∧
      ∀ (ι : Type) (s : Finset ι) (a : ι → F) (f : ι → K), LinearIndependent k f → ∃ a₀, (a₀ = 0 ∨ ∃ l, a₀ = a l) ∧
        O.valuation (∑ l ∈ s, a l • j (f l)) = O.valuation (algebraMap F L a₀) ∧
          ∀ l ∈ s, O.valuation (algebraMap F L (a l)) ≤ O.valuation (algebraMap F L a₀) := by
  obtain ⟨T, _, _, α, β, φ, ψ, h1, h2, h3, h4, h5⟩ := w271675 j j' (⟨w848696.subtype, hk⟩ : w848696 →ₐ[k] F) Subtype.val_injective
    ((IsScalarTower.toAlgHom k S L').comp r) li
  replace h1 : ∀ a : w848696, φ (α a) = algebraMap F L a := h1
  replace h3 : ∀ a : w848696, ψ (α a) = algebraMap S L' (r a) := h3
  have := RingHom.ker_isPrime ψ.toRingHom
  obtain ⟨O, hO⟩ := w281866.v485645 φ.toRingHom (RingHom.ker ψ.toRingHom) fun t h => (h5 t h).symm ▸ zero_mem _
  replace hO : ∀ t, φ t ∈ O ∧ (O.valuation (φ t) = 1 ↔ ψ t ≠ 0) := hO
  have up : ∀ a : w848696, O.valuation (algebraMap F L a) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (h1 a ▸ (hO _).1)
  refine ⟨O, ?_, fun τ σ u z P hP => ?_, fun ι s a f hf => ?_⟩
  · ext a
    refine ⟨fun h => by_contra fun n => ?_, fun h => (O.valuation_le_one_iff _).1 (up ⟨a, h⟩)⟩
    have m := (w848696.mem_or_inv_mem a).resolve_left n
    have a0 : a ≠ 0 := fun e => n (e ▸ w848696.zero_mem)
    have z := hr ⟨_, m⟩ (by
      change w848696.valuation a⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (w848696.valuation_le_one_iff a).1 n)))
    refine (hO (α ⟨_, m⟩)).2.1 (le_antisymm ((O.valuation_le_one_iff _).2 (hO _).1) ?_) (by rw [h3, z, map_zero])
    rw [h1]
    change 1 ≤ O.valuation (algebraMap F L a⁻¹)
    rw [map_inv₀, map_inv₀]
    exact (one_le_inv₀ (O.valuation.pos_iff.2 ((map_ne_zero _).2 a0))).2 ((O.valuation_le_one_iff _).2 h)
  · have e1 : (fun n => φ (Sum.elim (α ∘ u) (β ∘ z) n)) = Sum.elim (algebraMap F L ∘ fun n => (u n : F)) (j ∘ z) := by
      funext n; cases n; exacts [h1 _, h2 _]
    have e2 : (fun n => ψ (Sum.elim (α ∘ u) (β ∘ z) n)) = Sum.elim (algebraMap S L' ∘ fun n => r (u n)) (j' ∘ z) := by
      funext n; cases n; exacts [h3 _, h4 _]
    have := (hO (aeval (Sum.elim (α ∘ u) (β ∘ z)) P)).2
    rw [comp_aeval_apply, comp_aeval_apply, e1, e2] at this
    exact this.2 hP
  · by_cases z : ∀ l ∈ s, a l = 0
    · exact ⟨0, .inl rfl, by rw [Finset.sum_eq_zero fun l m => by rw [z l m, zero_smul], map_zero (algebraMap F L)],
        fun l m => by rw [z l m]⟩
    obtain ⟨l₁, m₁, n₁⟩ : ∃ l ∈ s, a l ≠ 0 := by simpa using z
    obtain ⟨l₀, m₀, w382937⟩ := s.exists_max_image (fun l => w848696.valuation (a l)) ⟨l₁, m₁⟩
    have a0 : a l₀ ≠ 0 := w848696.valuation.pos_iff.1 ((w848696.valuation.pos_iff.2 n₁).trans_le (w382937 l₁ m₁))
    have : ∀ l ∈ s, ∃ b : w848696, a l = a l₀ * b := fun l m => ⟨⟨a l / a l₀, (w848696.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (w382937 l m) zero_le)⟩, (mul_div_cancel₀ _ a0).symm⟩
    choose! b hb using this
    have w747348 : b l₀ = 1 := Subtype.ext (mul_left_cancel₀ a0 ((hb l₀ m₀).symm.trans (mul_one _).symm))
    have v1 := (hO (∑ l ∈ s, α (b l) * β (f l))).2.2 fun h => one_ne_zero (α := S) (by
      have := linearIndependent_iff'.1 (w341340 _ f hf) s (fun l => r (b l)) (by
        rw [← h, map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul, h3, h4, Algebra.smul_def]; rfl) l₀ m₀
      rwa [w747348, map_one] at this)
    refine ⟨a l₀, .inr ⟨l₀, rfl⟩, ?_, fun l m => ?_⟩
    · have e : ∑ l ∈ s, a l • j (f l) = algebraMap F L (a l₀) * φ (∑ l ∈ s, α (b l) * β (f l)) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l m => by rw [map_mul, h1, h2, Algebra.smul_def, ← mul_assoc, ← map_mul, ← hb l m]
      rw [e, map_mul, v1, mul_one]
    · rw [hb l m, map_mul, map_mul]
      exact mul_le_of_le_one_right' (up _)

end w803620.w451569
