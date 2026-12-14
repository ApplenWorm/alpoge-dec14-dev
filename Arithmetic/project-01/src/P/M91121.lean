import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace w675311.w805095
variable {σ K L : Type} [Field K] [Field L]

theorem norm (O : ValuationSubring K) (I : Ideal (MvPolynomial σ K)) {p : MvPolynomial σ K} (m : p ∈ I) (h : p ≠ 0) :
    ∃ (a : K) (q : MvPolynomial σ O) (α : σ →₀ ℕ), p = C a * map O.subtype q ∧ (map O.subtype q).coeff α = 1 ∧ map O.subtype q ∈ I := by
  obtain ⟨α, hα, w382937⟩ := Finset.exists_max_image p.support (fun α => O.valuation (p.coeff α)) (support_nonempty.2 h)
  have a0 := mem_support_iff.1 hα
  obtain ⟨q, hq⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := C (p.coeff α)⁻¹ * p)).2 fun c hc => by
    obtain ⟨β, hβ, rfl⟩ := mem_coeffs_iff.1 hc
    refine ⟨⟨(C (p.coeff α)⁻¹ * p).coeff β, (O.valuation_le_one_iff _).1 ?_⟩, rfl⟩
    have := mem_support_iff.1 hβ
    rw [coeff_C_mul] at this ⊢
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))).2 (w382937 β (mem_support_iff.2 (right_ne_zero_of_mul this)))
  refine ⟨p.coeff α, q, α, ?_, ?_, hq ▸ I.mul_mem_left _ m⟩
  · rw [hq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ a0, C_1, one_mul]
  · rw [hq, coeff_C_mul, inv_mul_cancel₀ a0]

theorem v248192 (φ : K →+* L) (I : Ideal (MvPolynomial σ K)) {F : MvPolynomial σ L} (h : F ∈ I.map (map φ)) :
    ∃ (n : ℕ) (c : Fin n → L) (p : Fin n → MvPolynomial σ K), (∀ i, p i ∈ I) ∧ F = ∑ i, C (c i) * map φ (p i) := by
  obtain ⟨S, hS⟩ : ∃ S : Set (MvPolynomial σ L), S = map φ '' (I : Set (MvPolynomial σ K)) := ⟨_, rfl⟩
  have w349351 : ∀ n, ∀ w ∈ Submodule.span L S, X n * w ∈ Submodule.span L S := fun n w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hS.le hx
      exact Submodule.subset_span (hS.ge ⟨X n * r, I.mul_mem_left _ hr, by rw [map_mul, map_X]⟩)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul g x _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ g a
  have key : ∀ g : MvPolynomial σ L, ∀ w ∈ Submodule.span L S, g * w ∈ Submodule.span L S := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => intro w hw; rw [C_mul']; exact Submodule.smul_mem _ a hw
    | add p q a b => intro w hw; rw [add_mul]; exact add_mem (a w hw) (b w hw)
    | mul_X p n a => intro w hw; rw [mul_assoc]; exact a _ (w349351 n w hw)
  have : F ∈ Submodule.span L S := by
    induction h using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hS.ge hx)
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul g x _ a => exact key g x a
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 this
  choose p hp e using fun i => hS.le (g i).2
  exact ⟨n, c, p, hp, Finset.sum_congr rfl fun i _ => by rw [e, C_mul']⟩

theorem w884758 (φ : K →+* L) (O : ValuationSubring K) (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (MvPolynomial σ K)) (hf : ∀ x : O, (f x : L) = φ x) :
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧ (I.map (map φ)).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f) := by
  have sq : ∀ q : MvPolynomial σ O, map O'.subtype (map f q) = map φ (map O.subtype q) := fun q => by
    rw [map_map, map_map, show O'.subtype.comp f = φ.comp O.subtype from RingHom.ext hf]
  refine ⟨le_antisymm Ideal.map_comap_le fun p m => ?_, le_antisymm (fun F m => ?_) (Ideal.map_le_iff_le_comap.2 fun q m => ?_)⟩
  · by_cases h : p = 0
    · exact h ▸ zero_mem _
    obtain ⟨a, q, -, e, -, w246276⟩ := norm O I m h
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ w246276)
  · obtain ⟨n, c, p, hp, e⟩ := v248192 φ I (Ideal.mem_comap.1 m)
    clear m
    induction n generalizing F with
    | zero => rw [map_injective _ Subtype.val_injective (e.trans (map_zero _).symm)]; exact zero_mem _
    | succ n ih =>
      rw [Fin.sum_univ_succ] at e
      by_cases h : p 0 = 0
      · exact ih F (fun i => c i.succ) (fun i => p i.succ) (fun i => hp _) (by rwa [h, map_zero, mul_zero, zero_add] at e)
      obtain ⟨a, q, α, e0, one, w246276⟩ := norm O I (hp 0) h
      have e1 : map O'.subtype F = C (c 0 * φ a + ∑ i : Fin n, c i.succ * φ ((p i.succ).coeff α)) * map φ (map O.subtype q) +
          ∑ i : Fin n, C (c i.succ) * map φ (p i.succ - C ((p i.succ).coeff α) * map O.subtype q) := by
        rw [e, e0]
        simp only [map_add, map_mul, map_sub, map_C, map_sum, add_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
        abel
      generalize c 0 * φ a + ∑ i : Fin n, c i.succ * φ ((p i.succ).coeff α) = t at e1
      have e2 : O'.subtype (F.coeff α) = t := by
        have := congrArg (lcoeff L α) e1
        simp only [map_add, map_sum, map_mul, map_sub, map_C, mul_sub, lcoeff_apply, coeff_C_mul, coeff_map φ, one, map_one, mul_one, sub_self,
          Finset.sum_const_zero, add_zero] at this
        rwa [coeff_map] at this
      rw [← sub_add_cancel F (C (F.coeff α) * map f q)]
      refine add_mem (ih _ (fun i => c i.succ) (fun i => p i.succ - C ((p i.succ).coeff α) * map O.subtype q)
        (fun i => sub_mem (hp _) (I.mul_mem_left _ w246276)) ?_) (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ w246276))
      rw [map_sub, map_mul, map_C, e2, sq]
      exact sub_eq_of_eq_add' e1
  · rw [Ideal.mem_comap, Ideal.mem_comap, sq]
    exact Ideal.mem_map_of_mem _ m

end w675311.w805095
