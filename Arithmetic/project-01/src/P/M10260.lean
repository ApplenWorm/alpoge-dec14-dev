import P.M18148
set_option autoImplicit false

namespace w675311
open MvPolynomial

theorem w898110 : v119115 → w062003 := by
  intro o k E _ _ _ _ p τ δ T hb hT
  refine ⟨?_, fun m y A h => ?_⟩
  · obtain ⟨A, ⟨S, hS⟩, fr, sub, δ', hδ⟩ := o.w050415 k E (Fin p) (T ∪ Set.range τ) δ hb.fg (hT.union (Set.finite_range τ))
    obtain ⟨m, y, -, hy⟩ := (S.finite_toSet.union (hT.union (Set.finite_range τ))).fin_param
    refine ⟨m, y, A, ⟨?_, fr, ?_, fun a x u => ?_⟩, ?_⟩
    · rw [hy]
      exact le_antisymm (hS.ge.trans (Algebra.adjoin_mono Set.subset_union_left))
        (Algebra.adjoin_le (Set.union_subset (fun x u => hS.le (Algebra.subset_adjoin u)) sub))
    · rw [hy]
      exact fun x u => .inr (.inr u)
    · have := (δ' a ⟨x, u⟩).2
      rwa [hδ] at this
    · rw [hy]
      exact fun x u => .inr (.inl u)
  have _i := h.w348245
  obtain ⟨b, hb'⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) hT.toFinset
  have w277002 : ((b : A) : E) ≠ 0 := fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)
  obtain ⟨u, hu, r, w575353, e⟩ := (hb.basis.isAlgebraic.1 ((b : A) : E)).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero w277002)
  have le : Algebra.adjoin k (Set.range τ) ≤ A := h.gen ▸ Algebra.adjoin_mono h.mem
  have w871664 : u ∈ A := Algebra.adjoin_induction (p := fun x _ => x ∈ A) (fun x q => by rw [Set.mem_singleton_iff.1 q]; exact (b : A).2) (fun c => le c.2) (fun _ _ _ _ => A.add_mem) (fun _ _ _ _ => A.mul_mem) hu
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : MvPolynomial (Fin p) k, aeval τ Δ = (r : E) := (Algebra.adjoin_range_eq_range_aeval k τ).le r.2
  have r1 : (r : E) ≠ 0 := fun z => w575353 (Subtype.ext z)
  obtain ⟨A', hA⟩ : ∃ A', A' = Algebra.adjoin k (Set.range (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E)) := ⟨_, rfl⟩
  have w582664 : Set.range y ⊆ Set.range (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) := Set.range_subset_iff.2 fun i => ⟨i.succ, rfl⟩
  have w079641 : A ≤ A' := by rw [hA, h.gen]; exact Algebra.adjoin_mono w582664
  have w136914 : (aeval τ Δ)⁻¹ ∈ A' := hA.ge (Algebra.subset_adjoin ⟨0, rfl⟩)
  refine ⟨Δ, A', fun z => r1 (by rw [← hΔ, z, map_zero]), ⟨hA, IsFractionRing.of_field _ _ fun z => ?_, h.mem.trans w582664, fun a x q => ?_⟩, fun t q => ?_⟩
  · obtain ⟨x, w, -, q⟩ := IsFractionRing.div_surjective A z
    exact ⟨⟨x, w079641 x.2⟩, ⟨w, w079641 w.2⟩, q.symm⟩
  · refine Algebra.adjoin_induction (p := fun x _ => δ a x ∈ A') ?_ (fun c => ?_) (fun x w _ _ p q => ?_) (fun x w p q p' q' => ?_) (hA.le q)
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => w079641 (h.keep a _ (h.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)))) i
      show δ a (aeval τ Δ)⁻¹ ∈ A'
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact A'.mul_mem (A'.neg_mem (A'.pow_mem w136914 2)) (w079641 (h.keep a _ (hΔ ▸ le r.2)))
    · rw [Derivation.map_algebraMap]
      exact A'.zero_mem
    · rw [map_add]
      exact A'.add_mem p q
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact A'.add_mem (A'.mul_mem (hA.ge p) q') (A'.mul_mem (hA.ge q) p')
  · obtain ⟨c, hc⟩ := hb' t (hT.mem_toFinset.2 q)
    have : t = (aeval τ Δ)⁻¹ * (u * (c : E)) := by
      rw [show (c : E) = ((b : A) : E) * t from hc, ← mul_assoc u, mul_comm u, e, hΔ]
      exact (inv_mul_cancel_left₀ r1 t).symm
    rw [this]
    exact A'.mul_mem w136914 (w079641 (A.mul_mem w871664 c.2))

end w675311
