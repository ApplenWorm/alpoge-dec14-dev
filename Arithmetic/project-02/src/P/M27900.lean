import P.M19701
import P.M31002

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open w999830 in
theorem w073137 : w448927 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hL hN hS hl h
  have pre := hP.model.pre
  obtain ⟨d₀, hd₀, w200059, -⟩ := h.w570199
  have w702372 : ∀ j, la j ≠ 0 := fun j h0 => by simpa [h0] using hl.size j
  have w059037 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∃ β, w588642 M P β V ∧ V.valuation (w351761 M P β) = 1 ∧
      w592866 d V = V.valuation (G β) ∧ (V = ⊤ ∨ ∃ y : w877358 Ω F, y.R = V ∧ M.sp y = β) := fun V hV => by
    obtain ⟨β, hO, hc⟩ := w499480 (X := E.X) o.k o.w265582 hB pre V hV
    refine ⟨β, ⟨hO, ?_⟩, w744213 hP hV hO, (w200059 V).trans (hd₀.size β V hO), hc⟩
    rw [← V.valuation_le_one_iff, map_div₀, w744213 hP hV hO, div_one, V.valuation_le_one_iff]
    exact w773540 hP hO _ (.inr rfl)
  have fill : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
      i.s • up F e ∈ w502884 (w648733 d) V ⊓ w502884 (w648733 d') V := fun V hV i hi e => by
    obtain ⟨β, hβ, hx, hs, -⟩ := w059037 V hV
    have a0 : G β * w351761 M P β ^ k β ≠ 0 := mul_ne_zero (hG.w083519.ne β) (pow_ne_zero _ fun h0 => by simp [h0] at hx)
    have a1 : i.s / (G β * w351761 M P β ^ k β) ∈ V := by
      rw [← v759039 V a0, map_mul, map_pow, hx, one_pow, mul_one, ← hs]
      exact Finset.le_sup (f := fun i => V.valuation i.s) hi
    convert h.fill β V hβ (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
      w738408 (hV (e j / la j)) (w807080 a0 a1 ⟨j, rfl⟩)) using 1
    ext j
    · have := (map_ne_zero (algebraMap Ω F)).2 (w702372 j)
      simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      field_simp
    · simp [up, Prod.snd_sum]
  refine ⟨⟨⟨?_, ?_⟩, fun V hV => ?_⟩, fun V hV i hi e => (fill V hV i hi e).1, fun V hV i hi e => (fill V hV i hi e).2⟩
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (h.w739279.2.ge (Set.mem_insert _ _)))
    exact ⟨i, hi, h.w739279.1 i hi ▸ one_ne_zero⟩
  · rw [eq_top_iff, h.w739279.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.smul_mem_iff _ (w702372 j)).1 (Submodule.subset_span (.inr ⟨j, ?_⟩))
    simp [← Pi.single_smul]
  obtain ⟨β, hβ, hx, hs, hc⟩ := w059037 V hV
  have w144612 := o.w016175 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at w144612
  have hl : E.l.sup V.valuation = (V.valuation (M.gen E.X β))⁻¹ ^ 3 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left w144612
  have w405861 := w039284 o.k o.w265582 hB pre hG.w083519 hG.w574403 hc
  have hsg := h.top β V hβ
  rw [map_pow, map_inv₀] at w405861
  rw [map_div₀, map_mul, map_pow, hx, one_pow, mul_one, div_eq_mul_inv] at hsg
  refine ⟨by rw [hs, w405861, hl, ← pow_mul, ← pow_mul, Nat.mul_comm],
    by rw [hsg, w405861, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm], fun i hi j => ?_⟩
  have c1 : ∀ a, V.valuation (algebraMap Ω F a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (hV a)
  have a1 := v011502 (LinearMap.proj j ∘ₗ LinearMap.fst F (Fin ρ → F) F) (V.valuation (G β)) (by
    rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩ <;> simpa [up, hx] using mul_le_of_le_one_right' (c1 _))
    (h.sec β V hβ _ (Finset.mem_image_of_mem _ hi))
  have a2 := (V.valuation_le_one_iff _).2 (w323018 o.k o.w265582 hB hP hF hc β (.inl rfl) j)
  rw [map_mul, map_div₀, hx, one_div] at a2
  rw [hs, ← sub_add_sub_cancel _ (i.g.2 * lam β j), ← mul_sub]
  refine V.valuation.map_add_le a1 ?_
  rw [map_mul]
  exact (mul_le_mul_left ((Finset.le_sup (f := fun i : w702225 Ω F ρ => V.valuation i.g.2) hi).trans_eq hsg) _).trans
    ((mul_assoc _ _ _).trans_le (mul_le_of_le_one_right' a2))

end w439130.w893729.v024315.w386538
