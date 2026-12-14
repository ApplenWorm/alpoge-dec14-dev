import P.M79571

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : v760493 F K g)

private theorem v760493.w181075 {n : ℕ} {e : Fin n → D.V}
    (he : Submodule.span F⟮D.φ.1⟯ (Set.range fun i => (e i).1) = ⊤) (s : Finset K) : ∃ q : K, D.V.valuation q = 1 ∧
      ∀ f ∈ s, q * f ∈ Submodule.span F (Set.range fun p : ℕ × Fin n => D.φ.1 ^ p.1 * (e p.2).1) := by
  classical
  set S := Submodule.span F (Set.range fun p : ℕ × Fin n => D.φ.1 ^ p.1 * (e p.2).1)
  have hS : ∀ q ∈ Algebra.adjoin F {D.φ.1}, ∀ f ∈ S, q * f ∈ S := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = D.φ.1 := hx
      refine fun f hf => (Submodule.span_le (p := S.comap (LinearMap.mulLeft F D.φ.1))).2 ?_ hf
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨(p.1 + 1, p.2), by simp [pow_succ', mul_assoc]⟩
    | algebraMap a => exact fun f hf => by rw [← Algebra.smul_def]; exact S.smul_mem a hf
    | add x y _ _ hx hy => exact fun f hf => by rw [add_mul]; exact S.add_mem (hx f hf) (hy f hf)
    | mul x y _ _ hx hy => exact fun f hf => by rw [mul_assoc]; exact hx _ (hy f hf)
  have one : ∀ f : K, ∃ q ∈ Algebra.adjoin F {D.φ.1}, D.V.valuation q = 1 ∧ q * f ∈ S := by
    intro f
    have hf : f ∈ Submodule.span F⟮D.φ.1⟯ (Set.range fun i => (e i).1) := he ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨1, one_mem _, map_one _, Submodule.subset_span ⟨(0, i), by simp⟩⟩
    | zero => exact ⟨1, one_mem _, map_one _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, vp, hx⟩ := hx
      obtain ⟨q, hq, w972854, hy⟩ := hy
      refine ⟨p * q, mul_mem hp hq, by rw [map_mul, vp, w972854, mul_one], ?_⟩
      rw [show p * q * (x + y) = q * (p * x) + p * (q * y) by ring]
      exact S.add_mem (hS _ hq _ hx) (hS _ hp _ hy)
    | smul c x _ hx =>
      obtain ⟨p, hp, vp, hx⟩ := hx
      obtain ⟨q, hq, w972854, hc⟩ := D.w625975 c.2
      have hq' : q ∈ Algebra.adjoin F {D.φ.1} :=
        Algebra.adjoin_le (R := D.O) (S := (Algebra.adjoin F {D.φ.1}).restrictScalars D.O)
          (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton F D.φ.1)) hq
      refine ⟨p * q, mul_mem hp hq', by rw [map_mul, vp, w972854, mul_one], ?_⟩
      rw [show p * q * c • x = q * c * (p * x) by rw [IntermediateField.smul_def, smul_eq_mul]; ring]
      exact hS _ hc _ hx
  choose q hq w972854 hf using one
  refine ⟨∏ f ∈ s, q f, by simp [w972854], fun f h => ?_⟩
  rw [← Finset.prod_erase_mul s q h, mul_assoc]
  exact hS _ (prod_mem fun x _ => hq x) _ (hf f)

theorem v760493.w940981 (W : Submodule F K) [FiniteDimensional F W] : ∃ (ι : Type) (_ : Fintype ι)
    (u : ι → D.V), (LinearIndependent D.κ fun i => D.ρ (u i)) ∧ W ≤ Submodule.span F (Set.range fun i => (u i).1) := by
  classical
  obtain ⟨n, e, hi, he⟩ := D.v059528
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 ‹Module.Finite F W›
  obtain ⟨q, w972854, hq⟩ := D.w181075 he s
  have q0 : q ≠ 0 := by rintro rfl; simp at w972854
  let r : D.V := ⟨q⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, w972854, inv_one])⟩
  have w575353 : D.ρ r ≠ 0 := by simp [D.w281753, r, w972854]
  have hp : LinearIndependent D.κ fun a : ℕ => AdjoinSimple.gen D.κ (D.ρ D.φ) ^ a :=
    .of_comp D.κ⟮D.ρ D.φ⟯.val.toLinearMap <| by
      simpa [Function.comp_def] using Polynomial.basisMonomials D.κ |>.linearIndependent.map'
        (Polynomial.aeval (D.ρ D.φ)).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.w152239.1))
  have hu : LinearIndependent D.κ fun p : ℕ × Fin n => D.ρ (r * (D.φ ^ p.1 * e p.2)) := by
    simpa [Function.comp_def, IntermediateField.smul_def] using (linearIndependent_smul hp hi).map'
      (LinearMap.mulLeft D.κ (D.ρ r)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ w575353))
  choose! c hc using fun f h => Finsupp.mem_span_range_iff_exists_finsupp.1 (hq f h)
  refine ⟨s.biUnion fun f => (c f).support, inferInstance, fun p => r * (D.φ ^ p.1.1 * e p.1.2),
    hu.comp _ Subtype.val_injective, Submodule.span_le.2 fun f h => ?_⟩
  rw [← inv_mul_cancel_left₀ q0 f, ← hc f h, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, Finset.mem_biUnion.2 ⟨f, h, hp⟩⟩, by simp [r]⟩)

end w439130.w705092.Field
