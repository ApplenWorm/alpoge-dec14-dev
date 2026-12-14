import P.M41973
import P.M86485

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208
open w738162 (w060579)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem v011826 (c : v174840) (h : w060579 g A) (hn : IsIntegrallyClosed A) : IsDedekindDomain A := by
  obtain ⟨C, hC, -, e⟩ := (c.w930249.w811665 k g A).1 h.1 h.2
  have : IsNoetherianRing A := isNoetherianRing_of_fg (e ▸ (c.w930249.w814691 k g C hC).2.2.2.1 ▸
    Subalgebra.fg_def.2 ⟨_, (Set.finite_Iic _).image _, rfl⟩)
  have : Ring.DimensionLEOne A := ⟨fun {p} h0 _ => by
    have := @Algebra.IsIntegral.of_finite k _ _ _ _ (w312253 c h h0)
    exact Ideal.Quotient.maximal_of_isField p (isField_of_isIntegral_of_isField' (Field.toIsField k))⟩
  exact {}

theorem w401615 [IsDedekindDomain A] (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (hι : Function.Injective ι)
    (p : Ideal A) [p.IsPrime] : ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ ∃ x ∉ p, ∃ z, y * ι x = ι z := by
  have hp := ‹p.IsPrime›
  have h1 := (Ideal.ne_top_iff_one p).1 hp.ne_top
  refine ⟨{ carrier := {y | ∃ x ∉ p, ∃ z, y * ι x = ι z}
            one_mem' := ⟨1, h1, 1, one_mul _⟩
            zero_mem' := ⟨1, h1, 0, by simp⟩
            mul_mem' := fun ⟨x, hx, z, e⟩ ⟨x', hx', z', e'⟩ => ⟨x * x', hp.mul_notMem hx hx', z * z', by
              rw [map_mul, map_mul, ← e, ← e']; ring⟩
            add_mem' := fun ⟨x, hx, z, e⟩ ⟨x', hx', z', e'⟩ => ⟨x * x', hp.mul_notMem hx hx', z * x' + z' * x, by
              simp only [map_mul, map_add, ← e, ← e']; ring⟩
            neg_mem' := fun ⟨x, hx, z, e⟩ => ⟨x, hx, -z, by rw [map_neg, ← e, neg_mul]⟩
            mem_or_inv_mem' := fun y => ?_ }, fun _ => Iff.rfl⟩
  obtain ⟨a, b, hb, e⟩ := hK y
  obtain ⟨u, ⟨s, hs⟩, w, hw⟩ := w482382 a b
  have w277002 := (map_ne_zero_iff ι hι).2 hb
  replace hs := congrArg ι hs
  replace hw := congrArg ι hw
  rw [map_mul, map_mul, ← e] at hs hw
  by_cases hu : u ∈ p
  · rcases eq_or_ne y 0 with rfl | w253539
    · exact .inl ⟨1, h1, 0, by simp⟩
    exact .inr ⟨1 - u, fun h => h1 (by simpa using add_mem h hu), w, (inv_mul_eq_iff_eq_mul₀ w253539).2
      (mul_left_cancel₀ w277002 (by linear_combination hw))⟩
  · exact .inl ⟨u, hu, s, mul_left_cancel₀ w277002 (by linear_combination hs)⟩

theorem w935789 {I : Ideal A} {y : K}
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ x ∉ p, ∃ z ∈ I, y * ι x = ι z) : ∃ z ∈ I, ι z = y := by
  let J : Ideal A :=
    { carrier := {x | ∃ z ∈ I, y * ι x = ι z}
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      add_mem' := fun ⟨z, hz, e⟩ ⟨z', hz', e'⟩ => ⟨z + z', add_mem hz hz', by rw [map_add, map_add, mul_add, e, e']⟩
      smul_mem' := fun r _ ⟨z, hz, e⟩ => ⟨r * z, I.mul_mem_left r hz, by
        rw [smul_eq_mul, map_mul, map_mul, ← e, mul_left_comm]⟩ }
  obtain ⟨z, hz, e⟩ : 1 ∈ J := (Ideal.eq_top_iff_one J).1 (by
    by_contra w513829
    obtain ⟨p, hp, le⟩ := J.exists_le_maximal w513829
    obtain ⟨x, hx, hx'⟩ := h p hp
    exact hx (le hx'))
  exact ⟨z, hz, by rw [← e, map_one, mul_one]⟩

end w439130.w705092.Field.w084354
