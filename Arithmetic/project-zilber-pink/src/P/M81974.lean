import P.M49056

set_option autoImplicit false
namespace w581521.w701186
open MvPolynomial

theorem w760421 (H : w063370) : w964983.w913544 := fun κ _ m P h i j C e pr hn _ w236842 => by
  obtain ⟨Q, w097175, ev⟩ := H κ P (X j * h) h (Set.range i) pr hn fun B => ⟨|C| * |B| ^ e, fun y hy ne b => by
    rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X]
    have : ‖y ∘ i‖ ≤ |B| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => (b _ ⟨k, rfl⟩).trans (le_abs_self _)
    exact (w236842 y hy ne).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) this e) (by positivity) (abs_nonneg _))⟩
  let g : Set.range i → Fin m := fun r => r.2.choose
  have hg : ∀ r, i (g r) = r := fun r => r.2.choose_spec
  refine ⟨Q.map (rename g).toRingHom, w097175.map _, (pr.mem_or_mem (x := h) ?_).resolve_left hn⟩
  rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro y hy
  show eval y _ = 0
  rw [map_mul]
  rcases eq_or_ne (eval y h) 0 with z | ne
  · rw [z, zero_mul]
  have := ev y hy ne
  rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X] at this
  have q : (eval y).comp ((rename i : MvPolynomial (Fin m) ℂ →ₐ[ℂ] _).toRingHom.comp (rename g).toRingHom) =
      eval fun r : Set.range i => y r := ringHom_ext (fun _ => by simp) fun r => by simp [hg]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, eval_X, q, this, mul_zero]

end w581521.w701186
