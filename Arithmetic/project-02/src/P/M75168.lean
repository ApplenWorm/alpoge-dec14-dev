import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

private theorem w397628 {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : w523920 m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : w371391 m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem w208290 {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, w523920 (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, w371391 j (ι y)} \ {j : ℕ | ∃ y ∈ N, w371391 j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, w371391 j (ι y)} \ {j : ℕ | ∃ y ∈ N, w371391 j (ι y)}
  choose v w573381 using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra w713276
    push Not at w713276
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := w713276; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, w397628 ι ?_ ?_⟩
    · rw [hι]
      exact w597211 (fun j _ => w573381 j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, w120104 Subtype.val_injective.injOn (fun j _ => w573381 j) hi htop]
  have w217862 : ∀ (m : ℕ) y, w523920 (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : w523920 m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.v771214 hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, w371391 m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, w371391 m (ι z)
        · obtain ⟨z, w830813, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 w830813]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, w397628 ι hy hc⟩, hm⟩, w573381 _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.w283871 hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := w529827 (ι y)
  exact w217862 (m + 1) y (by simpa using hm)

end w439130.w705092.w742786
