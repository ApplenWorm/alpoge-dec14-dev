import P.M36664
import P.M59825

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

theorem v760493.w823313 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
    (D : v760493 F K g) {j : K →ₐ[F] F⸨X⸩} (ht : ∃ t, (j t).order = 1) : D.v219161 j ∨ D.swap.v219161 j := by
  have hi := w205033 j D.φ.1
  have h0 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.w791612
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ho | ho | ho := lt_trichotomy (j D.φ.1).order 0
  · refine ⟨ht, (show 0 ≤ (j D.φ.1⁻¹).order by omega), ?_⟩
    change (j D.φ.1⁻¹).coeff 0 ∈ D.O
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
    exact zero_mem _
  · have ho' : 0 ≤ (j D.φ.1⁻¹).order := by omega
    have e := map_mul (w784631 j) ⟨_, w116776.2 ho'⟩ ⟨_, w116776.2 ho.ge⟩
    rw [show (⟨_, w116776.2 ho'⟩ * ⟨_,      w116776.2 ho.ge⟩ : w109672 j) = 1 from
      Subtype.ext (inv_mul_cancel₀ h0), map_one, w805219, w805219] at e
    refine ⟨ht, ho', ((D.mem _).1).2 ?_⟩
    change D.w ((j D.φ.1⁻¹).coeff 0) ≤ 1
    rw [eq_inv_of_mul_eq_one_left e.symm, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 fun hw => h ⟨ht, ho.ge, ((D.mem _).1).2 hw⟩).le
  · exact (h ⟨ht, ho.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order ho]; exact zero_mem _⟩).elim

theorem w184939 : w295305 := by
  intro c w658876 w386139 model F K _ _ _ _ g j hg hK ht
  obtain ⟨h1, h2, -⟩ := w658876 F K g j hK ht
  obtain ⟨C, hC, -, e⟩ := (c.w930249.w811665 F g _).1 h1.1 h1.2
  refine ⟨h1, ⟨C, hC, w386139 F g C hC (e ▸ h2), e⟩, fun w ⟨V, κ, L, _, _, _, ρ, φ, hV, ho, hc, hL, hφ⟩ => ?_⟩
  let O : Subring F :=
    { carrier := {a | w a ≤ 1}
      mul_mem' := fun ha hb => (map_mul w _ _).trans_le ((mul_le_of_le_one_left (apply_nonneg _ _) ha).trans hb)
      one_mem' := (map_one w).le
      add_mem' := fun ha hb => (w.add_le _ _).trans (max_le ha hb)
      zero_mem' := (map_zero w).trans_le zero_le_one
      neg_mem' := fun ha => (map_neg_eq_map w _).trans_le ha }
  let D : v760493 F K g := ⟨w, O, V, κ, L, ρ, φ, fun a => ⟨Iff.rfl, hV a⟩, ho, hc, ⟨hK, hL⟩, hφ⟩
  obtain h | h := D.w823313 ht <;> obtain ⟨C, μ, Φ, H⟩ := model F K g _ j hg h <;>
    exact ⟨O, C, μ, Φ, fun _ => Iff.rfl, H⟩

end w439130.w705092.Field
