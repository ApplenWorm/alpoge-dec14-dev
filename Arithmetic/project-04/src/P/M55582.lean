import P.M53535
import P.M69745

namespace w439130.w705092.Cone
open w439130.V w439130.V.w618655 w374723 w439130.w056610.w637777
open w439130.v875870.w604267.w713173 (w794293 w872400)

theorem w501304 : w182204 := by
  intro present dual ext pole G G' hL w727006 w810432 alg model s n m N r X e t hs he ht hm f hfe w463900 O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, w887369⟩ := present.v343273 X hs
  have h₁ : s ≤ G (G s) := hG.w016201 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := w693919 hG s
  obtain ⟨hP, hD⟩ := w523590.w593344 h₀ hx top hT (s := G (G s)) ⟨w887369.1.trans h₂, fun b => w968506 h₂ (w887369.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => w968506 (hL.le (i := 2) h₂ (by norm_num)) (w887369.2 _)⟩, by simp [w523590.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have w429416 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : w198150 := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := w115301 dual ext pole hG w727006 w810432 alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ w968506 (hG.v269580 _).le (w794293 w727006 E (he.2 i))) (inv_ne_zero w429416) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ w872400 hG w727006 E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [w523590.w281520, w523590.Le] using
        w463900 O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ w968506 h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => w968506 (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [w523590.w281520, w523590.Le] using hle⟩

end w439130.w705092.Cone
