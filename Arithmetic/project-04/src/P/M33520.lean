module
public import P.M30986
public import P.M36766
public import P.M64748
public import P.M62909
public import P.M41771
public import P.M19565
public import P.M24830
public import P.M51556

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem w878307 : w129082 := by
  intro w703352 w170526 w039027 w732115 B hB F _ _ W p hΔ w624850 hp w729210 w682118 w790301 w619423
  have : Fact p.Prime := ⟨hp⟩
  have w095346 := w842179 hΔ w624850
  have hj₁ := w718211 hΔ w624850
  have w335354 := w288668 w095346 hj₁
  obtain ⟨w951878, w654133, -⟩ := w703352 (w811353 W) (w179990 W) p w335354 (by omega)
  obtain ⟨w638097, w706962, ρ, hrel, w997474⟩ :=
    w324222 w170526 w335354 hΔ (w026929 w095346 hj₁) w095346 hj₁ w654133
  have w345919 : finrank (w811353 W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (w811353 W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨w811353 W, inferInstance, inferInstance, w179990 W, w263519 W, w335354,
    w069008 w335354 hΔ (w026929 w095346 hj₁) w624850, w977561 w095346 hj₁, ?_⟩
  have hG : ((w951080 w654133).comp ρ).range ≤ (w951080 w654133).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases w292014 w039027 w732115 w729210 (w951080 w654133).range with w862524 | ⟨J, w988621, w513829, w605446⟩ | ⟨H, v, w573381, hHG, w878389⟩
  · refine absurd (w576990 w706962 (w541348 w039027 w729210 fun g => ?_)) w619423
    have w731712 : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (w951080 w654133).range := by
      rintro _ ⟨g, rfl⟩
      exact w862524 g
    have hlt : ((w951080 w654133).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right w731712 Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := w462084 w039027 w729210 _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases w997474 σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact w061320 w654133 w988621 w513829 w605446
  · exfalso
    have w520568 : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases w355711.mp hg with hg | hg
      · exact w878389 g hg
      · obtain ⟨c, hc⟩ := w878389 _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((w951080 w654133).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (w951080 w706962) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, w355711]
      rcases w997474 σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (w951080 w706962)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (w951080 w706962)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := w500143 hB hΔ w624850 w706962 _ w573381 w520568 hm
    omega

end w387988.v622112
