module
public import P.M61247
public import P.M58944
public import P.M79592
public import P.M98598

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private theorem w077089 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem w623791 (hU : w778656)
    (hF : w513139) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : w266749 (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := w251174 hF hL ht
  have hmul : w778996 (W.map σ) L ((n : ℂ) * t) = n • w778996 (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (w691310 hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (w827381 hF hL _).2 hnt
  have hx := (w216671 hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = w204964 (W.map σ) L t + σ W.b₂ / 12 := by
    rw [w204964, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (w077089 σ _) (ofNat_mem _ 12))

theorem w729591 (hU : w778656) (hF : w513139) :
    w915638 := by
  intro F _ _ W₁ W₂ σ α hΔ₁ w214667 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := w577245 L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := w444162 hle
  obtain ⟨n, hn, w607361⟩ := w633071 hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    w623791 hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (w607361 t (hs.2.1 t ht).1)
  have w866413 : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (w077089 σ _) (ofNat_mem _ 12)
  have w679086 : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (w077089 σ _) (ofNat_mem _ 216)
  have w511067 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (w077089 σ _) (ofNat_mem _ 12)
  have w177466 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (w077089 σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, w110336 hs]
    exact add_mem w866413 (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) w866413))
  have w911673 : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, w143140 hs]
    exact add_mem w679086 (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) w866413) (hP t ht))) (mul_mem (ofNat_mem _ 14) w679086))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply w214667
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have w857313 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, w857313, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem w911673 w177466
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 w511067

end w387988
