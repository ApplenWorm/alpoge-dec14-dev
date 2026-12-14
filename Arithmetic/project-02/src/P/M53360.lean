import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w454657

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S}

theorem w364799 (hC : w325526) (hM : w690427 b M) {γ : S.w931005}
    (hR : ∀ f, f ∈ w143334 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.v494659 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ w143334 M γ) (hu' : u⁻¹ ∈ w143334 M γ) :
    M.v γ.1 u = 1 ∧ γ.2.v121985 (M.red γ.1 u) = 0 := by
  obtain ⟨h1, w860464⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have w573381 : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.tow398337.w978195 h1).mp w573381
  refine ⟨w573381, ?_⟩
  rw [hM.tow398337.w675989 w573381] at h2'
  have a1 := (γ.2.w428718 hr).mp w860464
  have a2 := (γ.2.w428718 (inv_ne_zero hr)).mp h2'
  rw [γ.2.w926864 hC.w633397 hr] at a2
  omega

theorem w196749 (hC : w325526) (hM : w690427 b M) {γ : S.w931005}
    (hR : ∀ f, f ∈ w143334 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.v494659 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (w107972 : (w143334 M γ).valuation q = (w143334 M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.v121985 (M.red γ.1 (q / g)) = k := by
  obtain ⟨w175621, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, w877358.v511322] at hpo
    exact zero_ne_one hpo
  have w710571 : M.v γ.1 (M.par γ) = 1 := (hM.tow398337.w978195 w175621.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at w710571
    exact zero_ne_one w710571
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ w143334 M γ := (v759039 _ hgp).mp w107972.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ w143334 M γ := by
    rw [inv_div]
    exact (v759039 _ hq).mp w107972.ge
  obtain ⟨huv, huo⟩ := w364799 hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, w710571, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.tow398337.w574632 γ.1 _ _ hpk.le huv.le, hM.tow398337.w297342 w175621.2.1,
    hC.w633397 _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.tow398337.w978195 huv.le).mp huv),
    γ.2.v182947 hC.w633397 hpr, hpo, huo]
  ring

end w454657

open w454657 in
theorem w379266 : w756211 := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ w190203 hG
  have hC := hK.w482450
  have w073579 := hLK.rings L Ω F t hB X b S M hM
  set D : v211053 Ω F := v964276 Ω q + n • X.K with hD
  have w361913 : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.v121985 (q / G β) = 2 * k := by
    intro β hβ
    have w520691 : S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P := Or.inr (by rwa [S.w460929])
    obtain ⟨w736210, w741284, -, w107972⟩ := hG β (Or.inl hβ)
    obtain ⟨w815772, w584083, -, w616323⟩ := hG (S.w224517 β) w520691
    obtain ⟨hv1, w122121⟩ := w196749 hC hM (w073579.2 β).1 w190203 w736210 w107972
    obtain ⟨w291978, w687105⟩ := w196749 hC hM (w073579.2 (S.w224517 β)).1 w190203 w815772 w616323
    have hw : G (S.w224517 β) / G β ∈ w143334 M (S.w224517 β) :=
      ((w073579.2 (S.w224517 β)).2.2.2 _ (by rw [M.w873980]; exact w741284)).1
    have hw' : (G (S.w224517 β) / G β)⁻¹ ∈ w143334 M (S.w224517 β) := by
      rw [inv_div]
      have := w584083
      rw [S.w460929] at this
      exact ((w073579.2 (S.w224517 β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := w364799 hC hM (w073579.2 (S.w224517 β)).1 (div_ne_zero w815772 w736210) hw hw'
    have e : q / G β = q / G (S.w224517 β) * (G (S.w224517 β) / G β) := by
      field_simp
    have w677075 : M.v (S.w224517 β).1 (q / G β) = 1 := by rw [e, map_mul, w291978, hwv, mul_one]
    have w721173 := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact w677075)
    rw [one_smul, w122121] at w721173
    simp only [hP hβ, ↓reduceIte] at w721173
    unfold w289150.Over at w721173 ⊢
    rw [w721173, e, hM.tow398337.w574632 _ _ _ w291978.le hwv.le,
      hC.w633397 _ _ _ _ _ ((hM.tow398337.w978195 w291978.le).mp w291978) ((hM.tow398337.w978195 hwv.le).mp hwv),
      w687105, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨w736210, -, w472461, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← w361913 β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, v432712 hC.w907986 w190203,
          y.w620740 hC.w633397 w190203 w736210, w472461 y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold w218967
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.v725453 β / 2
      = ∑ β ∈ P, M.v725453 β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.v725453 β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.v725453 β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end w439130.w893729.v024315
