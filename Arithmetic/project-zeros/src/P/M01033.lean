module
public import P.M91130
public import P.M34069
public import P.M00916
public import P.M23067
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

theorem w182388 {ce c c' : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hS : w665743.w864537 ce c B x sc h)
    (hx : 0 ≤ x) (w857782 : 1 ≤ sc.T) (hc : c' ≤ c) : w665743.w864537 ce c' B x sc h := by
  have w236722 : 1 ≤ sc.T ^ c := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := w236722.trans hS.w712866
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w417284 : 1 ≤ sc.G := (one_le_pow₀ w646872).trans hS.w919198
  have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  refine { hS with w487912 := ?_, w712866 := ?_, w406919 := ?_, w659948 := ?_, thin := ?_, w919198 := ?_, w445622 := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans w857782
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.w487912
  · exact (pow_le_pow_right₀ w857782 hc).trans hS.w712866
  · exact (pow_le_pow_right₀ w646872 hc).trans hS.w406919
  · exact (pow_le_pow_right₀ w646872 hc).trans hS.w659948
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos w404670 c') (pow_le_pow_right₀ w857782 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ w646872 hc).trans hS.w919198
  · exact (pow_le_pow_right₀ w417284 hc).trans hS.w445622

theorem w437033.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : w816080} {h η ε Θ : ℝ} {m κ kl w202795 N R : ℕ}
    (hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    w437033 ce C' c' B x sc h η ε Θ m κ kl w202795 N R := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w857782 : 1 ≤ sc.T := (one_le_pow₀ w650868).trans hS.w817031
  have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  obtain ⟨w247127, w187560, w850106, w392929, w705478, w231367, w372568, w078352⟩ := hS.wide
  have w195375 : 1 ≤ (w539914 h η hS.hh hS.hη hS.w018422 kl w202795).β := (one_le_pow₀ w857782).trans w850106
  have w813904 : 1 ≤ (w539914 h η hS.hh hS.hη hS.w018422 kl w202795).β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have hκ : 1 ≤ κ := by
    rw [hS.w219194]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have w491196 : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      w370779 := w182388 hS.w370779 hx w857782 hc
      wide := ?_
      w720465 := ?_
      w817031 := ?_
      w589959 := ?_
      w265841 := ?_
      w492416 := ?_ }
  · refine ⟨w247127, w187560, (pow_le_pow_right₀ w857782 hc).trans w850106, (pow_le_pow_right₀ w813904 hc).trans w392929,
      (pow_le_pow_right₀ w813904 hc).trans w705478, w231367, ?_, w078352⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos w404670 c') (pow_le_pow_right₀ w857782 hc)
    intro P hP
    obtain ⟨h1, h2⟩ := w372568 P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ w813904 hc).trans hS.w720465
  · exact (pow_le_pow_right₀ w650868 hc).trans hS.w817031
  · exact w491196.trans hS.w589959
  · refine le_trans ?_ hS.w265841
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ w428159 hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    gcongr
  · refine le_trans ?_ hS.w492416
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w650868 hC) (NNReal.coe_nonneg _)

variable {w : w883580.w178017}

theorem w737879.mono {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' w584004 Λ' e' : ℝ}
    (I : w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ w584004)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : w737879 w sc h η β r Φ q q₁ w914655 k₀ D' R' o' ν' lo' U' δ' w584004 S Λ' e', I'.y = I.y := by
  refine
    ⟨{ w575426 := I.w575426
       w153901 := I.w153901
       w695988 := I.w695988
       w596659 := I.w596659
       y := I.y
       rat := v477383.w975957 I.rat hR hD ho
       w847700 := I.w847700.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => v477383.w879698 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := v477383.w132258 I.mod hΛ he
       w639505 := I.w639505 }, rfl⟩
  intro Q _ hQ w463900 J
  exact v477383.w879698 (I.abv Q hQ (fun α => ⟨hlo.trans (w463900 α).1, (w463900 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end w920300.Base
