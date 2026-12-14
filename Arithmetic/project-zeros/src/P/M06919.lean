module

public import P.M83083
public import P.M58109
public import P.M89834
public import P.M50145

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w446778 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 F.w391006) + E.S.b (w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) := by
  intro k
  obtain ⟨w076561, cs, hs⟩ := w920300.w541013.w765239 (L := L) 6 k
  obtain ⟨w244205, co, ho⟩ := w986353.w416981 (L := L) (w076561 + 1)
  obtain ⟨cn, hn⟩ := w986353.w750220 (L := L)
  refine ⟨w244205, max (max cs co) (max cn (w076561 + 4)), fun E hE F hR => ?_⟩
  have w845739 : E.v364617 cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w897846 : E.v364617 co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w052936 : E.v364617 cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : w076561 + 4 ≤ max (max cs co) (max cn (w076561 + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨w536209, w109975, w108657, hVn, hd, hip⟩ := hn E w052936 F
  have w574403 := ho E w897846 F hR
  have w512847 := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : 1 ≤ E.Z := by linarith
  have hcR : w076561 + 4 ≤ E.w229224 := hc.trans hE.1
  have hZT : E.Z ^ (w076561 + 4) ≤ E.sc.T := (pow_le_pow_right₀ w081952 hc).trans hE.2.1
  have w857782 : 1 ≤ E.sc.T := (one_le_pow₀ w081952).trans hZT
  have w404670 : 0 < E.sc.T := by linarith
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w814361 : 0 < E.g.β := lt_of_lt_of_le (pow_pos w404670 _) w874779
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (w076561 + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg w404670.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos w404670 3) (pow_le_pow_right₀ w857782 (by omega)))
            (pow_nonneg w404670.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (w076561 + 4))⁻¹ := inv_anti₀ (pow_pos w019127 _) hZT
      _ ≤ (E.Z ^ (w076561 + 1))⁻¹ := inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 (by omega))
  have hε : w530770 (E.S.v040221 F.B) (E.S.v040221 (w851296 E.w.W F.X.V)) - w530770 F.B (w851296 E.w.W F.X.V) ≤ (E.Z ^ w076561)⁻¹ := by
    have h2 : 2 * (E.Z ^ (w076561 + 1))⁻¹ ≤ (E.Z ^ w076561)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one w019127]; linarith
      calc (E.Z ^ w076561)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ w076561)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg w019127.le _))
        _ = (E.Z ^ w076561)⁻¹ := mul_one _
    linarith
  have hvol : E.S.w907786 (E.S.v885041 F.w391006) = 0 := (E.S.v485645.w453492 F.w391006 F.w391006).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)
  have hdist : dist (E.S.v885041 F.w391006) v887503.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.v885041 F.w391006) v887503.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg w814361.le (pow_nonneg w019127.le _)) w081952
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have w515378 : w225675 F.B ≤ E.Z ^ 6 := w109975.trans (le_self_pow₀ w081952 (by norm_num))
  have w671357 : w225675 (w851296 E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ w081952 (by norm_num))
  exact hs E w845739 F.B (w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) w536209 w108657 w515378 w671357 hε hvol hdist

end w920300.w541013.w595988

end
