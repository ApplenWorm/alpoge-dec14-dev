module
public import P.M87540
public import P.M01265
public import P.M12049
public import P.M59124
public import P.M30734
public import P.M34458
public import P.M28274
public import P.M98724
public import P.M15895
public import P.M37202
public import P.M02191

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w088508
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w150658

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w770282 {Γ Δ : Type} {B : w036615} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : B.w490609 Z) (h' : w704569 Z' Z) :
    B.w490609 Z' :=
  ⟨h.1.w966344 h', fun a b hab => h' a b (h.2 hab)⟩

theorem w745064 {Γ Δ : Type} (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 (v908891 Z' Z) (v908891 Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [v908891, h1, h2]

theorem w138082 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.w668408 N), (∀ α, K.v886155 (N α)) →
    ∀ w046264 : ∀ α, w131897 → w778835 w.D (N α), w369767 (fun o α => w046264 α o) → ∀ α : κ,
      w604244 1 (w564402 g (K.iA α) (w998438 p)) - sc.T ^ (-4 : ℤ) ≤
        w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w851296 (w.A.res p.1.P) (w487558 p (w046264 α))) := by
  obtain ⟨c₀, hc₀⟩ := w994063 hH
  refine ⟨max c₀ 1, fun c hc cF w sc g w465045 σ p κ _ _ K N _ hN w910240 w046264 hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.tov166225.w175832
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := w984843.w094482 K (le_trans (le_max_right _ _) hc) (w910240 α)
    (by linarith [sc.w722368.1])
  obtain ⟨w815779, hOu, w138616⟩ := w250976.mp (w984843.w263571 α hL)
  obtain ⟨m, R, w286941, w120792, w441061, hm⟩ := w665376 K hΓ (w910240 α) w815779
  have w769764 : w704569 (v908891 (w487558 p (w046264 α)) R) (w046264 α) := fun a b h => by
    have h' : Setoid.ker (w046264 α) a b := h
    rw [← w441061] at h'
    exact h'
  have w669738 : w704569 (w487558 p (w046264 α)) (w046264 α) := fun a b h => congrArg Prod.fst (w769764 a b h)
  have w365658 : w704569 R (w046264 α) := fun a b h => congrArg Prod.snd (w769764 a b h)
  have w445687 : Indep (v908891 (w487558 p (w046264 α)) R) (fun o (β : {β // β ≠ α}) => w046264 β o) :=
    w138616.mono w769764 (fun _ _ h => h)
  have h2 := (Indep.v084743 (w445687.symm.mono (fun _ _ h => h) (w745064 _ _)) w120792.symm).1
  have w565702 : Indep (w487558 p (w046264 α)) (fun o => (R o, fun β : {β // β ≠ α} => w046264 β o)) :=
    h2.symm.mono (fun _ _ h => h) (w745064 _ _)
  obtain ⟨L₀, w537266, w146866, w119644, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g w465045 σ p κ K α N hN w910240 w046264 hL R w286941.1 w565702
  have w298347 : Indep R (fun o (β : {β // β ≠ α}) => w046264 β o) := w138616.mono w365658 (fun _ _ h => h)
  have w043364 := (Indep.v084743 w119644 w298347).2
  obtain ⟨w459012, w655232, w075874⟩ := w369767.w503276 w286941 w043364
  have w923764 : Indep L₀ (fun o (β : {β // β ≠ α}) => w046264 β o) :=
    w119644.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : w369767 (fun o β => Function.update w046264 α L₀ β o) :=
    w984843.w571633 w046264 α (w250976.mpr ⟨w537266, hOu, w923764⟩)
  have w325487 : w459012.w490609 (fun o β => Function.update w046264 α L₀ β o) := w770282 w075874 (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), w046264 β a = w046264 β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨w676876, w808304⟩ := w766885 K N hN (Function.update w046264 α L₀) hU' w459012 w325487
  obtain ⟨w384032, w334197, w112499⟩ := w369767.w503276 w815779 w138616
  have w839498 := w587666 K N hN w046264 hL α w384032 w334197 w112499
  have w733085 : w459012.top w.W = w851296 w.W R := by unfold w036615.top w851296; rw [w655232]
  have w262778 : w384032.top w.W = w851296 w.W (w046264 α) := by unfold w036615.top w851296; rw [w334197]
  have w061459 : Loc (w487558 p (w046264 α)) := w815779.1.w966344 w669738
  have w219675 : w851296 w.W (w046264 α) = w851296 w.W (w487558 p (w046264 α)) ⊞₂ w459012.top w.W := by
    rw [w733085, ← (w878789 (W := w.W) w120792).1]
    unfold w851296
    rw [w441061]
  have w076856 : w704569 (w487558 p (w046264 α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => w046264 β o)) := by
    rw [← w146866]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [w487558, w178017.w623945, h1]
  have w244830 : w459012.w490609 (w487558 p (w046264 α)) := w770282 w075874 w076856
  have w029414 : w560912.w746031 (w459012.top w.W) (w459012.v480196 w.W) (w851296 w.W (w487558 p (w046264 α))) :=
    (w708877 w.tov166225 w459012 (w950391.w252960 (w690848 w061459)) (v050344.v187697 (w866599 w061459) w244830)).1
  have w942730 : w560912.w746031 (w459012.top w.W) (w459012.v480196 w.W) (w459012.top w.W) := by
    have hon := w352282.w576648 (W := w.W) w655232 (w866599 w286941.1)
    rw [← w733085] at hon
    exact w392941 w.tov166225 w459012 hon
  have w012985 : w560912.w746031 (w459012.top w.W) (w459012.v480196 w.W) (w851296 w.W (w046264 α)) := by
    rw [w219675]
    exact w342815 w.tov166225 w459012 w029414 w942730
  have w339905 := w979953 w.tov166225 w459012
  have w651705 : w851296 w.W (w046264 α) ⊞₂ w459012.v480196 w.W = w851296 w.W (w487558 p (w046264 α)) := by
    rw [w219675]
    exact w339905.w527326 w029414
  have hrR : w560912.w880964 (w.w420401 p (w459012.v480196 w.W)) (w.w420401 p (w459012.top w.W)) := by
    have h := w122012 w.tov166225 p w459012 1
    simp only [one_smul] at h
    exact h.symm
  have w394905 : w950391 w.tov166225 (w459012.v480196 w.W) := w242078 w459012
  have w061063 : w950391 w.tov166225 (w459012.top w.W) := by rw [w733085]; exact w690848 w286941.1
  have w927702 : w459012.v480196 w.W ⊞₂ w459012.top w.W = 0 := w352282.v431133 w459012
  obtain ⟨-, -, w773217⟩ := w965826 w.tov166225 p w394905 w061063 w339905.symm w927702 w012985.symm hrR
  have w977800 : w851296 (w.A.res p.1.P) (w487558 p (w046264 α)) =
      w.w420401 p (w851296 w.W (w046264 α)) ⊞₂ w.w420401 p (w459012.v480196 w.W) := by
    rw [← w405871 w.tov166225 p w061459, ← w651705, w773217]
  have w766647 : w384032.top w.W ⊞₂ w384032.v480196 w.W = 0 := by rw [w661912]; exact w352282.v431133 w384032
  have w200915 : w950391 w.tov166225 (w384032.top w.W) := by rw [w262778]; exact w690848 w815779.1
  have w975158 : w560912.w880964 (w.w420401 p (w384032.top w.W)) (w.w420401 p (w384032.v480196 w.W)) := by
    have h := w122012 w.tov166225 p w384032 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, w278946, -⟩ := w965826 w.tov166225 p w200915 (w242078 w384032) (w979953 w.tov166225 w384032) w766647 w839498 w975158
  have w857782 : w604244 1 (w564402 g (K.iA α) (w998438 p)) - (sc.T ^ 5)⁻¹ ≤
      w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w.w420401 p (w851296 w.W (w046264 α))) := by
    rw [← w262778, w278946, w262778]
    exact w982733 K N hN w046264 hL α
  obtain ⟨-, w772130, -⟩ := w965826 w.tov166225 p w394905 w061063 w339905.symm w927702 w676876.symm hrR
  have w515321 : w530770 (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α L₀))) (w.w420401 p (w459012.v480196 w.W)) = 0 := by
    rw [w772130, w044525]
    exact w808304
  have w879478 : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.w509209 (le_self_pow₀ (by linarith [K.w509209]) (by norm_num))
  have w533739 : w465045 ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.w509209]) (by norm_num)
  have w496657 : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ w465045 := (w910240 α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have w254702 : w225675 (w.w420401 p (w459012.v480196 w.W)) ≤ sc.T := by
    rw [w516407 w.tov166225 p w459012, (w098175 (w036615.w224517 (W := w.A.res p.1.P) w459012)).1]
    have htop : w459012.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) R := by unfold w036615.top w851296; rw [w655232]
    have hsq : w225675 (w459012.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, w761826 w286941.1, w286941.H, Fintype.card_fin]
      exact w496657
    have h0 := w603083 (w459012.top (w.A.res p.1.P))
    nlinarith
  have hlip := w000746 (w.w420401 p (w459012.v480196 w.W)) (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α L₀)))
    (w.w420401 p (K.U.w978769 N hN w046264))
  rw [w044525 (w.w420401 p (w459012.v480196 w.W)) (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α L₀))), w515321] at hlip
  have w728137 : w225675 (w.w420401 p (w459012.v480196 w.W)) *
      dist (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α L₀))) (w.w420401 p (K.U.w978769 N hN w046264)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul w254702 hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w.w420401 p (w459012.v480196 w.W)) := by
    rw [w044525]
    linarith
  have w735590 : 0 < sc.T := by linarith
  have w574720 : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have w513169 : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have w574061 : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have w033666 : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [w574061, w033666]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [w977800]
  calc w604244 1 (w564402 g (K.iA α) (w998438 p)) - sc.T ^ (-4 : ℤ)
      ≤ (w604244 1 (w564402 g (K.iA α) (w998438 p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [w574720, w513169]; linarith
    _ ≤ w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w.w420401 p (w851296 w.W (w046264 α))) +
          w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w.w420401 p (w459012.v480196 w.W)) := add_le_add w857782 hb
    _ ≤ _ := w828581 _ _ _

end w883580.Field.v690086.w993584.w088508
