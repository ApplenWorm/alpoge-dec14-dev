module
public import P.M87540
public import P.M76009
public import P.M16697
public import P.M35002
public import P.M11992

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w987035 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.w668408 N), (∀ α, K.v886155 (N α)) →
    ∀ w046264 : ∀ α, w131897 → w778835 w.D (N α), w369767 (fun o α => w046264 α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (w604244 1 (w564402 g (K.iA α) (w998438 p)) - sc.T ^ (-4 : ℤ)) ≤
        w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w392675 (w.A.res p.1.P) (fun α => w487558 p (w046264 α)) t) := by
  obtain ⟨c₁, h₁⟩ := w088508.w138082 hH
  refine ⟨c₁, fun c hc cF w sc g w465045 σ p κ _ _ K N _ hN w910240 w046264 hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g w465045 σ p κ K N hN w910240 w046264 hU
  calc ∑ α, (t α : ℝ) * (w604244 1 (w564402 g (K.iA α) (w998438 p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w851296 (w.A.res p.1.P) (w487558 p (w046264 α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, w530770 (t α • w851296 (w.A.res p.1.P) (w487558 p (w046264 α))) (w.w420401 p (K.U.w978769 N hN w046264)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [w126598, w044525]
    _ ≤ w530770 (w381257 Finset.univ fun α => t α • w851296 (w.A.res p.1.P) (w487558 p (w046264 α)))
          (w.w420401 p (K.U.w978769 N hN w046264)) :=
        w883580.Cone.w885806.w391302 _ _ _
    _ = w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w392675 (w.A.res p.1.P) (fun α => w487558 p (w046264 α)) t) := by
        rw [w044525]; rfl

theorem w978891 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.w668408 N), (∀ α, K.v886155 (N α)) →
    ∀ (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (w525081 : ℕ) [NeZero w525081] (X : w131897 → w778835 w.D (N α₀))
      (Y : w131897 → w778835 w.D w525081), K.v886155 w525081 → w525081 * K.Γ ≤ N α₀ →
      w369767 (fun o => ((fun α : {α // α ≠ α₀} => w046264 α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      w046264 α₀ = w.w425505 1 X (fun o => u * w.w623945 1 Y o) →
      w530770 (w.w420401 p (K.U.w978769 N hN w046264)) (w851296 (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := w994063 hH
  obtain ⟨c₃, w512847⟩ := w088508.w772663 hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g w465045 σ p κ _ _ K α₀ N _ hN w910240 w046264 w525081 _ X Y w451763 _ hU u hu _ w800729 => ?_⟩
  obtain ⟨w844436, w418712⟩ := w088508.w006417 K α₀ N w910240 w046264 w525081 X Y w451763 hU u hu w800729
  have hXY : w369767 (fun o => (X o, Y o)) := w369767.snd hU
  have w651203 : w369767 X := w369767.v206528 hXY
  have w222182 : w369767 (fun o => fun α : {α // α ≠ α₀} => w046264 α o) := w369767.v206528 hU
  have w375411 : Indep (fun o => fun α : {α // α ≠ α₀} => w046264 α o) X :=
    (w369767.v255836 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, w680285, -, w366799, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g w465045 σ p κ K α₀ N hN w910240 w046264 w844436 X w651203.1 w418712
  have h0 := w512847 c (le_of_max_le_right hc) cF w sc g w465045 σ p κ K α₀ N hN w910240 w046264 X w651203 w222182 w375411 L₀ w680285 w366799
  set y := w.w420401 p (K.U.w978769 N hN w046264)
  set y' := w.w420401 p (K.U.w978769 N hN (Function.update w046264 α₀ L₀))
  set F := w851296 (w.A.res p.1.P) X
  have w254702 : w225675 F ≤ √sc.T := by
    have h1 : w225675 F ^ 2 = Real.log (Fintype.card (w778835 w.D (N α₀))) := by
      rw [w761826 w651203.1, w651203.H]
    have h2 : Real.log (Fintype.card (w778835 w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (w910240 α₀).2.2.2
      have : w465045 ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.w509209]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (w603083 F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : w530770 F y - w530770 F y' ≤ w225675 F * dist y y' := w000746 F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [w044525 F y, w044525 F y'] at hsub
  calc w530770 y F ≤ w530770 y' F + w225675 F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul w254702 hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end w883580.Field.v690086.w993584
