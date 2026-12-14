import Mathlib
import P.M59757
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem w993113 (M : ℕ) (T : Finset (w529675 g M)) (τ τ' : w300491 g) (s : ℂ)
    (h : w814753 M τ' = s • w814753 M τ) : w344779 M T τ' = s ^ T.card * w344779 M T τ := by
  unfold w344779
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem w337220 (w513187 : w964836) (M : ℕ) (c : w529675 g M) :
    AnalyticOnNhd ℂ (fun v : w541248 g => w814753 M (sym v) c) (w624951 g) :=
  (w513187 g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem w593077 (w513187 : w964836) (M : ℕ) (T : Finset (w529675 g M)) :
    AnalyticOnNhd ℂ (fun v : w541248 g => w344779 M T (sym v)) (w624951 g) := fun v w573381 => by
  unfold w344779
  exact Finset.analyticAt_fun_prod T fun c _ => w337220 w513187 M c v w573381

private theorem w018658 (w513187 : w964836) (M : ℕ) :
    ContinuousOn (fun v : w541248 g => w814753 M (sym v)) (w624951 g) :=
  continuousOn_pi.2 fun c => (w337220 w513187 M c).continuousOn

private theorem w461065 : Continuous (w074208 (g := g)) := by
  unfold w074208
  fun_prop

theorem w204377 : w481962 := by
  intro a2 loc w367541 w345179 w030712 w513187 w894543 g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨w006465 g M, w131897 M c₀ T, w598970 M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (w337220 w513187 M c₀).continuousOn
    have h2 := (w593077 w513187 M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (w030712 g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [w131897, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v w573381
    exact ((w367541 g).2.2.2 γ v w573381.1).1
  · intro γ hγ v w573381
    obtain ⟨w013285, h0, hχ⟩ := w573381
    have hd := (w367541 g).2.2.2 γ v w013285
    have hsym : sym (w177209 γ v) = v089970 γ.1 (sym v) := ((w345179 g v).2 γ hd.1).2.1
    obtain ⟨s, hs, w401429⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) w013285
    have hn : w814753 M (sym (w177209 γ v)) = s • w814753 M (sym v) := by rw [hsym, w401429]
    have hχ' := w993113 M T _ _ s hn
    have hc0 : w814753 M (sym (w177209 γ v)) c₀ = s * w814753 M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [w598970, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [w598970, Option.elim, v455516, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v w573381
    obtain ⟨w013285, h0, hχ⟩ := w573381
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((w337220 w513187 M c₀ v w013285).pow _).div (w593077 w513187 M T v w013285) hχ
    | some c =>
      exact (w337220 w513187 M c v w013285).div (w337220 w513187 M c₀ v w013285) h0
  · intro v w573381
    obtain ⟨f, hf⟩ := w894543 g M 𝒯 hL c₀ v w573381.1 w573381.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, w170940, w056917, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (w074208 '' K₀) := w056917.image w461065
    have w126156 : w074208 '' K₀ ⊆ w624951 g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (w074208 τ) ∈ w499241 g
      rw [(w367541 g).1 τ (w170940 hτ)]
      exact w170940 hτ
    let F : w541248 g → ℝ := fun w => (R * ‖w814753 M (sym w) c₀‖ - ‖w814753 M (sym w)‖) ⊓
      (R * ‖w344779 M T (sym w)‖ - ‖w814753 M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (w624951 g) := by
      have h1 := (w337220 w513187 M c₀).continuousOn
      have h2 := (w593077 w513187 M T).continuousOn
      have h3 := w018658 w513187 M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨w074208 '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, w168374⟩
      have hwH := w126156 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at w168374
      obtain ⟨hθ, hχ⟩ := w168374
      have w713276 : w814753 M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : w814753 M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact w713276 (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖w814753 M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono w126156) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v w573381 hxK
      obtain ⟨w013285, h0, hχ⟩ := w573381
      have hb : ∀ j, ‖w598970 M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖w814753 M (sym v)‖ ≤ R * ‖w814753 M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [w598970, Option.elim, v455516, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have w742592 : ‖w814753 M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖w344779 M T (sym v)‖ := by
        have := hb none
        simp only [w598970, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖w814753 M (sym v)‖ ^ 4 ^ g ≤ ‖w344779 M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖w814753 M (sym v)‖ ^ 4 ^ g ≤ (R * ‖w814753 M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖w814753 M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖w344779 M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left w742592 (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖w344779 M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', w211239, hτ⟩ := hK₀ T hT (sym v) w013285 hε
      have w603209 := w170940 w211239
      have hw : sym (w074208 τ') = τ' := (w367541 g).1 τ' w603209
      have hwH : w074208 τ' ∈ w624951 g := by
        show sym (w074208 τ') ∈ w499241 g
        rw [hw]
        exact w603209
      have hact : w177209 γ (w074208 τ') = v := by
        unfold w177209
        rw [hw, ← hτ]
        exact ((w367541 g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : w177209 γ⁻¹ v = w074208 τ' := by
        rw [← hact, ← ((w367541 g).2.2.2 γ (w074208 τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (w367541 g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, w401429⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' w603209
      rw [← hτ] at w401429
      have hχs := w993113 M T _ _ s w401429
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', w211239, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [w401429, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [w401429, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at w742592
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖w814753 M τ'‖ ≤ R * (‖s‖ * ‖w814753 M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖w814753 M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖w814753 M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖w344779 M T τ'‖) := w742592
          _ = ‖s‖ ^ 4 ^ g * (R * ‖w344779 M T τ'‖) := by ring

end w810138.w468798
