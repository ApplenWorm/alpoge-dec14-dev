import P.M89471

noncomputable section
namespace w439130.w906888
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem w794007 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem w842730 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← w794007 z]
  exact house_add_le x (-z)

private theorem w419914 : w285693 (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem w815722 {x z : F} (hx : w285693 (id : 𝓞 F → 𝓞 F) x)
    (hz : w285693 (id : 𝓞 F → 𝓞 F) z) : w285693 (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem w601120 {x z : F} (hx : w285693 (id : 𝓞 F → 𝓞 F) x)
    (hz : w285693 (id : 𝓞 F → 𝓞 F) z) : w285693 (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem w986357 {x : F} (hx : w285693 (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    w285693 (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def w718590 (y : F) : Ideal (𝓞 F) where
  carrier := {t | w285693 (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact w815722 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact w419914
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact w986357 ht c

theorem w173062 : w806762 := by
  intro w800715 F _ _ g R ε hR hε w402961
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ w009972, w285693 (id : 𝓞 F → 𝓞 F) w009972 ∧ house ((s₀ : F) * g - w009972) ≤ ε
  · obtain ⟨s₀, hs₀, w078208, w009972, w604525, w808094⟩ := hex
    have w894897 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨w009972 / s₀, w718590 (w009972 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ w718590 (w009972 / (s₀ : F)) := by
        change w285693 (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (w009972 / s₀))
        rwa [mul_div_cancel₀ _ w894897]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s w048101 ⟨η, hη, w527560⟩
      have w036682 : (s : F) * w009972 = (s₀ : F) * η := by
        by_contra w713276
        have hd : w285693 (id : 𝓞 F → 𝓞 F) ((s : F) * w009972 - (s₀ : F) * η) :=
          w601120 (w986357 w604525 s) (w986357 hη s₀)
        have hrw : (s : F) * w009972 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - w009972) := by ring
        have w740289 : house ((s : F) * w009972 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - w009972)) := w842730 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - w009972) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul w078208 w527560 (house_nonneg _) hR)
                  (mul_le_mul w048101 w808094 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have w619423 := w800715 F _ hd (sub_ne_zero.mpr w713276)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (w009972 / s₀) = η := by
        rw [mul_div_assoc', w036682, mul_div_cancel_left₀ _ w894897]
      refine ⟨?_, ?_⟩
      · change w285693 (id : 𝓞 F → 𝓞 F) ((s : F) * (w009972 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact w527560
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact w419914
    · rintro s w048101 ⟨η, hη, w527560⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, w048101, η, hη, w527560⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end w439130.w906888
