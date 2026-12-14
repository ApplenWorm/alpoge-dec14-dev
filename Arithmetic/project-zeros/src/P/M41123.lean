module
public import P.M49100
public import P.M59365
public import P.M48366
public import P.M51188
public import P.M38826
public import P.M61436

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141.w505315

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w771498

theorem w691097 {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) {f : ℝ → ℝ} (w029106 : ∀ μ, 0 ≤ f μ)
    (hf1 : ∀ μ, f μ ≤ 1) (hs : ∀ μ, 0 < μ → f μ ≠ 0 → h < μ ∧ μ ≤ c * h) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ Real.log c := by
  have hch : h ≤ c * h := le_mul_of_one_le_left hh.le hc
  have hI : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc h (c * h)) := by
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h (c * h)) =>
      (ne_of_gt (lt_of_lt_of_le hh hμ.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Integrable ((Set.Ioc h (c * h)).indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (hI.integrable_indicator measurableSet_Ioc).restrict
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h (c * h)).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (w029106 μ) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          have hμ0 : (0 : ℝ) < μ := hμ
          show f μ / μ ≤ _
          by_cases h0 : f μ = 0
          · rw [h0, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hh.trans hx.1))) μ
          · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h (c * h) from hs μ hμ0 h0), div_eq_mul_inv]
            calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact hf1 μ
              _ = μ⁻¹ := one_mul _
    _ = ∫ μ in Set.Ioc h (c * h), μ⁻¹ := by
        have hsub : Set.Ioc h (c * h) ∩ Set.Ioi 0 = Set.Ioc h (c * h) :=
          Set.inter_eq_left.2 fun μ hμ => Set.mem_Ioi.2 (hh.trans hμ.1)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    _ = Real.log c := by
        rw [← intervalIntegral.integral_of_le hch, integral_inv_of_pos hh (hh.trans_le hch),
          mul_div_assoc, div_self hh.ne', mul_one]

theorem w027983 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hW : w875043 η f)
    (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (j : ℕ) (μ : ℝ)
    (w713276 : (w323308 r f α).w321324 h η j μ ≠ 0) :
    (w323308 r f α).w321324 h η j μ = 1 ∧ j < r ∧ h < μ ∧ μ ≤ 1.8 * h := by
  unfold w189047.w321324 at w713276 ⊢
  split_ifs at w713276 ⊢ with hμ
  · set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    unfold w323308 w189047.w225257 at w713276 ⊢
    split_ifs at w713276 ⊢ with hj
    · have hs := α.2.isLt
      have hd : f α.1 k ≠ 0 := by
        intro h0
        unfold w928885 at hj
        rw [h0] at hj
        omega
      obtain ⟨w532320, w578897⟩ := hW α.1 k hd
      have hdl : w928885 r f α k ≤ r := by
        unfold w928885
        have := hf α.1 k
        omega
      have w491374 : 0 < μ / h := div_pos hμ hh
      refine ⟨rfl, lt_of_lt_of_le hj hdl, ?_, ?_⟩
      · have h1 : (k : ℝ) < Real.log (μ / h) / η := by
          have := Int.ceil_lt_add_one (Real.log (μ / h) / η)
          rw [hk]
          push_cast
          linarith
        have w037248 : (0 : ℝ) ≤ k := by exact_mod_cast w532320
        have h2 : 0 < Real.log (μ / h) := by
          have := (lt_div_iff₀ hη).1 h1
          nlinarith
        have h3 : 1 < μ / h := by
          by_contra hc
          exact absurd (Real.log_nonpos w491374.le (not_lt.1 hc)) (not_le.2 h2)
        rwa [one_lt_div hh] at h3
      · have h1 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
          rw [hk]
          push_cast
          simpa using Int.le_ceil (Real.log (μ / h) / η)
        have h2 : Real.log (μ / h) ≤ (k + 1) * η := by rwa [div_le_iff₀ hη] at h1
        have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
          rw [← Real.exp_log w491374]
          exact Real.exp_le_exp.2 h2
        have h4 := h3.trans w578897
        rwa [div_le_iff₀ hh] at h4
    · exact absurd rfl w713276
  · exact absurd rfl w713276

theorem w040617 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hW : w875043 η f) (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (N : ℕ) :
    w081091 N ((w323308 r f α).w321324 h η) ((w323308 r f α).w321324 h η) ≤ r * Real.log 1.8 := by
  have hl : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have w220495 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ),
      ((w323308 r f α).w321324 h η j μ : ℝ) * (w323308 r f α).w321324 h η j μ / μ ≤
        if j < r then Real.log 1.8 else 0 := by
    intro j
    split_ifs with hj
    · refine w691097 hh (by norm_num)
        (fun μ => mul_nonneg ((w323308 r f α).w321324 h η j μ).2 ((w323308 r f α).w321324 h η j μ).2)
        (fun μ => ?_) (fun μ _ h0 => ?_)
      · by_cases h0 : (w323308 r f α).w321324 h η j μ = 0
        · simp [h0]
        · rw [(w027983 hh hη hW hf α j μ h0).1]
          simp
      · have w918091 : (w323308 r f α).w321324 h η j μ ≠ 0 := by
          intro e
          apply h0
          simp [e]
        exact (w027983 hh hη hW hf α j μ w918091).2.2
    · have h0 : ∀ μ, (w323308 r f α).w321324 h η j μ = 0 := fun μ => by
        by_contra w713276
        exact hj (w027983 hh hη hW hf α j μ w713276).2.1
      simp [h0]
  unfold w081091
  calc ∑ j ∈ Finset.range N, ∫ μ in Set.Ioi (0 : ℝ),
        ((w323308 r f α).w321324 h η j μ : ℝ) * (w323308 r f α).w321324 h η j μ / μ
      ≤ ∑ j ∈ Finset.range N, (if j < r then Real.log 1.8 else 0) :=
        Finset.sum_le_sum fun j _ => w220495 j
    _ ≤ ∑ j ∈ Finset.range r, Real.log 1.8 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => hl)
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = r * Real.log 1.8 := by simp

theorem w602040 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {n h₀ : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {qs : ℕ} [NeZero qs] {D R o ε : ℝ} (hT : w648824.w841544 sc) (hh : 1 ≤ h) (hη : 0 < η)
    (w018422 : η ≤ 1 / 10 ^ 4) (hε : 0 ≤ ε)
    (s : w920300.w502244.v568754 w sc h η (w920300.w771498.w323308 n (w634396 η (1 / 20) n h₀ (Φ := Φ))) (fun _ => qs) D R o ε) :
    v477383.w117493 s.y ≤ ε * Real.sqrt (Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1))) +
      Real.sqrt (Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) * (n + 1)) := by
  have w857782 : 1 / sc.T ≤ 1 := by
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
    exact (div_le_one (by linarith)).2 h1
  have hW := w925081 (r := n) (h₀ := h₀) (Φ := Φ) hη (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
  have hl : Real.log 1.8 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hcell : ∀ α, w623087 (s.ζ α).tow889322 (v477383.v665726 : w889322 w (ZMod qs)) (Real.sqrt (n + 1)) := by
    intro α X hX
    have h1 := (abs_le.1 ((s.good α).w803044 X hX)).2
    have h2 := w040617 (lt_of_lt_of_le one_pos hh) hη hW (w516824 η (1 / 20) n h₀) α sc.n
    have h3 : w225675 ((s.ζ α).Y X) ^ 2 ≤ n + 1 := by
      have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
      linarith
    show w225675 ((s.ζ α).Y X) ≤ _
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  have hpi := w623087.v361912 hcell
  unfold w117493
  split_ifs with hX
  · have hy := s.w305471 _ hX.choose_spec
    have hp := hpi _ hX.choose_spec
    have hz : (w889322.v361912 fun _ : w949598 Φ (1 / 20) n h₀ × Fin (n + 1) => (v477383.v665726 : w889322 w (ZMod qs))).Y
        hX.choose = 0 := w778023 _
    have hsum : ∑ _ : w949598 Φ (1 / 20) n h₀ × Fin (n + 1), Real.sqrt (n + 1) ^ 2 =
        Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) * ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
    rw [hz, hsum] at hp
    calc w225675 (s.y.Y hX.choose) = dist (s.y.Y hX.choose) 0 := rfl
      _ ≤ dist (s.y.Y hX.choose) ((w889322.v361912 fun α => (s.ζ α).tow889322).Y hX.choose) +
          dist ((w889322.v361912 fun α => (s.ζ α).tow889322).Y hX.choose) 0 := dist_triangle _ _ _
      _ ≤ _ := add_le_add hy hp
  · positivity

end w920300.v468098.w784141.w505315
