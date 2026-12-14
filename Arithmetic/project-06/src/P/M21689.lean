import P.M41258
import P.M26105
import P.M39189
import P.M50822
import P.M32013

noncomputable section
namespace w439130.w660845.w517469
open NumberField Module IsDedekindDomain w660845.w673210
open scoped nonZeroDivisors
open w906888 (w697787 w640820 w913053 w021529 w643381 w666936
  w602543)
variable {F : Type} [Field F] [NumberField F]

theorem w853522 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * w697787 F + r w) := by
  obtain ⟨u, hu, hb⟩ := w913053 F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right w643381 (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right w666936 (Real.exp_pos _).le

theorem w254231 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (w846707 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (w351061.ht t + m * w043293 S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (w351061.ht t + m * w043293 S + m * (2 * w697787 F) - Real.log (max 1 (w t))) := by
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold w043293
  obtain ⟨σ, w978826⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := w184608 S w846707
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have w606045 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, w860044⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((w725331 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have w367314 := w768405 S t m
  rw [w860044] at w367314
  have w186177 : Ideal.absNorm b ≠ 0 := by
    rw [← w860044, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (w606045 v)
  have hb : b ≠ ⊥ := fun h0 => w186177 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← w978826, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (w606045 v))).symm
  have w726752 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ w725331 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast w367314
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have w682156 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * w351061.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * w351061.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact w726752
  rw [w978826]
  obtain ⟨u, w108786, hu0, huw⟩ := w853522 hb
    (fun w => (w351061.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (w682156.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← w860044] at w108786
  obtain ⟨x, hx⟩ := w352879 hm hS w108786
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem w659856 : w673210 := by
  intro m F _ _ S t Y hm w342257 hS hY
  have w579870 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have w578171 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := w342257 w.embedding; rwa [w.norm_embedding_eq] at this
  have w846707 : t ≠ 0 := fun h0 => by
    have := w578171 (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ w043293 S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) w579870.le
  have hfe := w602543 (F := F)
  have hh : 0 ≤ w351061.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := w254231 w846707 hm hS
  have w904298 : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have w934649 : 0 ≤ m * w043293 S := by positivity
  have w974735 : m * w043293 S + m * (2 * w697787 F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have w835669 : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (w351061.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, w807491⟩ := w729621 w578171 w846707 hu0 hx w835669
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [w578171 w]) (by linarith [w578171 w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [w578171 w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh w934649)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have w931234 : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [w931234]
  clear hw w974735 w934649
  generalize (m : ℝ) * Y = Z at w904298 w835669 hnorm ⊢
  generalize w351061.ht t = h at hh w835669 hnorm w807491 ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (w835669 w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((w835669 w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, w299320, hmw⟩ := w853522 hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, w351557⟩ := w021529 F (c₂ * u ^ (m - 1)) x hx0
  have w358853 : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at w358853
  generalize c₂ * u ^ (m - 1) - c * x = w780697 at w358853 w351557
  have hρ : w640820 F ≤ Real.exp (2 * Z) := by
    linarith [w666936 (F := F), w643381 (F := F),
      Real.exp_le_exp.2 (show 2 * w697787 F ≤ 2 * Z by linarith)]
  have w157548 : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have w067087 : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, w780697, m0, hx, hx0, hu0, w299320, w358853, (w439130.F.w108212 x _ (by linarith) hwx).trans (by linarith), ?_,
    w439130.F.w108212 u1 _ (by linarith) fun w => ?_, w439130.F.w108212 w780697 _ (by linarith) fun w => ?_,
    (w439130.F.w108212 m0 _ (by linarith) w067087).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (w439130.F.w108212 u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - w780697 * u := by rw [w358853]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (w780697 : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (w780697 : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((w351557 w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 w157548)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((w067087 w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (w351557 w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [w906888.w370835, le_div_iff₀ w579870]
    refine le_trans (by linarith) (w807491.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end w439130.w660845.w517469
