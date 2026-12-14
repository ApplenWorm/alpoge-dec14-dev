import P.M64888
import P.M11301
import P.M41878
import P.M77581
import P.M83680

noncomputable section

namespace w439130.w893729.w303889.w324360

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial w618655
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w772397 {α : Type} [v074912 α] {f g : α → ℝ} (hf : w733139 fun a => v874003 (f a)) (hg : w733139 fun a => v874003 (g a)) :
    w733139 fun a => v874003 (min (f a) (g a)) := (hf.v908891 hg).w614719 fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem w864733 {α : Type} [v074912 α] {f : α → ℝ} {g : α → ℕ} (hf : w733139 f) (hg : w733139 g) (h : ∀ a, 1 ≤ f a) :
    w733139 fun a => f a ^ ((g a : ℝ) / 2) := (hf.w980056 hg).w610863 fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem w607064 : w733139 fun p : ℕ × ℕ × ℕ × w639696 =>
    v874003 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := w733139.w089580 fun p : ℕ × ℕ × ℕ × w639696 => p.1
  have h2 := w733139.w089580 fun p : ℕ × ℕ × ℕ × w639696 => p.2.2.1
  have h3 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => p.2.2.2.val⁻¹ := w733139.w248604 (by fun_prop)
  have h4 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => (p.1 : ℝ) := by fun_prop
  have h5 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => (p.2.2.1 : ℝ) := by fun_prop
  refine w772397 (w733139.w018938 ?_ ?_) (w733139.w018938 ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact w733139.w284828 (by fun_prop) h2
  · exact ((w733139.const _).w284828 h3).w284828 h5
  · exact ((w733139.const _).w284828 h1).w284828 ((w733139.const _).w284828 h2)
  · exact ((w733139.const _).w284828 h4).w284828 ((w733139.const _).w284828 h5)

theorem w087170 (hV : Val.v602443) (hIP : w791608) (w489504 : w732184) : w804063 := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, w489504⟩ := w489504
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (v874003 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    w733139.w284828 (by fun_prop) (w864733 (w733139.w896357 (w733139.w284828 (by fun_prop)
      ((t₂.comp w607064).w534042 (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases w627839 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB w795580 hN hw
    exfalso
    apply w627839
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, w595136⟩ := w627839
  have w447218 : (0 : ℝ) < w := by exact_mod_cast hw0
  have w751008 : (0 : ℝ) < N₀ := by exact_mod_cast w595136
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have w579870 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := w489504 d w579870
  set A₁' := max A₁ 0 with w664805
  set A₂' := max A₂ 0 with w196344
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with w332491
  have w009050 : 0 ≤ A₁' := le_max_right _ _
  have w126679 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [w332491, w196344, w664805, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB w795580 hN hw σ r R φ hφ w462405 w626069 q hq
  have hfin : FiniteDimensional w687479⟮X.x⟯ K := (hV.w308158 w687479 K X s b hB).2.1
  have w344415 := hB.two
  have hrR : r ≤ R := by
    have w713276 : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (w626069.2 ⟨0, by omega⟩ ⟨1, by omega⟩ w713276).1.trans (w626069.2 _ _ w713276).2
  have hr : 0 < r := w626069.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set w153377 : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with w084730
  have w195586 : 0 ≤ w153377 := by positivity
  have w167635 : ∀ T : ℂ, ∀ χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (w153377 * ∑ i, g i T) := by
    intro T χ
    have w573381 : (fun a => ‖χ.1.1 (algebraMap w687479 K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB w795580 hN hw χ.1.1 r R φ hφ (w573381 ▸ w462405) (w573381 ▸ w626069)
    have hρ : ‖χ.1.1 (X.x - algebraMap w687479 K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨w401770, w700477⟩ := hi _ rfl
    rw [hρ] at w401770 w700477
    have w387345 : ‖χ.1.1 ((q : w687479) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [w387345]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ w153377 * g i T := by
          have hbd' := w700477.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact w476775.v749107 hw (norm_nonneg _) w401770 hr hR w009050 (abs_nonneg _)
            w579870.le (min_le_right _ _) hbd'
      _ ≤ w153377 * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) w195586
  have w617716 : v957260 X ≤ N₀ := by omega
  have w725415 : ∀ T : ℂ, (∑' χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (w153377 * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
          ENNReal.ofReal (w153377 * ∑ i, g i T) := ENNReal.tsum_le_tsum (w167635 T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := w476775.v728609 σ X.x T
          have h2 : (finrank w687479⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast w617716
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (w153377 * ∑ i, g i T) =
      ENNReal.ofReal w153377 * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul w195586, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have w766448 : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have w688553 : (N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have w599816 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have w190203 : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have w462571 := Real.rpow_le_one w190203 hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        w153377 * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have w484462 : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le w599816
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * w153377 * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = w153377 * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ w153377 * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [w332491]
          linarith
      _ ≤ 1 := hsplit ▸ w462571
  unfold w285463.w588337
  calc ∫⁻ T : ℂ, ∑' χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (w153377 * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono w725415
    _ = (N₀ : ENNReal) * ENNReal.ofReal w153377 * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => w766448 i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal w153377 * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * w153377) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal w688553
    _ = 1 := ENNReal.ofReal_one

end w439130.w893729.w303889.w324360

namespace w439130.w618655

open w893729 w893729.w303889

theorem w415989 : w131863 := fun g =>
  w324360.w087170 g.val (w324360.w828242 g.val (w324360.w582436 g.w482450 g.val w090152) (w235088 g.w482450 g.val) w205530)
    w324360.w927984

end w439130.w618655
