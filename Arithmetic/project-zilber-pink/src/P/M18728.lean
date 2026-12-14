module
public import P.M70160
public import P.M92276
public import P.M75994
public import P.M55214
public import P.M62434
public import P.M73993
public import P.M24022
public import P.M06917
public import P.M53884
public import P.M94669
public import P.M49943
public import P.M44762
public import P.M96020
public import P.M66477
public import P.M44124
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

private theorem w369250 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    w849085 1 (w710744 γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w710744
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold w710744
    split_ifs
    · exact hB μ
    · simp
  · unfold w710744
    split_ifs <;> simp_all
  · unfold w710744
    simp [show m ≠ 0 by omega]

private theorem w394413 (ω : v052466) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (w463900 : ∀ P ∈ ω.S, Real.log P ≤ S) :
    w263960 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 γ) := by
  refine ⟨fun P _ => ⟨fun _ => w369250 hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using w463900 P hP⟩
  dsimp only [w710744]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem w964015 (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w710744]
  split_ifs <;> simp

private theorem w508186 {e : ℝ → ℝ} {η : ℝ} (he : w163219 η e) (hη : 0 < η)
    (w018422 : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.w402674 x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem w777918 {e : ℝ → ℝ} {η h β : ℝ} (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ w725566 e η h β j₁ j₂ μ := by
  unfold w725566
  split_ifs
  · exact (w593828 he hη w018422 hh hh' _ _ _).1
  · exact le_rfl

private theorem w828574 {e : ℝ → ℝ} {η h β : ℝ} (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : w725566 e η h β j₁ j₂ μ ≤ 1 := by
  unfold w725566
  split_ifs
  · exact (w593828 he hη w018422 hh hh' _ _ _).2
  · norm_num

private theorem w641152 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (w725566 e η h β j₁ j₂) := by
  unfold w725566
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => w879150 e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem w185523 (c₁ : ℕ) {lq z Φ w778853 w468464 A h η L S : ℝ} (hL : 100 ≤ L) (w671926 : 0 < A)
    (hqz : lq ≤ z) (w333658 : 0 ≤ z) (hX1 : 0 ≤ w778853) (h1 : w778853 ≤ Φ + 500 * A * h / η ^ 2) (h2 : w468464 ≤ 100 * A / η)
    (w794970 : 1 / η ≤ L) (w938736 : S ^ 30 ≤ A) :
    lq * w778853 + L ^ c₁ * w468464 + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have w262360 : 0 < L := by linarith
  have w586911 := mul_le_mul hqz h1 hX1 w333658
  have w651658 := mul_le_mul_of_nonneg_left h2 (pow_nonneg w262360.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left w794970 (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg w262360.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg w262360.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have w694113 : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have w640264 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left w640264 (pow_nonneg w262360.le _) |>.trans_eq' (by ring)
  have w033666 : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have w846967 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left w846967 w671926.le
  have w462571 : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have w083673 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have w671499 : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [w586911, w651658, step4, w462571, w083673, step5, w938736, w671499]

private theorem w173336 (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have w262360 : 0 < L := by linarith
  have w831488 : 1 ≤ L := by linarith
  have w432313 : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg w262360.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ w831488) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 w432313
    linarith
  have w640264 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ w831488 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have w666695 : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left w666695 (pow_nonneg w262360.le c₁)
    linarith
  have w614530 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ w831488 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have w207706 : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left w640264 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have w816711 : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right w614530 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem w381523 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : w932320 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 100 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 → w046264 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ w046264 → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ 4 ≤ G →
    ω.v804745 ((l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ c) (Real.exp w046264) → w.w183439 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * w046264 →
    w.w323743 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w725566 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, w725566 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * (500 * z * h / η ^ 2 + w046264 ^ c))
      (w046264 ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := w720855.w564259 L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G w046264 η h l z Y b q w055743 w190203 j₁ j₂ hreg w916902 hL w604852 w726199 hLc hη w018422 w265395 hh hh' hj hK w377836 w285604 hY hG hW hT hb
    hlb w604799 hbq hqz hz
  have he : w163219 η (fun x => (w913031 w046264 (w002557 η) x : ℝ)) := w120115 hη w018422 (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have w831488 : 1 ≤ w046264 := by linarith
  have w262360 : 0 < w046264 := by linarith
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w333658 : 0 ≤ z := w881253.trans hqz
  have w671926 : 0 < (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := mul_pos w377836 (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have w726191 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have w825365 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans w726191
  have w224482 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have w147088 : w046264 ≤ S := ((le_self_pow₀ w831488 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans w224482
  have w237752 : w046264 ^ c₁ ≤ S := ((pow_le_pow_right₀ w831488 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans w224482
  have w629176 : Real.log q ≤ S := (w178017.w323743.v886128 w w604799 ()).1
  have w011886 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp w046264).le).trans w147088
  have w873088 : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := w285604.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (w108474 η h) : (0 : ℝ) ≤ w108474 η h)]) hh.le)) w377836.le)
  have w350689 : 1 ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := (one_le_pow₀ hS1).trans w873088
  have w938736 : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans w873088
  have w502263 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans w873088)
  have haG : (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ w350689 (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have w860464 : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨w285604.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right w860464 hh.le)) w377836.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (w108474 η h) : (0 : ℝ) ≤ w108474 η h)]) hh.le)) w377836.le⟩
  have w935674 := w785156 he hη w018422 hh hh'
  have w502008 : 50 * h ≤ η := by nlinarith
  have w215012 : 1 ≤ (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) w935674
  have w929277 : 0 < (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, w415115⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) := by rw [w415115]; exact Real.coe_toNNReal _ (by positivity)
  have w677166 : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one w929277).2 w215012
  have w570346 : (c0 : ℝ) ≤ 1 := by exact_mod_cast w677166
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => w913031 w046264 (w002557 η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have w418518 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (w793812 η w046264).comp (measurable_id.div_const _)
  have w591162 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.w402674 (μ / (l * Real.exp ((j : ℝ) * h)))
    show (w913031 w046264 (w002557 η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) ≤ 1 := w508186 he hη w018422
  have w378092 : ∀ j ∈ Finset.Ico j₁ j₂, w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) (w046264 ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G w046264 η _ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) Y b q hreg w916902 hL w604852 w726199 hLc hη w018422 w265395 (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb w604799 hbq (hqz.trans hz)
  have w913280 : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S := by
    intro j hjm
    have w308160 : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg w377836.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg w308160 hI0) w881253) (mul_nonneg w308160 (pow_nonneg w262360.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 w629176 w881253 (by linarith)
    have w694113 := mul_le_mul hla w237752 (pow_nonneg w262360.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.w463243 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j))
      (fun α o => w136914 (w.v072991 β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁)) ((c0 : ℝ) * (w046264 ^ c₁ / S)) := fun j hjm =>
    (w378092 j hjm X hX).w635416 hS0.le hreg.2.1 (fun P _ _ => w369250 (w418518 j) (w591162 j)) w677166
  have w123776 : ∀ j ∈ Finset.Ico j₁ j₂, w.w733139 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j))
      (fun α o => w136914 (w.v072991 β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => c0 * γ j μ := by
      simpa using w964015 {j} c0 γ
    rw [this]
    exact w990789 w hS1 hreg.2.1 (w394413 ω hS1 ((w418518 j).const_mul c0)
      (fun μ => mul_le_one' w677166 (w591162 j μ)) (by simpa using hS1) w011886) w604799 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (w418518 j).const_mul c0
  have w053551 : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' w677166 (w591162 j μ))
  have w044020 : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact w825365
  have w970513 := w394413 ω hS1 hgm w053551 w044020 w011886
  have w838832 : w.w733139 ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => w710744 (γ j))
      (fun α o => w136914 (w.v072991 β) (X α o)) := by
    rw [w964015]
    exact w990789 w hS1 hreg.2.1 w970513 w604799 hX
  have w132372 : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have w109726 : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := w132372.trans w502263
  have w692965 : 2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := mul_le_mul_of_nonneg_left w109726 w671926.le
      _ = (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) ^ 2 := by ring
  have w489823 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (w913280 j hjm).1 w570346).trans (w913280 j hjm).2).trans (w692965.trans haG)
  have w207595 : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (w913280 j hjm).1 w570346).trans (w913280 j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ w825365)
          (mul_nonneg (mul_nonneg (by norm_num) w671926.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := mul_le_mul_of_nonneg_left w502263 w671926.le
      _ ≤ G := by rw [← sq]; exact haG
  have w400209 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (w046264 ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg w262360.le _) hS0.le) w570346).trans ((div_le_one hS0).2 w237752)
  have hsum := w883580.Field.v690086.w178017.w463243.v078602 hreg (Finset.Ico j₁ j₂) (hcard ▸ w825365) w123776 w838832 w489823 w207595 w400209 hA
  rw [w964015] at hsum
  have w107972 : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (w913031 w046264 (w002557 η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have w402477 : ∀ μ, ((w725566 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = w725566 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (w777918 he hη w018422 hh hh' j₁ j₂ μ)
  have w515419 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have w527486 : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul w018422 w018422 hη.le (by norm_num)
    rw [sq]; linarith
  have w178376 : (w108474 η h : ℝ) * h ≤ η + h := by
    have h1 : (w108474 η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have w252109 : Real.log ((l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - w108474 η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ w377836.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - w108474 η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (w108474 η h) : (0 : ℝ) ≤ w108474 η h)]) hh.le)) w377836.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have w600608 := w394413 ω hS1 (w641152 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (w828574 he hη w018422 hh hh' j₁ j₂ μ)) (by simpa using hS1) w011886
  have w596202 := hsum.w441007 w970513 w600608 hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.w521941, Finset.range_one, w710744, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - w108474 η h) * h))) :=
          w720855.w058817 (mul_pos w377836 (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [w107972, w402477]
            exact w720855.w380883 he hη w018422 hh hh' w377836 j₁ j₂ μ) (fun μ w713276 => by
            refine w720855.w914703 he hη w018422 hh hh' w377836 j₁ j₂ μ fun heq => w713276 ?_
            apply NNReal.coe_injective
            rw [w107972, w402477]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left w252109 (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt w515419])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * w046264 ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) +
        w046264 ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) ≤
      (∫ μ, w725566 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) * h / η ^ 2 := w959121 he hη w018422 hh hh' w377836 j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + w108474 η h) * h)) / η :=
    w015954 he hη w018422 hh hh' w377836 j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) / (w866209 (fun x => (w913031 w046264 (w002557 η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg w377836.le (Real.exp_pos _).le) hI0) w929277.le
  refine w596202.mono ?_ ?_
  · rw [hsplit]
    exact w185523 c₁ hL w671926 hqz w333658 hX1 h1 h2 w265395 w938736
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact w173336 c₁ hL hS0 hK1 w570346 hh.le hη (Real.sqrt_nonneg _)

end w883580.Field.v690086
