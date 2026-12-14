module
public import P.M51206
public import P.M11483

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w432170
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

theorem w435568 (D : w656129 w c c₁ k κ w255117 w875734) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → w131897 → w778835 w.D w875734} (hX : w369767 fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.w454187.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.w454187.T) ^ (c₁ + 2) ∧
      w.v090508 (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)) (D.w454187.T ^ (c₁ + 110)) B₁
        (D.w454187.T ^ 20)⁻¹ ∧
      w.v090508 (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) (D.w454187.T ^ (c₁ + 110)) B₁
        (D.w454187.T ^ 20)⁻¹ ∧
      w.v090508 ((⌈D.w454187.T ^ 10⌉₊ : ℝ).toNNReal • D.w335949 X) (D.w454187.T ^ (c₁ + 110)) B₂ (D.w454187.T ^ 20)⁻¹ := by
  set T := D.sc.T with w954161
  set S := D.w454187.T with w677583
  have w944431 : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.w993878
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.w717015.2.2.2.2.1
  have w053627 : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ w857782 w053627
  have w846595 : T ≤ S := le_trans (le_self_pow₀ w857782 (by norm_num)) hTS
  have w194148 : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) w944431 6
      _ ≤ T ^ k := pow_le_pow_right₀ w857782 (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.w161285
  have w790653 : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ w857782
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.w880545
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ w857782 (by omega)
  have w916902 : w.w809109 ≤ S := by
    have w798550 : w.w809109 ^ 10 ≤ T := D.w654594.2.2.2
    by_cases h : 1 ≤ w.w809109
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) w798550) w846595
    · push_neg at h; linarith
  have w333658 : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ w875734 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w875734)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.w664846
  have w674471 : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log w875734)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.w664846 (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ w790653 (by positivity) (by linarith)) D.w687568 w333658 (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have w430777 : Loc (fun o i => X i o) := hX.1
  have w472362 : w704569 (fun o (i : κ × Fin D.N) => w625435 (w255117 i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have w944573 : w704569 (fun o (i : κ × Fin D.N) => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have w268104 : w704569 (fun o i => D.w488433 X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [w656129.w488433, w656129.w027634, w656129.w170613, w178017.w623945, hi]
  set e : ℝ := (S ^ 20)⁻¹ with w878028
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [w878028, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have w244452 : w.w809109 * (S + 1) ≤ S ^ 3 := by
    calc w.w809109 * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right w916902 (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have w161346 : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have w462571 : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with w287924
  have w653026 : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have w337119 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have w401770 : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, w462571 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := w462571 14 (by omega)
  · have hA := w443747 w (Loc.w966344 w430777 w472362) hS1 he0 he1 ((w899499 w430777 w472362).trans w674471)
    exact w178017.v090508.mono w hA hrange w244452 le_rfl
  · have hA := w443747 w (Loc.w966344 w430777 w944573) hS1 he0 he1 ((w899499 w430777 w944573).trans w674471)
    exact w178017.v090508.mono w hA hrange w244452 le_rfl
  · have w244584 : 0 < e / ρ := div_pos he0 w401770
    have w692432 : e / ρ ≤ 1 := (div_le_one w401770).mpr (he1.trans w653026)
    have hA := w178017.v090508.smul w
      (w443747 w (Loc.w966344 w430777 w268104) hS1 w244584 w692432 ((w899499 w430777 w268104).trans w674471)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine w178017.v090508.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [w878028]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left w244452 w401770.le
    · exact le_of_eq (by field_simp)

end w883580.Field.v690086.w432170
