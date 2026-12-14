module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M28836
public import P.M56096

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w611853
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem v005872 (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : w637941 E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.w368455 j₁ * Real.exp E.w348346)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.w368455 j₂ * Real.exp E.w348346)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.w368455 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.w368455 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.w368455 j₁ * Real.exp E.w348346) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.w368455 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.w368455 j₂ * Real.exp E.w348346) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.w368455 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.w368455 j₁ * Real.exp E.w348346 ≤ E.g.β * E.Z ^ 2 ∧ E.w368455 j₂ * Real.exp E.w348346 ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' w741945 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' w441061
  obtain ⟨f, hf1, w363119⟩ := w645657 E.p.1
  have hnorm : Ideal.absNorm E.p.1.v113605 = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact w363119
  obtain ⟨w617340, w162464⟩ := w541013.w650488 E f hnorm
  obtain ⟨c', hc'⟩ := w541013.w226417 E τ τ' w441061
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := w659556 E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := w659556 E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have w713276 : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact w741945 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact w665392 E w617340 τ c' j₁ j₂ hj₁ hj₂ hd)
  have w460004 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
  have w094430 : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.w132638
  have w011886 : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.w484530.symm
  have w378060 : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← w011886, Real.exp_nat_mul, Real.exp_log w094430]
  have w205450 : (E.g.K : ℝ) = E.N₁ * E.w646443 := by exact_mod_cast E.w749008
  have hK : Real.exp (E.N₁ * E.w646443 * E.g.η) ≤ E.Z := by have := E.w419725; rwa [w205450] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 w162464) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.w646443 / E.m₁) ≤ E.Z := by
    rw [w378060]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.w646443 / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.w646443 := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.w646443 / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.w646443 / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.w646443 * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.w646443 * E.g.η := by ring
  obtain ⟨b, b', w917417, hD0, w750152, hb, hb'⟩ := w545715.w357542 (E.p.1.P : ℕ) E.m₁ f E.w646443 c' j₁ j₂ E.Z
    (by have := E.w982104; omega) hf1 E.w132638 hj₁ hj₂ hPf hPK w713276
  have w303128 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have w455866 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have w203211 := Real.log_two_gt_d9
  have w283306 : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) w460004
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have w503267 : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← w011886]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) w283306)
    linarith
  have w000845 : E.w348346 + E.g.η = E.N₁ * E.g.η := by unfold w541013.w348346; ring
  have w837552 : E.w348346 ≤ 1 / 50 := by linarith [E.w530073]
  have w559366 : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [w363119]; push_cast; rw [w378060]
  have w800715 : ∀ n w403562 : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.w368455 w403562 =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((w403562 + n * E.m₁ : ℕ) : ℝ)) := by
    intro n w403562
    rw [w378060, w541013.w368455, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.w348346 ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.w348346 * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.w348346) * 2 = Real.exp (X + E.w348346 + Real.log 2) := by
            rw [Real.exp_add (X + E.w348346), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.w348346 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.w348346 = E.g.β * (Real.exp X * Real.exp E.w348346) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have w362322 : ∀ X Y : ℝ, X + E.w348346 ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.w348346 ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.w348346 ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.w348346 = E.g.β * (Real.exp X * Real.exp E.w348346) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have w054985 : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := w750152; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have w110546 : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have w469865 : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have w706711 : ∀ w403562 : ℕ, w403562 < E.w646443 → E.w368455 w403562 * Real.exp E.w348346 ≤ E.g.β * E.Z ^ 2 := by
    intro w403562 w610183
    have hjj' : (w403562 : ℝ) + 1 ≤ E.w646443 := by exact_mod_cast w610183
    unfold w541013.w368455
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (w403562 * E.N₁ * E.g.η + E.w348346) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold w541013.w348346
      linarith
    have w518767 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ w081952 (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle w518767) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', w706711 j₁ hj₁, w706711 j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.w551512]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [w395490 E w617340 hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, w417027]
      refine w395490 E w617340 hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd w917417).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, w800715, w800715, w559366, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ w110546)) (le_min (key _ _ w469865) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.w368455 j₁ * Real.exp E.w348346) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.w348346 := by
      rw [← mul_assoc, w800715]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.w368455 j₂ * Real.exp E.w348346) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.w348346 := by
      rw [← mul_assoc, w800715]
    rw [e1, e2, w800715 b j₁, w800715 b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply w362322
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply w362322
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have w502370 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have w895501 : (E.m₁ : ℝ) ≤ E.w646443 := by exact_mod_cast E.w940696
    have h1 : 1 ≤ E.N₁ * E.w646443 * E.g.η := by
      rw [w011886] at w502370
      linarith [mul_le_mul_of_nonneg_right w895501 ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.w646443 * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.w646443 := by field_simp
      _ ≤ E.Z := by rw [← w205450]; exact E.w755441

end w920300.w541013.w611853

end
