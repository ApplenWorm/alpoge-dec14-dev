module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M97659
public import P.M54096

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w611853
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w297015 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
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
    |w225675 (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) ^ 2 - w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      w225675 (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      w225675 (E.S.w664428 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ w225675 (E.S.w664428 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      w850857 m (E.v500975 (F (i + 1))) + ∑ z : w176697 x y, w850857 m (E.v500975 (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      w850857 m (E.v500975 (F' (j + 1))) + ∑ z : w176697 x y, w850857 m (E.v500975 (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      w850857 m (E.v500975 (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ w850857 m (E.v500975 (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      w850857 m (E.v500975 (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ w850857 m (E.v500975 (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := w303156.w042507 (L := L) κ
  obtain ⟨cS, hS⟩ := w263358.w084091 hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ
    hS0 hS2 w224482 w255491 hqz w223311 w651203 hj₁ hj₂ hFi w504469 w441061
  have w530810 : E.v364617 cN := hE.mono (le_max_left _ _)
  have w695223 : E.v364617 cS := hE.mono (le_max_right _ _)
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w310665 : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ w081952 (by omega)
  have w702333 : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ w081952 (by omega)
  have w962590 : ∀ n ≤ r₁, ∀ z, E.w323743 m (E.v500975 (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, w677183, w481474.w680212 E (hF.2.2 n hn), w223311 z⟩
  have w679302 : ∀ n ≤ r₂, ∀ z, E.w323743 m (E.v500975 (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, w677183, w481474.w680212 E (hF'.2.2 n hn), w223311 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [w722735] at hy
  have hNF := hN E w530810 m (fun z => E.v500975 (F (t z).1)) q X hcard (fun z => w962590 _ (hle z).1 z) w651203
  have w526920 := hN E w530810 m (fun z => E.v500975 (F' (t z).2)) q X hcard (fun z => w679302 _ (hle z).2 z) w651203
  have w367135 := hN E w530810 m (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [v776592]
    split_ifs
    · exact w679302 _ (hle y).2 z
    · exact w679302 _ (hle x).2 z
    · exact w679302 _ (hle z).2 z) w651203
  have w602219 : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have w577604 : w225675 (E.S.w664428 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (w303156.w742252 E (X x) (w303156.w486429 E w651203 x) ?_) w702333
    rw [w255491]
    exact w602219 _ hS2.2.2
  have w099387 : w225675 (E.S.w664428 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (w303156.w742252 E (X y) (w303156.w486429 E w651203 y) ?_) w702333
    rw [hqz y (Ne.symm hxy)]
    exact w602219 _ hS0.2.2
  have hM : ∀ n ≤ r₁, w850857 m (E.v500975 (F n)) ≤ E.Z ^ 4 := fun n hn =>
    w303156.w943248 E (hF.2.2 n hn) w677183
  have hM' : ∀ n ≤ r₂, w850857 m (E.v500975 (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    w303156.w943248 E (hF'.2.2 n hn) w677183
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : w176697 x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (w176697 x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ w081952
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : w176697 x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : w176697 x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (w176697 x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ w081952 (by omega)
  refine ⟨hS E w695223 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ
      hS0 hS2 w224482 w255491 hqz w223311 w651203 hj₁ hj₂ hFi w504469 w441061, hNF, w526920, w367135, w577604, w099387,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans w310665, (hM _ hy.1).trans w310665, (hM' _ hx.2).trans w310665, (hM' _ hy.2).trans w310665⟩

end w920300.w541013.w611853

end
