module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M28371
public import P.M42036
public import P.M02951
public import P.M37888
public import P.M14346

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w263358
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w084091 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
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
    |w225675 (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) ^ 2 - w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w879939, w613851⟩ := w920300.w541013.w200861.w837589.w880173 (L := L) (κ + k + 1)
  refine ⟨w879939 + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hch w374706 hap hxy htx w722735 hle hQ
    hS1 hS2 w224482 w255491 hqz hadm hX hj₁ hj₂ hF hF' w441061
  have w009678 : 2 ≤ E.w229224 := (hE.mono (by omega)).1
  have w251178 := w613851 E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.v887503 m l (F' l) := fun l hl =>
    ⟨F', ⟨w374706.1, fun i' hi' => w374706.2.1 i' (by omega), fun i' hi' => w374706.2.2 i' (by omega)⟩, rfl⟩
  have w861617 : ∀ z, w369767 (X z) := fun z => ((w357961.w080701.w834876 (E := X)).1 hX).1 z
  have key : ∀ b : ι → w354910 L, (∀ z, w354910.w662836 E.g m (b z)) →
      |w225675 (E.S.v040221 (E.w158919 b q X)) ^ 2 - ∑ z, w920300.w979548 m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, w920300.w733139 E.w E.sc E.w229224 E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.w654594, E.w989337, hb z⟩
    have hN : ∀ z, w521195 (E.ℛ.w293067 (b z) (q z) (X z)) := fun z => E.ℛ.w252960 _ (hT z) (hadm z) (w861617 z)
    have w644548 : ∀ z, v050344 (X z) (E.ℛ.w293067 (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (w861617 z)
    have h1 : w225675 (E.S.v040221 (E.w158919 b q X)) ^ 2 =
        ∑ z, w530770 (E.ℛ.w293067 (b z) (q z) (X z)) (E.ℛ.w293067 (b z) (q z) (X z)) := by
      rw [w920300.w379801.w704844.w659298 E.S, ← w903466.w206583]
      exact w920300.v476373.w862793 hX (fun z => E.ℛ.w293067 (b z) (q z) (X z)) (fun z => E.ℛ.w293067 (b z) (q z) (X z))
        hN hN w644548 w644548
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      w920300.v476373.w169249 E.ℛ (by omega) w009678 (hT z) (hT z) (hadm z) (w861617 z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, w354910.w662836 E.g m (E.v500975 (F' (t z).2)) := fun z =>
    w920300.w094313.w918175 E (hchain _ (hle z).2)
  have hswap : v776592 (fun z => E.v500975 (F' (t z).2)) x y =
      fun z => E.v500975 (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [v776592, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (v776592 (fun z => E.v500975 (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, w920300.w979548 m (v776592 (fun z => E.v500975 (F' (t z).2)) x y z)
      (v776592 (fun z => E.v500975 (F' (t z).2)) x y z) =
      ∑ z, w920300.w979548 m (E.v500975 (F' (t z).2)) (E.v500975 (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => w920300.w979548 m (E.v500975 (F' (t z).2)) (E.v500975 (F' (t z).2)))
  rw [hsum] at hB
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have w114572 : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left w251178 hcard0).trans (mul_le_mul_of_nonneg_right hcard w114572)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have w924906 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have w860464 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end w920300.w541013.w263358

end
