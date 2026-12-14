module

public import P.M28963
public import P.M88783
public import P.M85074

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w721057
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013.w338991

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w874454 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : w354910 L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, w131897 → w778835 E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m s (q i)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s → (∀ i, E.v886155 m r (q i)) → E.w295295 V →
      dist (E.S.v040221 (E.w158919 (fun _ => s) q (w547977 E V))) (E.S.v040221 (E.w158919 (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ w604799 _ w910240 hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w247349 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w735590 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have hc1 : 1 ≤ E.w229224 := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hZc
  have w180398 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ w081952 (by omega)) hZc
  have w990578 : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos w247349 κ
      nlinarith [E.w472339]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have w522544 : 0 ≤ δ := mul_nonneg E.sc.w126749.le (by positivity)
  have w424931 : ∀ S : Finset μ, dist (E.S.v040221 (E.w158919 (fun _ => s) q (w483036.w260612 E S V)))
      (E.S.v040221 (E.w158919 (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : w483036.w260612 E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [w483036.w260612]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := w483036.w434583 E V hc1 hnone hsome w990578 w604799 w910240 hV S j hj
        (w483036.w285246 E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.v040221 (E.w158919 (fun _ => s) q (w483036.w260612 E (insert j S) V)))
        (E.S.v040221 (E.w158919 (fun _ => s) q (w483036.w260612 E S V))) (E.S.v040221 (E.w158919 (fun _ => s) q V))]
  have hss : w483036.w260612 E Finset.univ V = w547977 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [w483036.w260612, w547977]
  have hfin := w424931 Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have w215843 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have w753256 : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast w215843) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcR))
  have w650637 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w247349.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ w857782 (by omega)
  have w032197 : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos w247349 _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left w650637 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ w032197.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul w753256 hδ1 w522544 (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ w247349.ne'), one_mul]

end w920300.w541013.w721057

end
