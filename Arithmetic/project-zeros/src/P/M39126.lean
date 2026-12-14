module

public import P.M58192
public import P.M31379

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem w533679 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L) (s : w354910 L) (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w989692 i)]
      (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (w388578 i)) → (∀ i, E.w323743 m s (w989692 i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, w989692 i * E.Υ ≤ w388578 i) →
      w369767 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.v040221 (E.w158919 a w388578 (fun i => w042137 (X i) (D i)) ⊞₂ E.w158919 (fun _ => s) w989692 D))
        (E.S.v040221 (E.w158919 a w388578 X ⊞₂ E.w158919 (fun _ => s) w989692 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s w388578 w989692 _ _ X D hι haf w827350 hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w973356 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hZT
  have w426765 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ w081952 (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos w019127 κ, E.w472339]
    linarith
  have hc1 : 1 ≤ E.w229224 := by omega
  have w050328 : ∀ {b : w354910 L} {q : ℕ}, E.w323743 m b q → w733139 E.w E.sc E.w229224 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have w300820 : ∀ i, v780494 (fun o => E.w.w623945 1 (w042137 (X i) (D i)) o ≠
      E.w.w623945 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.w623945 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (w920300.v476373.w083247 (X i) (D i) (w262944 hXD i)
      (fun y => -w136914 (E.w.v072991 1) y) (w732326 := w989692 i) (fun δ => w065714 E δ)).2
    rw [w409670]
    refine le_trans (le_of_eq (w063112.w262259 fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < w388578 i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (w388578 i))
      have w280692 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have w751579 : ((w989692 i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ w388578 i := by exact_mod_cast hq i
      have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have w157548 : (Fintype.card E.w.D :  ℝ) * ((w989692 i : ℕ) : ℝ) / w388578 i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX w280692]
        nlinarith [mul_le_mul_of_nonneg_left w751579 w579870]
      exact le_trans w157548 (w545972       E hc1 w973356)
  have w800729 := w920300.v476373.w526637 E.ℛ (q := w388578) (q' := w989692) (q'' := w388578) (a := a) (a' := fun _ => s)
    w426765 hc1 (fun i => w050328 (haf i)) (fun i => w050328 (w827350 i)) hle (fun i => (haf i).2.2.2.2) (fun i => (w827350 i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => w042137 (X i) (D i)) hXD (w490333 hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) w300820
  have he1 : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w735590 : 0 < E.sc.T := by linarith
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos w019127 k) (pow_le_pow_left₀ w019127.le w973356 k)
  calc _ ≤ _ := E.S.res.w429674 _ _
    _ ≤ _ := w800729
    _ ≤ _ := w251178

end w621177

end w920300.w541013

end
