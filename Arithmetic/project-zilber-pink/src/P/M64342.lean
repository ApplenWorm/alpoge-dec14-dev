module
public import P.M98476
public import P.M91050
public import P.M34458
public import P.M32419
public import P.M74183
public import P.M68071
public import P.M01722
public import P.M50030
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w044571
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w077510 (w : w178017 L) (p : v921748 L) {T : ℝ} {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383]
    [Fintype w700772] (X : w131897 → w778835 w.D N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772) (w029736 : w369767 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T)
    (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (U : w131897 → 𝓞 L) (hU : w704569 U T₁) :
    ∃ w760178 : w036615, w225675 (w760178.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).w420401 (w760178.top w.W) ⊞₂ (w.res p).w420401 (w760178.v480196 w.W) = 0 ∧
      ∀ u : 𝓞 L, w369767 (fun o => (w.w425505 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).w420401 (w851296 w.W T₁) ⊞₂ (w.res p).w420401 (w851296 w.W fun o => (w.w425505 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).w420401 (w760178.top w.W) := by
  classical
  obtain ⟨w760178, w421561, -⟩ := w369767.w503276 w029736 (v724198.w873154 w029736.1)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have w404670 : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨w760178, ?_, ?_, ?_⟩
  · rw [w036615.Is.top w421561, w761826 w029736.1]
    refine (w883580.w340130 w029736.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (w778835 w.D N × w743383 × w700772)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [w404670]
    · have w070265 : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos w128625 _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (w778835 w.D N × w743383 × w700772) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.w024311]
        push_cast
        have w694113 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [w694113]
        have w860464 : (0 : ℝ) ≤ (Fintype.card w700772 : ℝ) := by positivity
        exact mul_le_mul w070265 (mul_le_mul w796717 w882960 w860464 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (w778835 w.D N × w743383 × w700772)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.tov166225.w420401 p (w760178.top w.W) ⊞₂ w.tov166225.w420401 p (w760178.v480196 w.W) = 0
    rw [w993584.w459508, w993584.w516407, w903466.w661912]
    exact w352282.v431133 w760178
  · intro u
    have hE : w369767 (v908891 (fun o => (X o, T₀ o)) T₁) :=
      w063112.w523873 w029736 (Equiv.prodAssoc (w778835 w.D N) w743383 w700772).symm
    obtain ⟨w076856, w857782, hind⟩ := w250976.1 hE
    let f : w700772 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : w700772 → (w778835 w.D N × w743383) ≃ (w778835 w.D N × w743383) := fun t =>
      (Equiv.addRight (w909024 (w.v072991 1) N (u * f t))).prodCongr (Equiv.refl w743383)
    obtain ⟨w388665, w413901⟩ := Indep.w381272 w076856 hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.w425505 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, w178017.w425505, w251105, hf o]
    rw [hY] at w388665 w413901
    refine ⟨w388665, ?_⟩
    show w.tov166225.w420401 p (w851296 w.W T₁) ⊞₂ w.tov166225.w420401 p (w851296 w.W fun o => (w.w425505 1 X (fun o => u * U o) o, T₀ o)) =
      w.tov166225.w420401 p (w760178.top w.W)
    rw [w993584.w405871 _ p w857782.1, w993584.w405871 _ p w388665.1, w036615.Is.top w421561, w993584.w405871 _ p w029736.1,
      ← (w878789 (W := w.A.res p.1.P) w413901.symm).1]
    apply w715882
    · intro o o' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [w178017.w425505, w251105, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [w178017.w425505, w251105, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end w883580.Field.v690086.w044571
