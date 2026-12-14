module

public import P.M95856
public import P.M09036
public import P.M43525

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v940478 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.w368455 (E.w646443 - E.m₁)) → i + E.m₁ < E.w646443 → f ≤ r →
      w668408 E.w E.sc m q → E.w450967 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i f)) q X) (E.S.v885041 (E.v911147 σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * w225675 (E.ℛ.w293067 (E.v500975 (w637528 τ i f)) q X) * w225675 (E.v911147 σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ i f)) q X)
          (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w807316 σ r (E.w889942 (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := w530938 hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr w677183 hmn hσ w492202 w732630 hst w468448 hi hf hadm w910240 hq hX
  have w053036 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have w265257 : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := w910240.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos w265257 w053036).ne'⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨w220291, hXs⟩ := w951336 (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have w625586 : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have w860464 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.w958371 :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, w220291 := w220291,
      q₁_eq := rfl, w392930 := hM1, w562341 := h1, r_le := hr, w032480 := w677183, m_le_n := hmn,
      w208730 := hσ, w364546 := w492202, w871329 := w732630, w500236 := hst, w638398 := w468448, w431157 := hi, w079639 := hf,
      adm := hadm, side := w910240, w213170 := hq, w405995 := hXs }
  exact hc E hE F (Nat.le_ceil x) w625586

end w920300.w541013

end
