module
public import P.M09036
public import P.M76719
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

theorem w251056 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : w416668 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.w819806 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.w514595 sc β q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w β sc g T' hT w251178 hW hG hτ w665466 a q _ ha w408410 hle w046396 hq
  have w879478 : 100 ≤ T' := sc.w487912.trans hT
  have w857782 : 1 ≤ T' := by linarith
  have w404670 : 0 < T' := by linarith
  obtain ⟨⟨hK, w491383, w971392, hlo, hΛ, -, -, -⟩, w875379, w916902⟩ := id hW
  have w195375 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le w971392
  have w813904 : 1 < g.β * T' := by nlinarith
  have w300150 : 0 < g.β * T' := by linarith
  have w816214 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
  have w485854 : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ w857782 (by omega)
  have w231552 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375.le) _
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  have w958299 : (Fintype.card w.D : ℝ) ≤ T' := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans w916902)
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have w563214 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have w142431 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left w563214 w110546) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P hP).2
  have w827815 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105.trans hT, w487912 := w879478,
      w935568 := le_rfl, w126749 := inv_pos.2 w404670, w174030 := (one_div T').ge, w282656 := by positivity,
      w840497 := le_rfl, w659948 := w827815 }
  have hW' : w.w819806 cH sc' g sc'.T := (w178017.w819806.w635123 w hW w857782 (by omega) : w.w819806 cH sc g T')
  have w171581 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left w816214 (pow_nonneg hY _)).trans w046396
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := (Real.log_le_iff_le_exp w190203).1 (w142431.trans hT)
  obtain ⟨J⟩ := hH w β sc' g hW' a q ha w408410 hle w171581 hq'
  have hR : T' ^ cH ≤ sc.G := w485854.trans (w231552.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ w195375.le (by omega)) (w485854) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  obtain ⟨J', -⟩ := w178017.w223076.mono w J hR hB he hτ' he
  have w123472 : w.w231743 sc.ω := w178017.w183439.w131364 w w875379
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro m μ hμ
    obtain ⟨i, hi, w494011⟩ : ∃ i < g.K, μ ∈ g.w158275 i := by
      by_contra w713276
      push Not at w713276
      exact hμ (w408410.2 m μ w713276)
    obtain ⟨w353163, w592289⟩ := w494011
    have hη := g.w890138
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := w592289
      _ ≤ g.β * T' := by gcongr; exact e2.trans w491383
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ w813904 (by omega)
      _ ≤ sc.lo := hlo
  have w441161 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q := by
    have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
    have w814361 : 0 < g.β := by linarith
    have w967713 : 10 ≤ g.β * T' := by nlinarith
    have w754179 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * T' * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) w814361.le
        _ = 10 * (g.β * T') := by ring
        _ ≤ (g.β * T') * (g.β * T') := mul_le_mul_of_nonneg_right w967713 w300150.le
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul w665466 w046396 (by positivity) sc.w282656.le
  exact ⟨{ tow223076 := J', w131364 := w123472, w321324 := ha, le_one := hle, supp := hsupp, «hat» := w441161,
            w221366 := hq }⟩

end w883580.Field.v690086
