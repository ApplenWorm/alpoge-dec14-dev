module

public import P.M92805
public import P.M78906
public import P.M66326
public import P.M24888
public import P.M19182
public import P.M52190
public import P.M92126
public import P.M99242

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem w938210 (w₀ : w178017 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : w178017 L) (sc : w816080) (h : ℝ),
      w.tov166225 = w₀.tov166225 ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → w108486 w c B x sc h') ∧
      ∀ g : w566519, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.w819806 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact w272450.w938210 L w₀ c c' hc

theorem w916090 {w : w178017 L} {c c' : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : w108486 w c B x sc h) : w108486 w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w462571 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) w462571
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans hs.w712866
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 hc
  have w417284 : 1 ≤ sc.G := w857782.trans sc.w935568
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.w487912, hs.n_eq, hs.w174030.trans hinv, hs.w669941, hs.w422166,
    w462571.trans hs.w712866, hp2.trans hs.w406919, hp2.trans hs.w659948, hs.w537392, ?_, hs.w272391, hs.w771002, hp2.trans hs.w919198,
    (pow_le_pow_right₀ w417284 hc).trans hs.w445622⟩, w883580.Field.v690086.w178017.w183439.mono w hinv hs.w294370, hs.w490487⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem w068338 (hH : w416668 L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.w819806 c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, w849085 sc.n (a τ)) → (∀ τ, g.w616240 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.w464112 sc q a) := by
  obtain ⟨cH, w069535⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g w251178 hW hG hτ w665466 a q _ ha w408410 hle w046396 w441161 hq
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨⟨hK, w491383, w971392, hlo, hΛ, -, -, -⟩, w875379, w916902⟩ := id hW
  have w195375 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le w971392
  have w813904 : 1 < g.β * sc.T := by nlinarith
  have w300150 : 0 < g.β * sc.T := by linarith
  have w816214 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
  have w485854 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ w857782 (by omega)
  have w231552 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375.le) _
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have w563214 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have w142431 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left w563214 w110546) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp w190203).1 w142431
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P hP).2
  have hW' : w.w819806 cH sc g sc.T := w178017.w819806.w635123 w hW w857782 (by omega)
  have w171581 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left w816214 (pow_nonneg hY _)).trans w046396
  have hR : sc.T ^ cH ≤ sc.G := w485854.trans (w231552.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ w195375.le (by omega)) w485854 (by positivity) (by positivity)
  have w123472 : w.w231743 sc.ω := w178017.w183439.w131364 w w875379
  have hsupp : ∀ w501155 m μ, a w501155 m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro w501155 m μ hμ
    obtain ⟨i, hi, w494011⟩ : ∃ i < g.K, μ ∈ g.w158275 i := by
      by_contra w713276
      push Not at w713276
      exact hμ ((w408410 w501155).2 m μ w713276)
    obtain ⟨w353163, w592289⟩ := w494011
    have hη := g.w890138
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := w592289
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans w491383
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ w813904 (by omega)
      _ ≤ sc.lo := hlo
  have w253013 : ∀ w501155 : L ≃ₐ[ℚ] L, Nonempty (w.w514595 sc w501155 q (a w501155)) := by
    intro w501155
    obtain ⟨J⟩ := w069535 w w501155 sc g hW' (a w501155) q (ha w501155) (w408410 w501155) (hle w501155) w171581 hq'
    obtain ⟨J', -⟩ := w178017.w223076.mono w J hR hB w251178 hτ w251178
    exact ⟨⟨J', w123472, ha w501155, hle w501155, hsupp w501155, w441161, hq⟩⟩
  exact ⟨fun w501155 => Classical.choice (w253013 w501155)⟩

theorem w739766 (g : w566519) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    w849085 m (w189047.w321324 (w189047.w225257 f) g.β g.η) ∧ g.w616240 (w189047.w321324 (w189047.w225257 f) g.β g.η) ∧
      ∀ j μ, w189047.w321324 (w189047.w225257 f) g.β g.η j μ ≤ 1 := by
  have hβ := g.w751549
  have hη := g.w890138
  have w276771 : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.w158275 i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, w566519.w158275, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have w922572 : ∀ i : ℕ, ∀ μ ∈ g.w158275 i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have w568735 : ∀ j (i : ℕ), ∀ μ ∈ g.w158275 i,
      w189047.w321324 (w189047.w225257 f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := w922572 i μ hμ
    have hc := (w276771 μ h0 i).1 hμ
    simp only [w189047.w321324, w189047.w225257, if_pos h0, hc, add_sub_cancel_right]
  have w400567 : ∀ j μ, (∀ i < g.K, μ ∉ g.w158275 i) → w189047.w321324 (w189047.w225257 f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold w189047.w321324 w189047.w225257
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have w029106 : f k ≠ 0 := by omega
      obtain ⟨w532320, w966832⟩ := hf k w029106
      have w999132 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg w532320
      refine hμ k.toNat (by omega) ((w276771 μ h0 k.toNat).2 ?_)
      rw [w999132, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => w400567 j μ hμ⟩, fun j μ => ?_⟩
  · unfold w189047.w321324 w189047.w225257
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold w189047.w321324 w189047.w225257
    split_ifs <;> simp
  · unfold w189047.w321324 w189047.w225257
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold w189047.w321324 w189047.w225257
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [w568735 j i μ hμ, w568735 j i μ' hμ']
  · unfold w189047.w321324 w189047.w225257
    split_ifs <;> simp

