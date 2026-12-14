module
public import P.M67883
public import P.M09036
public import P.M30483
public import P.M42796
public import P.M76719
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w855933 {g : w566519} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.w616240 a) : (w477810 g T).w616240 a := by
  obtain ⟨h1, h2⟩ := h
  have w821279 : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.w158275 i → μ ∉ g.w158275 j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.w890138.le)) g.w751549.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases w838541 : i < g.K
  · exact h1 m i w838541 μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.w158275 i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => w821279 (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem w569795 (hH : w416668 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : w178017 L) (sc sc₂ : w816080) (g : w566519), w.w451918 c sc g → sc.T⁻¹ ≤ g.η →
        w960510 w sc sc₂ g c₂ cF →
        ∃ sc₁ : w816080, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (w501155 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a →
            (w477810 g sc.T).w616240 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.w514595 sc₁ w501155 q a, ∀ X, w369767 X → w.v090508 (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, w944431⟩, -, ⟨-, w938120, w283902⟩, w938143, w368589, w043364⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, w874779, w691213, w613119, w962504, w223238, w931026⟩, -, w508159, w916902⟩ := hR
  obtain ⟨⟨-, hK2, w014620, -, w384177, -⟩, -⟩ := w043364
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w070093 : sc.T ≤ sc₂.T := by rw [w944431]; exact le_self_pow₀ w857782 (by norm_num)
  have w708391 : (100 : ℝ) ≤ sc₂.T := sc₂.w487912
  have w397994 : (1 : ℝ) ≤ sc₂.T := by linarith
  have w986333 : (0 : ℝ) < sc₂.T := by linarith
  have w683634 : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [w944431, ← pow_mul]
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w151029 : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le w874779
  have w814361 : (0 : ℝ) < g.β := g.w751549
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w835876 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le w195375 w397994
  have w977976 : (1 : ℝ) < g.β * sc₂.T := w151029.trans_le (le_mul_of_one_le_right w814361.le w397994)
  have w102417 : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, w944431]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
  have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [w683634]; exact pow_le_pow_right₀ w857782 (by omega)))
  have w492523 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ w397994 (by omega)).trans (le_mul_of_one_le_left (by positivity) w195375))
  have w133590 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ w986333 (le_self_pow₀ w397994 (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact w283902
  have w964179 : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (w102417 _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w320978 (by omega)
        _ ≤ sc.ω.Λ := w613119
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left w736210 sc.w126749 he1) 20
        _ ≤ sc.ω.Λ := sc.w659948
  obtain ⟨sc₁, w563930, w709795, w443357, w750563, w952356, w142746, w310858, w596979⟩ : ∃ sc₁ : w816080, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, w694196 := sc.w694196,
       w098468 := sc.w098468, w746105 := sc.w746105.trans w070093, w487912 := w708391, w935568 := w492523,
       w126749 := by positivity, w174030 := w133590, w282656 := sc₂.w282656, w840497 := hτ_le, w659948 := w964179 },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨w563930, w709795, w443357, w750563⟩, w952356, w142746, w310858, by rw [w310858]; exact he1, by rw [w596979]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [w596979, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w397994 (by norm_num)) w736210
        _ ≤ sc₂.G := w938143
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ w195375 (by omega)) (pow_le_pow_right₀ w397994 (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := w368589
  · have := w816080.w815338 sc₁
    rwa [w952356] at this
  intro w501155 a q _ ha w408410 hle w046396 hq
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (w916902.trans w070093))
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have w563214 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have w142431 : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left w563214 w110546) hq
  have w597482 : 0 ≤ sc.Y := by linarith [w816080.w581903 sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [w952356]; exact (Real.log_le_iff_le_exp w190203).1 w142431
  have w171581 : sc₁.Y ^ sc₁.n * ((w477810 g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [w750563, w709795, w952356]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w835876 (by omega)) (pow_nonneg w597482 _)) w046396
  have w179308 : sc₂.T ^ c ≤ sc.T ^ c' := by rw [w683634]; exact pow_le_pow_right₀ w857782 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) w179308
  have hW : w.w819806 c sc₁ (w477810 g sc.T) sc₁.T := by
    simp only [w178017.w819806, w386538, w952356, w443357, w563930, w750563]
    refine ⟨⟨hK2, w014620, w179308.trans w874779, (w102417 c).trans ((pow_le_pow_right₀ w320978 (by omega)).trans w691213),
      (w102417 c).trans ((pow_le_pow_right₀ w320978 (by omega)).trans w613119), w962504, ?_, w931026⟩,
      w178017.w183439.mono w hζ w508159, w916902.trans w070093⟩
    intro P hP
    obtain ⟨h1, h2⟩ := w223238 P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w w501155 sc₁ (w477810 g sc.T) hW a q (by rw [w709795]; exact ha) w408410 hle w171581 hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [w952356, w310858])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [w142746, w952356, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact w283902
  have w236722 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ w397994 (by omega)).trans (le_mul_of_one_le_left (by positivity) w195375)
  obtain ⟨w343999, w110550⟩ := w883580.Field.v690086.w178017.w223076.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [w952356, w596979]; exact le_max_of_le_right w236722)
    (by rw [w952356, w596979]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ w397994 (by omega)) w814361.le)) he hτ he
  obtain ⟨w349479, w536121⟩ := w883580.Field.v690086.w178017.w223076.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [w952356]; exact pow_le_pow_right₀ w397994 (by omega))
    (by rw [w952356]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w397994 (by omega)) w814361.le) he le_rfl he
  have w039493 : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact w384177
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, w494011⟩ : ∃ i < (w477810 g sc.T).K, μ ∈ (w477810 g sc.T).w158275 i := by
      by_contra w713276
      push_neg at w713276
      exact hμ (w408410.2 m μ w713276)
    obtain ⟨w353163, w592289⟩ := w494011
    rw [w443357]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
      calc (1 : ℝ) < g.β := w151029
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right w814361.le e1
        _ < μ := w353163
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := w592289
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.w890138.le)).trans w014620) w814361.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ w977976 (by omega)
        _ ≤ sc.lo := w039493
  have w441161 : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [w750563, w709795, w142746]
    have w754179 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have w967713 : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left w986333.le w195375
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right w967713 (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ w835876 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul w938120 w046396 (by positivity) sc₂.w282656.le
  refine ⟨{ tow223076 := w343999, w131364 := by rw [w563930]; exact w883580.Field.v690086.w178017.w183439.w131364 w w508159,
            w321324 := by rw [w709795]; exact ha, le_one := hle, supp := hsupp, «hat» := w441161,
            w221366 := by rw [w952356]; exact hq }, fun X hX => ?_⟩
  show w.v090508 (w343999.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [w110550, ← w536121]
  exact w349479.approx X hX

end w883580.Field.v690086.w993584
