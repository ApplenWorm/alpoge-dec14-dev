module
public import P.M44901
public import P.M10947

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086
open w357961 w883580

theorem w067703 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g → ∃ sc' : w816080,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.w451918 c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g w333706 => ?_⟩
  obtain ⟨hR, -, w508159, w916902⟩ := w333706
  obtain ⟨⟨he, hτ⟩, hK, w354342, w874779, w691213, w613119, hlo, w223238, hY⟩ := hR
  have w532320 : k ≠ 0 := by omega
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ w857782 h
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w814361 : (0 : ℝ) < g.β := g.w751549
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w464507 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ w320978 h
  have w860707 : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have w236722 : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono w860707
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := w236722.trans w874779
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) w874779
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ w195375 w532320
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := w464507 w860707
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ w195375 (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := w464507 (by nlinarith)
  have w630199 : sc.T ≤ sc.T ^ k := le_self_pow₀ w857782 w532320
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ w857782)
  have w966046 : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have w029736 : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ w857782) (by omega)
  have he0 : 0 < sc.e := sc.w126749
  have w736210 : 0 ≤ sc.G := le_trans (by linarith [sc.w487912]) sc.w935568
  have w056306 : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos w404670 _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ w056306 he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have w593132 : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) w195375
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) w857782]) (by omega)
  have w239805 : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans w613119
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.w659948
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105.trans w630199,
      w487912 := sc.w487912.trans w630199, w935568 := w593132, w126749 := inv_pos.mpr w966046,
      w174030 := by rw [one_div]; exact inv_anti₀ (by positivity) w029736, w282656 := inv_pos.mpr w814361,
      w840497 := w239805, w659948 := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ w966046 w236722
  have hW : w386538 c₁ sc' g sc'.T :=
    ⟨hK.trans w630199, w354342.trans w630199, h1, h4.trans w691213, h4.trans w613119, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := w223238 P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, w178017.w183439.mono w hζ w508159, w916902.trans w630199⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have w822548 : (sc.T ^ k) ^ c₁ ≠ 0 := w966046.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end w883580.Field.v690086
