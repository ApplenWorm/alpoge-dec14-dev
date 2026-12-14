import P.M57774
import P.M01878
import P.M73395
import P.M96529
import P.M80863
import P.M02744

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype w595962 w277889 w242173.K
open scoped Nat

namespace w843218

variable {H : ℕ → ℕ} {b n x : ℕ} (h : w767388 H)
include h

theorem w296555 (hx : x ≤ H^[n] b) : w410792 x ≤ H^[n + 30] b := by
  unfold w410792
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w439130.w276051.w991617.w574652 h (by decide) (by omega)
    | apply w439130.w276051.w991617.w087202 h | apply w439130.w276051.w991617.w726569 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w570959 (hx : x ≤ H^[n] b) : w023460 x ≤ H^[n + 32] b := by
  unfold w023460
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply w296555 h | apply w439130.w276051.w991617.w726569 h
    | apply h.v707039 | apply h.v904578

end w843218

theorem w455292 : w843218 := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr w670458 τ hτ
  obtain ⟨S, _, X, hA, decay, w865349, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have w140021 : M ≠ 0 := by
    have : 0 < w493923 g := by
      unfold w493923
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := w865349 r hr
  obtain ⟨s', w005195, w474137, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' w005195 w474137
  have w713276 : X.form s' w005195 j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) w713276 this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 w140021 h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (w529675 (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have w919816 : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.w019347 hA (decay χ hχ) (w865349 r hr) w919816 card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, w360781 hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (w023460 (w421983 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.v904578 (w439130.w276051.w991617.w574652 g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.w016201 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.v904578 (g₀.v049081 (w439130.w276051.w991617.w574652 g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.w016201 2 _)))
        (g₀.v707039 ((by omega : e ≤ g + M + k + A + e).trans (g₀.w016201 2 _))
          (w439130.w276051.w991617.w574652 g₀ (by norm_num) (by norm_num)))
    have a₄ := w439130.w276051.w991617.w577265 g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (w843218.w570959 g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (w023460 (w421983 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end w439130.w611278.w960669
