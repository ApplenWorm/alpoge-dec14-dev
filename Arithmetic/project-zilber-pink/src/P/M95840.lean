module
public import P.M43750
import P.M50030
import P.M05796
import P.M12591
import P.M98436
import P.M00286
import P.M19182
import P.M69694

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w580004
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w108367 (sc : w816080) {X : ℝ} (w966046 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans w743664
  have hΛ := sc.w659948
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have w368510 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have w560478 : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right w966046 w368510).trans hX
  have w816346 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have w166399 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 w166399
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem w783975 (w : w178017 L) {sc : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (w763903 : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, w849085 sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.w223076 sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.w223076 sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.w231743 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, w131897 → w778835 w.D (q₁ i)) (w641926 : ∀ i ∈ s₁, w369767 (Z₁ i))
    (Z₂ : ∀ j, w131897 → w778835 w.D (q₂ j)) (w369588 : ∀ j ∈ s₂, w369767 (Z₂ j)) (V : ν → w131897 → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.w623945 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.w623945 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (w681963 : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.w809109 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.w937997 sc a V ((w381257 s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ w381257 s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i w554030 _ _
  clear w554030
  classical
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have hc0 : 0 ≤ w.w809109 := by linarith
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w216236 : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, w423438⟩ : ∃ K : ℝ, K = w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [w423438]; positivity
  have w690640 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le w271105 (by linarith)
  have w076243 : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left w690640 w128625.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.w809109 * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 w216236.le
      _ ≤ (w.w809109 * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 w216236.le
      _ = K := by rw [w423438]; ring
  have w619423 : 100 * K ≤ sc.G := by
    obtain ⟨Y, w850221⟩ : ∃ Y : ℝ, Y = w.w809109 * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have w722820 : 1 ≤ Y := by
      rw [w850221]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have w289126 : K ≤ Y * G₀ := by
      rw [w423438, w850221]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.w809109 * (N : ℝ) ^ 2 * sc.T ≤ w.w809109 * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 w216236.le
    have e2 : (50 * w.w809109 * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [w850221]; ring
    rw [e2] at hG
    have w294601 : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) w722820
    have h3 := mul_le_mul_of_nonneg_right w294601 w216236.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have w039175 : 50 * w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [w423438]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have w402971 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le w271105
  have w254653 : e₀ ≤ 1 := by linarith
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [w677583]; positivity
  have w578794 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [w677583]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul w271105 (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) w128625.le
    rw [w677583]; linarith
  have w109726 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have w262360 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have w160814 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log w128625 hN'
        _ = sc.T := Real.log_exp _
    have w911673 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos w109726
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) w128625).ne' (div_pos w216236 he₀).ne',
            Real.log_mul (by norm_num) w128625.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨w435135, w842274⟩ : ∃ w435135 : ℝ, w435135 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← w842274] at w262360 hL
  obtain ⟨w384056, w306446⟩ : ∃ w384056 : ℝ, w384056 = N * G₀ + w.w809109 * N * S * w435135 := ⟨_, rfl⟩
  have w862524 : S * w435135 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul w578794 hL w262360 (by positivity)
  have w380180 : 0 ≤ w.w809109 * N * (S * w435135) := mul_nonneg (by positivity) (mul_nonneg hS0 w262360)
  have w380042 : 0 ≤ w384056 := by
    rw [w306446]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.w809109 * N * S * w435135 = w.w809109 * N * (S * w435135) := by ring
    linarith
  have w786781 : w384056 ≤ 10 * K := by
    have h1 : w.w809109 * (N : ℝ) * (S * w435135) ≤ w.w809109 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left w862524 (by positivity)
    have h5 : w.w809109 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [w423438]; ring
    have w911673 : w.w809109 * N * S * w435135 = w.w809109 * N * (S * w435135) := by ring
    rw [w306446, w911673]
    linarith
  have w914767 : 0 ≤ sc.G := by linarith
  have w794900 : w384056 ≤ sc.G := by linarith
  have w903318 : S ≤ sc.G := by linarith
  have w729139 : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right w128625.le hG₀
    linarith
  have w982931 : w.w809109 ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w271105) (by linarith)) hG₀
    have e : K = w.w809109 * (N ^ 2 * sc.T * G₀) := by rw [w423438]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have w382075 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have w424689 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← w842274, ← w306446]
    refine w108367 sc (by positivity) ?_
    have w360284 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) w729139 3
    have w231935 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul w903318 w360284 (by positivity) w914767
    have w049770 : S * N ^ 3 * w384056 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul w231935 w794900 w380042 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul w382075 w049770 (by positivity) w914767
    have w816346 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * w384056) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨w419787, w203804⟩ := w.w250156 s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).w252960 _ (w641926 i hi)).v463997) (fun i hi => (J₁ i).approx _ (w641926 i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ w254653 (by positivity) w677583 w424689
  obtain ⟨w184318, w601527⟩ := w.w250156 s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).w252960 _ (w369588 j hj)).v463997) (fun j hj => (J₂ j).approx _ (w369588 j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ w254653 (by positivity) w677583 w424689
  simp only [one_smul] at w419787 w203804 w184318 w601527
  rw [← w842274, ← w306446] at w419787 w184318
  have hm₁ := w.w648343 s₁ _ fun i hi => ((J₁ i).w252960 _ (w641926 i hi)).v463997
  have hm₂ := w.w648343 s₂ _ fun j hj => ((J₂ j).w252960 _ (w369588 j hj)).v463997
  set x₁ := w381257 s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := w381257 s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have w739633 : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have w641218 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨w649985, w862787⟩ : ∃ w649985 : ℝ, w649985 = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have w305896 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le w271105 hG₀
  have w225207 : w649985 ≤ 16 * (N * G₀) := by rw [w862787]; linarith
  have w416093 : 0 < w649985 := by rw [w862787]; linarith
  obtain ⟨w460973, w544084⟩ : ∃ w460973 : ℝ, w460973 = Real.log (2 * w649985 / (20 * N * e₀)) := ⟨_, rfl⟩
  have w411238 : 0 ≤ w460973 := by
    rw [w544084]
    exact Real.log_nonneg (by rw [le_div_iff₀ w641218]; linarith)
  have w038097 : w460973 ≤ 2 * sc.T := by
    have w379370 : 2 * w649985 / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ w641218]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * w649985 / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) w379370
    rw [Real.log_mul (by norm_num) (div_pos w216236 he₀).ne'] at hl
    rw [w544084]; linarith
  obtain ⟨w643057, w912093⟩ : ∃ w643057 : ℝ, w643057 = 2 * w384056 + w.w809109 * 2 * w649985 * w460973 := ⟨_, rfl⟩
  have w162993 : w.w809109 * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right w128625.le w271105
    rw [w423438]
    have h2 : w.w809109 * N * sc.T * G₀ = (N : ℝ) * (w.w809109 * sc.T * G₀) := by ring
    have h3 : w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.w809109 * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have w488405 : 0 ≤ w643057 := by rw [w912093]; positivity
  have w313461 : w643057 ≤ sc.G := by
    have h1 : w.w809109 * 2 * w649985 * w460973 ≤ w.w809109 * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have w009678 : 0 ≤ w.w809109 * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left w225207 w009678) w038097 w411238 (by positivity)
    have e : w.w809109 * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.w809109 * N * sc.T * G₀) := by ring
    rw [w912093]; linarith
  have w366179 : 2 * w649985 ≤ sc.G := by linarith
  have w760597 : (Fintype.card w.D : ℝ) * (8 * w649985 * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * w384056 +
      w.w809109 * ((2 : ℕ) : ℝ) * w649985 * Real.log (2 * w649985 / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← w544084, ← w912093]
    refine w108367 sc (by positivity) ?_
    have hSB : w649985 * w643057 ≤ sc.G * sc.G := mul_le_mul (by linarith) w313461 w488405 w914767
    have hX : (Fintype.card w.D : ℝ) * (w649985 * w643057) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul w382075 hSB (by positivity) w914767
    have w626430 : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * w649985 * 2 ^ 3 * w643057) = 64 * ((Fintype.card w.D : ℝ) * (w649985 * w643057)) := by ring
    rw [e1]
    have w816346 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have w236505 : w649985 = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [w862787]; norm_num
  obtain ⟨w626069, w008207⟩ := w.w250156 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := w384056) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [w419787, w184318])
    (fun _ _ => le_rfl) (by linarith) w380042 w641218 w739633 (by positivity) w236505 w760597
  simp only [one_smul] at w626069 w008207
  have w046396 : (w381257 Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [w352282.w540025]; rfl
  rw [w046396] at w626069
  refine ⟨?_, w178017.v090508.mono w w626069 w366179 (by push_cast; rw [← w544084]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.w648343 (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [w046396] at h
  have w774615 := v052466.w600634 (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 (e₁ i).2) (Z₁ i o)) →
      dist (w.v040221 P ((J₁ i).Y (Z₁ i))) (w.v886128.v439092 P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (w641926 i hi)
  have w552180 := v052466.w600634 (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 (e₂ j).2) (Z₂ j o)) →
      dist (w.v040221 P ((J₂ j).Y (Z₂ j))) (w.v886128.v439092 P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (w369588 j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at w774615 w552180
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have w531659 : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w774615 w552180)
    (v052466.w953472.v873474 (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w203804 w601527) w008207)) w531659 ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have w413653 : ∀ i, w369767 (E i) := fun i => w883580.w684230 hE.1 i
  have w247519 : ∀ i ∈ s₁, v780494 (fun o => E (e₁ i) o ≠ w.w293067 P sc.n (w136914 (w.v072991 (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.w293067 P sc.n) (w.w453859 (e₁ i).2 (Z₁ i) o)
  have w340789 : ∀ j ∈ s₂, v780494 (fun o => E (e₂ j) o ≠ w.w293067 P sc.n (w136914 (w.v072991 (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.w293067 P sc.n) (w.w453859 (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, w849085 sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact w883580.Cone.w158941.w797619 sc.n
  have ha₂ : ∀ α, w849085 sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact w883580.Cone.w158941.w797619 sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact w763903 i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have w107377 : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) =
      (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a₁ i) (E i)) ⊞₂
        w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := w883580.w178017.w422331 w.v886128 P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (b i) (E i)) = 0 := fun b =>
        w352282.w131576 fun i _ => by simp [w883580.w178017.v439092, h7]
      rw [hz, hz, hz, w360789]
  have hT₁ : (w381257 s₁ fun i => w.v886128.v439092 P sc.n (a (e₁ i)) (E (e₁ i))) =
      w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a₁ i) (E i) :=
    (w352282.w660159 fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.w951617 P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (w381257 s₂ fun j => w.v886128.v439092 P sc.n (a (e₂ j)) (E (e₂ j))) =
      w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a₂ i) (E i) :=
    (w352282.w660159 fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.w951617 P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := w381257 s₁ fun i => w.v886128.v439092 P sc.n (a (e₁ i)) (E (e₁ i)) with w402479
  set T₂ := w381257 s₂ fun j => w.v886128.v439092 P sc.n (a (e₂ j)) (E (e₂ j)) with w452995
  have hfin : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [w107377, ← hT₁, ← hT₂]
  have hd₁ : dist (w.v040221 P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.v040221 P x₁) T₁ ≤ dist (w.v040221 P x₁) (w381257 s₁ fun i => w.v040221 P ((J₁ i).Y (Z₁ i))) +
          dist (w381257 s₁ fun i => w.v040221 P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.v040221 P ((J₁ i).Y (Z₁ i))) (w.v886128.v439092 P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (w121177 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨w413653 (e₁ i), w247519 i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.v040221 P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.v040221 P x₂) T₂ ≤ dist (w.v040221 P x₂) (w381257 s₂ fun j => w.v040221 P ((J₂ j).Y (Z₂ j))) +
          dist (w381257 s₂ fun j => w.v040221 P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.v040221 P ((J₂ j).Y (Z₂ j))) (w.v886128.v439092 P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (w121177 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨w413653 (e₂ j), w340789 j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have w286148 : dist (w.v040221 P (x₁ ⊞₂ x₂)) (w.v040221 P x₁ ⊞₂ w.v040221 P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [w046396, w352282.w540025] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := w933315 (w.v040221 P x₁) (w.v040221 P x₂) T₁ T₂
  have h4 := dist_triangle (w.v040221 P (x₁ ⊞₂ x₂)) (w.v040221 P x₁ ⊞₂ w.v040221 P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.v040221 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [w286148, hd₁, hd₂, h3, h4, hcard, w681963, hNe]
  calc _ = dist (w.v040221 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.v040221 P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end w883580.Field.v690086.w580004
