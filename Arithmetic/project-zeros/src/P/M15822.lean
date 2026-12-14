module

public import P.M86188

@[expose] public section

noncomputable section

namespace w920300.w196431.w559557

open w357961 w357961.w903466 w357961.w080701 w920300.w196431
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

theorem w174561 {p q : w560912 𝔏} (hp : w106374 p) (hq : w106374 q) : w106374 (p ⊞₂ q) := by
  have h1 := w903466.w828581 (w560912.const (1 : ℝ) : w560912 𝔏) p q
  have h2 := w903466.w828581 (w560912.const (-1 : ℝ) : w560912 𝔏) p q
  simp only [w560912.w120078] at h1 h2
  unfold w106374 at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem w342624 (x y : w560912 𝔏) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h1 : dist (x ⊞₂ y) x = w225675 y := by
    rw [dist_comm]
    exact w903466.w809199 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + w225675 y
  linarith

theorem w717739 (S : w907395 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.w053045) {y y' x : w560912 𝔏} (hy : w106374 y)
    (hy' : w106374 y') (hx : w106374 x) :
    |S.w464261 Λ y (S.R Λ x) - S.w464261 Λ y' (S.R Λ x)| ≤ dist y y' * w225675 x := by
  have hm := S.w107474 Λ hΛ x hx
  have h := S.w200129 _ hm _ (S.w270493 hΛ) y y' hy hy'
  rw [S.w399060 Λ hΛ x hx] at h
  have e : S.w464261 Λ y (S.R Λ x) - S.w464261 Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold w907395.w464261
    ring
  rw [e]
  exact h

theorem w979168 (S : w907395 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.w053045) {y x x' : w560912 𝔏} (hy : w106374 y)
    (hx : w106374 x) (hx' : w106374 x') :
    |S.w464261 Λ y (S.R Λ x) - S.w464261 Λ y (S.R Λ x')| ≤ w225675 y * dist x x' := by
  have hm := S.w107474 Λ hΛ x hx
  have hm' := S.w107474 Λ hΛ x' hx'
  have h := S.w200129 _ hm _ hm' y 0 hy w560912.w745794
  rw [S.w384365 _ hm, S.w384365 _ hm', sub_zero, sub_zero] at h
  have hd := S.w450948 Λ hΛ x x' hx hx'
  have e : S.w464261 Λ y (S.R Λ x) - S.w464261 Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold w907395.w464261
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem w104453 (S : w907395 𝔏 X) {w668408 : Set (w560912 𝔏)} {Y : Finset (w560912 𝔏)}
    {P : Finset (w560912 𝔏 × w560912 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.w053045)
    (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r) (w057948 : w600472 Y r' κ w668408) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : w560912 𝔏} (w020695 : A • u₀ ∈ Y) (w407711 : w106374 u₀) (hu₁ : w106374 u₁)
    (hz₁ : w106374 z₁) (hw₁ : w106374 w₁) (hz₂ : z₂ ∈ w668408) (hw₂ : w106374 w₂) (w008307 : A • w₂ ∈ w668408)
    (hdu : dist u₁ u₀ ≤ θ) (w441784 : dist z₁ z₂ ≤ θ) (w959680 : dist w₁ w₂ ≤ θ) (w247376 : w225675 u₀ ≤ ρ)
    (hnz : w225675 z₁ ≤ ρ) (w653346 : w225675 w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.w464261 Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.w464261 Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (w903466.w603083 _).trans w247376
  have hA : (0 : ℝ) ≤ A := A.2
  have w863834 : w106374 z₂ := (w057948 z₂ hz₂).1
  have ha₁ : w106374 (A • (u₁ ⊞₂ w₁)) := w907395.w721383 (w174561 hu₁ hw₁) A
  have hb₁ : w106374 (A • (u₀ ⊞₂ w₂)) := w907395.w721383 (w174561 w407711 hw₂) A
  have hc₁ : w106374 (A • w₁) := w907395.w721383 hw₁ A
  have hc₂ : w106374 (A • w₂) := w907395.w721383 hw₂ A
  have w572591 : w225675 u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at w247376
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have w841157 : w225675 z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at w441784
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have w408895 : w225675 (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [w903466.w889675]
    exact mul_le_mul_of_nonneg_left (by linarith [w342624 u₁ w₁]) hA
  have w941842 : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left ((w903466.w933315 _ _ _ _).trans (by linarith)) hA
  have hnc : w225675 (A • w₁) ≤ A * ρ := by
    rw [w903466.w889675]
    exact mul_le_mul_of_nonneg_left w653346 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left w959680 hA
  have w459039 : dist z₁ z₂ * w225675 (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul w441784 w408895 (w903466.w603083 _) hθ
  have w367924 : w225675 z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul w841157 w941842 dist_nonneg (by linarith)
  have w931733 : dist z₁ z₂ * w225675 (A • w₁) ≤ θ * (A * ρ) := mul_le_mul w441784 hnc (w903466.w603083 _) hθ
  have w421781 : w225675 z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul w841157 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have w926895 := w717739 S hΛ hz₁ w863834 ha₁
  have E2 := w979168 S hΛ w863834 ha₁ hb₁
  have w209888 := w717739 S hΛ hz₁ w863834 hc₁
  have w608183 := w979168 S hΛ w863834 hc₁ hc₂
  have w551031 := w907395.v240138.drop S hΛ hst hL w057948 w020695 w407711 hz₂ hw₂ w008307 he hκ
  rw [abs_le] at w926895 E2 w209888 w608183 w551031 ⊢
  constructor <;> linarith [w926895.1, w926895.2, E2.1, E2.2, w209888.1, w209888.2, w608183.1, w608183.2, w551031.1, w551031.2]

end w920300.w196431.w559557
