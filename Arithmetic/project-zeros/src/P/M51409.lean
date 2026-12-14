module

public import P.M18967

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

namespace w907395

variable (S : w907395 𝔏 X)

theorem w896518 {n : X} (hn : n ∈ S.w053045) {y z : w560912 𝔏} (hy : w106374 y) (hz : w106374 z)
    (hzb : w636320 z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.w316019 n y z := by
  set s := y ⊞₂ z with w333378
  have w890153 : w106374 s := by
    have h1 := w903466.w828581 (w560912.const (1 : ℝ) : w560912 𝔏) y z
    have h2 := w903466.w828581 (w560912.const (-1 : ℝ) : w560912 𝔏) y z
    simp only [w560912.w120078] at h1 h2
    unfold w106374 at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.w053045 := S.w964012 n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.w107474 n hn s w890153
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have w181890 := S.w450948 n hn s z w890153 hz
  have w240261 : dist s z = w225675 y := by
    rw [w333378, w903466.w661912, dist_comm]
    exact w903466.w809199 z y
  have w336925 : dist y s = w225675 z := by
    rw [w333378]
    exact w903466.w809199 y z
  have w457901 := S.w263376 n hn y s hy w890153
  have hsq := w903466.v758105 y s
  have hnb : w225675 s ^ 2 = w225675 y ^ 2 + w225675 z ^ 2 + 2 * w530770 y z := w903466.w909958 y z
  have w040538 : dist (S.R n s) (S.R n z) ^ 2 ≤ w225675 y ^ 2 := by
    rw [← w240261]
    gcongr
  rw [w336925] at hsq
  unfold w316019 w464261
  linarith

end w907395

end w920300.w196431
