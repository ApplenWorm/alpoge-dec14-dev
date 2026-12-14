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

theorem w068551 {n : X} (hn : n ∈ S.w053045) {y z : w560912 𝔏} (hy : w106374 y) (hz : w106374 z)
    (hzb : w636320 z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.w464261 n y m + S.w464261 n z m - dist n m ^ 2 / (2 * t) - S.w316019 n y (t • z) ≤
      S.w464261 n (y ⊞₂ z) m := by
  have w733085 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : w106374 (y ⊞₂ z) := by
    unfold w106374 at *
    rw [w560912.w115079, hy, hz, add_zero]
  have w285409 : w106374 (t • z) := w721383 hz t
  have w249481 : n ∈ S.Z := S.w270493 hn
  have w903077 : S.R n (t • z) ∈ S.Z := S.w107474 n hn _ w285409
  have h2 := S.w263376 n hn (y ⊞₂ z) (t • z) hs w285409
  rw [w903466.w659468] at h2
  have h3 := S.cmp n hn m hm (t • z) w285409
  rw [S.w110835 m hm t z hz, S.w110835 n w249481 t z hz, w903466.w889675, dist_comm m n] at h3
  have h4 := S.w200129 m hm (S.R n (t • z)) w903077 y (y ⊞₂ z) hy hs
  rw [w903466.w809199] at h4
  have w110434 := le_trans (le_abs_self _) h4
  have w911673 : w530770 (y ⊞₂ z) z = w225675 z ^ 2 + w530770 y z := by
    have e1 := w903466.v758105 z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = w225675 y := by
      rw [w903466.w661912]
      exact w903466.w809199 z y
    have w694113 := w903466.w909958 y z
    rw [e2] at e1
    rw [w903466.w044525 (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have w571516 : w225675 z * D ≤ D ^ 2 / (2 * t) + t * w225675 z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * w225675 z ^ 2 / 2 - w225675 z * D = (D - t * w225675 z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * w225675 z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * w225675 z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * w225675 z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * w225675 z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * w225675 z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have w608075 : (t : ℝ) * w530770 (y ⊞₂ z) z = t * w225675 z ^ 2 + t * w530770 y z := by
    rw [w911673]
    ring
  unfold w464261 w316019 w464261
  rw [w903466.w659468]
  linarith

end w907395

end w920300.w196431
