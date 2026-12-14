module
public import P.M29038
public import P.M42304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

theorem w743235 (hW : w883580.w356041) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : w228431 n y) (hgy : w118923 p (w868153 U) (w908345 y U)) {η : w250134 p W.M} (hη : w769085 S n U Z v y η)
    {w : w250134 p W.M} (hw : w.w106031) {z₀ : W.M.F}
    (hz₀ : w530770 z₀ (w085783 S n (w908345 y U) Z v) ≤ w530770 (w628217.w220534 _ z₀) η) :
    w530770 η w ≤ w628217.v748064 (v617641.v749107 p (some v)) (z₀ ⊞₂ w085783 S n (w908345 y U) Z v) w -
      w628217.v748064 (v617641.v749107 p (some v)) z₀ w := by
  have hT : w192414 n (w908345 y U) := w925054.w786595 hy hU.measurableSet hUI
  have w342257 : w225675 (w085783 S n (w908345 y U) Z v) ^ 2 = w183652 p n (w908345 y U) (w908345 y U) := by
    rw [← w157749 S hT hT w512847 (some v)]
    show _ = w530770 (w085783 S n (w908345 y U) Z v) (w085783 S n (w908345 y U) Z v)
    unfold w530770
    rw [dist_self]
    ring
  have hN : w225675 (w085783 S n (w908345 y U) Z v) = w225675 η := by
    have e : w225675 (w085783 S n (w908345 y U) Z v) ^ 2 = w225675 η ^ 2 := w342257.trans hη.w803044.symm
    have h0 : 0 ≤ w225675 (w085783 S n (w908345 y U) Z v) := dist_nonneg
    have w918091 : 0 ≤ w225675 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have w046396 : w628217.v748064 (v617641.v749107 p (some v)) (w085783 S n (w908345 y U) Z v) η + w530770 (w628217.w220534 _ z₀) η ≤
      w628217.v748064 (v617641.v749107 p (some v)) (z₀ ⊞₂ w085783 S n (w908345 y U) Z v) η := by
    rw [w661912 z₀]
    exact w628217.w935685 (ξ := η) (s := v617641.v749107 p (some v)) (z := w085783 S n (w908345 y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have w423081 : w628217.v748064 (v617641.v749107 p (some v)) z₀ η ≤ w530770 z₀ (w085783 S n (w908345 y U) Z v) := by
    have := w628217.w863831 (ξ := η) (s := v617641.v749107 p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : w225675 η * w225675 η ≤ w628217.v748064 (v617641.v749107 p (some v)) (z₀ ⊞₂ w085783 S n (w908345 y U) Z v) η -
      w628217.v748064 (v617641.v749107 p (some v)) z₀ η := by
    have := hη.w803044
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ w085783 S n (w908345 y U) Z v) = w225675 η := by rw [w809199, hN]
  have w815496 := w628217.w743235 (ξ := η) (η := w) (s := v617641.v749107 p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ w085783 S n (w908345 y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at w815496
  rcases (dist_nonneg : 0 ≤ w225675 η).lt_or_eq with hpos | w579418
  · exact le_of_mul_le_mul_left w815496 hpos
  · have w458178 : η = 0 := dist_eq_zero.1 w579418.symm
    have w846707 : w085783 S n (w908345 y U) Z v = 0 := dist_eq_zero.1 (hN.trans w579418.symm)
    rw [w458178, w846707, w360789, sub_self]
    simp [w530770, w225675, dist_comm]

theorem w142343 (hW : w883580.w356041) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ v383305 p)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : w228431 n y) (hfy : w518834 p (w908345 y U)) (hgy : w118923 p (w868153 U) (w908345 y U)) {η : w250134 p W.M}
    (hη : w769085 S n U Z v y η) {w : w250134 p W.M} (hw : w.w106031) {z₀ : W.M.F}
    (hz₀ : w530770 z₀ (w541456 S n (w908345 y U) Z) ≤ w530770 (w628217.w220534 _ z₀) η) :
    w530770 η w ≤ w628217.v748064 OnePoint.infty (z₀ ⊞₂ w541456 S n (w908345 y U) Z) w - w628217.v748064 OnePoint.infty z₀ w := by
  have hT : w192414 n (w908345 y U) := w925054.w786595 hy hU.measurableSet hUI
  have w342257 : w225675 (w541456 S n (w908345 y U) Z) ^ 2 = w183652 p n (w908345 y U) (w908345 y U) := by
    rw [← w157749 S hT hT w512847 none]
    show _ = w530770 (w541456 S n (w908345 y U) Z) (w541456 S n (w908345 y U) Z)
    unfold w530770
    rw [dist_self]
    ring
  have hN : w225675 (w541456 S n (w908345 y U) Z) = w225675 η := by
    have e : w225675 (w541456 S n (w908345 y U) Z) ^ 2 = w225675 η ^ 2 := w342257.trans hη.w803044.symm
    have h0 : 0 ≤ w225675 (w541456 S n (w908345 y U) Z) := dist_nonneg
    have w918091 : 0 ≤ w225675 η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have w046396 : w628217.v748064 (OnePoint.infty) (w541456 S n (w908345 y U) Z) η + w530770 (w628217.w220534 _ z₀) η ≤
      w628217.v748064 (OnePoint.infty) (z₀ ⊞₂ w541456 S n (w908345 y U) Z) η := by
    rw [w661912 z₀]
    exact w628217.w935685 (ξ := η) (s := OnePoint.infty) (z := w541456 S n (w908345 y U) Z) (z' := z₀)
  have hcon := hη.w171322 hfy y hy hfy hgy
  have w620752 : η.v892529 OnePoint.infty = w541456 S n (w908345 y U) Z := by
    have h1 := w628217.w863831 (ξ := η) (s := OnePoint.infty) (z := w541456 S n (w908345 y U) Z)
    have h2 := w628217.w528274 (ξ := η) (s := OnePoint.infty)
    have hip : w530770 (w541456 S n (w908345 y U) Z) (η.v892529 OnePoint.infty) = (w225675 (w541456 S n (w908345 y U) Z) ^ 2 +
        w225675 (η.v892529 OnePoint.infty) ^ 2 - dist (w541456 S n (w908345 y U) Z) (η.v892529 OnePoint.infty) ^ 2) / 2 := rfl
    have w579870 : dist (w541456 S n (w908345 y U) Z) (η.v892529 OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.w803044
      rw [h2] at hip
      nlinarith
    have hd : dist (w541456 S n (w908345 y U) Z) (η.v892529 OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm w579870 (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have w423081 : w628217.v748064 (OnePoint.infty) z₀ η ≤ w530770 z₀ (w541456 S n (w908345 y U) Z) := by
    have := w628217.w863831 (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [w620752] at this
  have hΔ : w225675 η * w225675 η ≤ w628217.v748064 (OnePoint.infty) (z₀ ⊞₂ w541456 S n (w908345 y U) Z) η -
      w628217.v748064 (OnePoint.infty) z₀ η := by
    have := hη.w803044
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ w541456 S n (w908345 y U) Z) = w225675 η := by rw [w809199, hN]
  have w815496 := w628217.w743235 (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ w541456 S n (w908345 y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at w815496
  rcases (dist_nonneg : 0 ≤ w225675 η).lt_or_eq with hpos | w579418
  · exact le_of_mul_le_mul_left w815496 hpos
  · have w458178 : η = 0 := dist_eq_zero.1 w579418.symm
    have w846707 : w541456 S n (w908345 y U) Z = 0 := dist_eq_zero.1 (hN.trans w579418.symm)
    rw [w458178, w846707, w360789, sub_self]
    simp [w530770, w225675, dist_comm]

end w920300.w047857

