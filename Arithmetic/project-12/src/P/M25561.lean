import P.M73788

noncomputable section

namespace w439130.w559789

open w439130.w469703
open Classical w439130.w057554 Equiv

namespace w486335

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem w829665 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = v407895 D a - v407895 D b := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem w749274 {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) :
    u 0 * v407895 D (u 0) + u 1 * v407895 D (u 1) + u 2 * v407895 D (u 2) + u 3 * v407895 D (u 3) = 0 := by
  have e : ∀ i, u i * v407895 D (u i) = D (u i) := fun i => by
    unfold v407895
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem w443936 (w : Valuation F Γ) {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [w829665 D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem w593808 (w : Valuation F Γ) {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w829665 D (hu.ne i) (hu.ne j), w829665 D (hu.ne j) (hu.ne i)]
  have : v407895 D (u j) - v407895 D (u i) = -(v407895 D (u i) - v407895 D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem w187000 (w : Valuation F Γ) {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (w214862 : pp D w u 0 3 ≤ w439130.w559789.o153732 D w u) (h13 : pp D w u 1 3 ≤ w439130.w559789.o153732 D w u)
    (w574193 : pp D w u 0 2 ≤ w439130.w559789.o153732 D w u) (h12 : pp D w u 1 2 ≤ w439130.w559789.o153732 D w u) :
    w439130.w559789.f670928 D w u ≤ w439130.w559789.o153732 D w u := by
  have w254759 : pp D w u 0 1 ≤ w439130.w559789.o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
  have w264725 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ w439130.w559789.o153732 D w u := by
    intro i j
    rcases w264725 i with rfl | rfl | rfl | rfl <;> rcases w264725 j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [w443936 D w hu]; exact zero_le')
      | rwa [w593808 D w hu]
  unfold w439130.w559789.f670928
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem v537254 {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have w743545 : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have w137697 : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ w743545]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have w181020 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl w181020
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 w137697 with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end w486335

theorem w486335 : w294410 := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, v407895 D (u i / u j) = v407895 D (u i) - v407895 D (u j) :=
    fun i j => w486335.w829665 D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := w486335.w749274 D hu
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = n746359 w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have w375114 : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → n746359 w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have w743126 := w375114 (x := v407895 D (u 0 / u 3)) (a := u 1 * v407895 D (u 0 / u 1))
      (b := u 2 * v407895 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - v407895 D (u 3) * e1)
    have w603971 := w375114 (x := v407895 D (u 1 / u 3)) (a := u 0 * -v407895 D (u 0 / u 1))
      (b := u 2 * v407895 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - v407895 D (u 3) * e1)
    have w891427 := w375114 (x := v407895 D (u 0 / u 2)) (a := u 1 * v407895 D (u 0 / u 1))
      (b := u 3 * -v407895 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - v407895 D (u 2) * e1)
    have w928704 := w375114 (x := v407895 D (u 1 / u 2)) (a := u 0 * -v407895 D (u 0 / u 1))
      (b := u 3 * -v407895 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - v407895 D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at w743126 w603971 w891427 w928704
    have w061671 : pp D w u 0 3 ≤ w439130.w559789.o153732 D w u := by
      have := w486335.v537254 hN (hle 0) (hle 1) (hle 2) (hle 3) w743126
      unfold w439130.w559789.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have w210787 : pp D w u 1 3 ≤ w439130.w559789.o153732 D w u := by
      have := w486335.v537254 hN (hle 1) (hle 0) (hle 2) (hle 3) w603971
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold w439130.w559789.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have w308836 : pp D w u 0 2 ≤ w439130.w559789.o153732 D w u := by
      have := w486335.v537254 hN (hle 0) (hle 1) (hle 3) (hle 2) w891427
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold w439130.w559789.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have w967918 : pp D w u 1 2 ≤ w439130.w559789.o153732 D w u := by
      have := w486335.v537254 hN (hle 1) (hle 0) (hle 3) (hle 2) w928704
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold w439130.w559789.o153732
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (w486335.w187000 D w hu w061671 w210787 w308836 w967918) (not_le.2 hn)
  · intro w264725
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (v407895 D (u i / u j)) ≤ w (v407895 D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have w254759 : pp D w u 0 1 ≤ w439130.w559789.o153732 D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (w264725 i).trans (w264725 j).symm
    have w566908 : w (v407895 D (u 1 / u 3)) ≤ w (v407895 D (u 0 / u 1)) := by
      have : v407895 D (u 1 / u 3) = v407895 D (u 0 / u 3) - v407895 D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have w530106 : w (v407895 D (u 0 / u 2)) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := by
      have : v407895 D (u 0 / u 2) = v407895 D (u 0 / u 3) - v407895 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have w529538 : w (v407895 D (u 1 / u 2)) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := by
      have : v407895 D (u 1 / u 2) = v407895 D (u 1 / u 3) - v407895 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max w566908 le_rfl)
    have pick : ∀ i j, w (v407895 D (u i / u j)) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) →
        pp D w u i j ≤ w439130.w559789.o153732 D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans w254759
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (w486335.w187000 D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left w566908)) (pick 0 2 w530106) (pick 1 2 w529538)) (not_le.2 hn)

end w439130.w559789
