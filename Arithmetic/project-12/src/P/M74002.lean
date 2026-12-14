import P.M54277

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w609637 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : w376741.w897359 D b) (w254759 : w (b 0) < w (b 1))
    (w214862 : w (b 0) < w (b 3)) (w512847 : w376741.v238800 D w δ b X) (hL : w 2 * w376741.v688224 D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := w512847
  have w314287 : 0 < n746359 w b := zero_lt_iff.2 (w843364 w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ w254759 zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : w376741.e721402 w b = w (b 1) / n746359 w b := by rw [w376741.e721402, max_eq_right w254759.le]
  have hnb : w376741.o097893 w b = w376741.e721402 w b ^ 8 := by rw [w376741.o097893, w376741.v641011, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → n746359 w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := w279747 w b
    rw [← hk]
    fin_cases k
    exacts [w254759.trans a1, a1, a2, a3]
  obtain ⟨rfl, w064955⟩ : σ = false ∧ w376741.e721402 w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : w376741.w022940 D w δ b := hR
      rw [w376741.w022940, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : w376741.w022940 D w δ (w023256 b) := hR
      by_cases z : w376741.e721402 w (w023256 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / n746359 w (w023256 b) < 1 := z
        rw [w857083, div_lt_one₀ w314287, max_lt_iff] at z'
        have := w629706 w (w214862.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (w182369 w this) z'.1 z'.2).false
      · rw [w376741.w022940, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / n746359 w (w023256 (w023256 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / n746359 w (w023256 b) ^ 8 < 1 := hR'.2.1
        rw [w857083, w857083, max_eq_right w254759.le] at a1
        rw [w857083, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : w376741.w211410 D w δ b = X ^ 2 := hz
  replace hn : w376741.w359541 D w δ b ≤ w 2 * X := hn
  have w747348 : w (b 1) < n746359 w b := by rwa [hem, div_lt_one₀ w314287] at w064955
  have w184759 : max (w (b 2)) (w (b 3)) = n746359 w b := le_antisymm (max_le (w397330 _ _ _) (w397330 _ _ _))
    (le_of_not_gt fun z => (top w747348 ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨w583709, w462446⟩ := w046682 w w314287.ne' w184759 (by rw [e', hbe]; exact pow_lt_pow_left₀ w747348 zero_le' (by norm_num))
  have M0 : 0 < w376741.e721402 w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) w314287.ne')
  have w465394 : 0 < f670928 D w b := zero_lt_iff.2 (w681568 w s)
  have w217862 : w376741.v688224 D w b = f670928 D w b / w376741.e721402 w b := by
    rw [w376741.v688224, v081207, w184759, max_eq_right w254759.le, min_eq_left w747348.le, hem]
  have h23 : w (v132842 D b 2 3) / n746359 w b ^ 2 ≤ w376741.e721402 w b ^ 7 * f670928 D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * v132842 D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 w254759.le) (l 1 le_rfl)
    rw [← w667664 D b s.eq, map_mul, map_pow, w583709, ← le_div_iff₀' (pow_pos w314287 7)] at this
    rw [hem, f670928, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (n746359 w b ^ 2),
      div_eq_mul_inv _ (n746359 w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : w469703.o153732 D w b = max (w376741.w153357 D w b) (w (v132842 D b 2 3) / n746359 w b ^ 2) := by
    rw [w469703.o153732, w376741.w153357, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := w634078 K F D w δ b X h2 s w064955
  have w392929 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [w376741.w359541, hz] at hn
  rw [w376741.w211410, w376741.p531163, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' w392929)] at hz
  rw [w217862] at hL
  rw [w462446, ← le_div_iff₀ (pow_pos w314287 4), ← div_pow, ← hem]
  refine ⟨w747348, ?_⟩
  generalize w376741.e721402 w b = M at *
  generalize f670928 D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 w465394) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have w915672 := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at w915672
  have w905775 := (p0 c1 w915672.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have w383179 : w (v132842 D b 2 3) / n746359 w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' w064955 (by norm_num)))).trans_le c1
  have w550517 : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt w905775 w383179)).elim
    · exact sq.1 z
  have w548892 := hL.trans w550517
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at w548892
  exact le_of_mul_le_mul_right w548892 (pow_pos w465394 2)

end w439130.w208215
