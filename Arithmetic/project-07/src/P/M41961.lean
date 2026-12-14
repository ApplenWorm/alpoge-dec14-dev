module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428

namespace w872724

def v108763 (z : ℤ × ℤ) : ℕ := Nat.log 2 z.2.toNat

theorem w468501 (n : ℤ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ Nat.log 2 n.toNat ≤ n ∧ (n : ℝ) ≤ 2 * 2 ^ Nat.log 2 n.toNat := by
  have h0 : n.toNat ≠ 0 := by omega
  have hc : (n : ℝ) = (n.toNat : ℝ) := by
    have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    rw [← this, Int.cast_natCast]
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.toNat
  rw [pow_succ] at h2
  rw [hc]
  constructor
  · exact_mod_cast h1
  · have : n.toNat ≤ 2 * 2 ^ Nat.log 2 n.toNat := by omega
    exact_mod_cast this

def w632781 (C A δ : ℝ) : ℝ :=
  (|Real.log C| + max A 0 * Real.log 2 + max A 0 * (2 / δ)) / Real.log 2 + 1

theorem w161851 (C A : ℝ) {δ : ℝ} (hδ : 0 < δ) : 1 ≤ w632781 C A δ := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold w632781
  have : 0 ≤ (|Real.log C| + max A 0 * Real.log 2 + max A 0 * (2 / δ)) / Real.log 2 := by
    positivity
  linarith

theorem w488263 {C A δ N : ℝ} {j : ℕ} (hC : 0 < C) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hj : (2 : ℝ) ^ j ≤ C * (1 + N) ^ max A 0) :
    (j : ℝ) + 1 ≤ w632781 C A δ * N ^ (δ / 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w595136 : 0 < N := by linarith
  have ha : 0 ≤ max A 0 := le_max_right _ _
  have hP : 1 ≤ N ^ (δ / 2) := Real.one_le_rpow hN (by positivity)
  have w587115 : Real.log N ≤ N ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div w595136.le (by positivity)
  have w425033 : Real.log (1 + N) ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) w595136.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have w005394 : (j : ℝ) * Real.log 2 ≤ Real.log C + max A 0 * Real.log (1 + N) := by
    have h := Real.log_le_log (by positivity) hj
    rwa [Real.log_pow, Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h
  have hlc : Real.log C ≤ |Real.log C| := le_abs_self _
  have w157548 : N ^ (δ / 2) / (δ / 2) = (2 / δ) * N ^ (δ / 2) := by field_simp
  have hm : max A 0 * Real.log (1 + N) ≤
      max A 0 * Real.log 2 + max A 0 * (2 / δ) * N ^ (δ / 2) := by
    have h3 : Real.log (1 + N) ≤ Real.log 2 + (2 / δ) * N ^ (δ / 2) := by
      rw [w157548] at w587115; linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 ha]
  unfold w632781
  set x := |Real.log C|
  set y := max A 0 * Real.log 2
  set w := max A 0 * (2 / δ)
  set P := N ^ (δ / 2)
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := by positivity
  rw [show ((x + y + w) / Real.log 2 + 1) * P = ((x + y + w) * P + Real.log 2 * P) / Real.log 2 by
    field_simp, le_div_iff₀ hL]
  nlinarith

end w872724

open w872724 in
theorem w972646 : v858801 := by
  intro f H S δ C A hH hδ hS hV hB
  refine ⟨H, δ / 2, |C| * w632781 C A δ, hH, by positivity, ?_⟩
  intro N hN T hT
  have hK := w161851 C A hδ
  have w595136 : 0 < N := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ w632781 C A δ := by linarith
    positivity
  have w167635 : ∀ z ∈ T, 1 ≤ z.2 ∧ (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A := by
    intro z hz
    obtain ⟨w055033, w787437, -⟩ := hT z hz
    refine ⟨?_, hV z w055033 w787437⟩
    have h := hS _ w055033
    simp only at h
    exact_mod_cast h
  have hC : 0 < C := by
    obtain ⟨h1, h2⟩ := w167635 z₀ hz₀
    have hpos : 0 < (1 + |(val f z₀ : ℝ)|) ^ A := by positivity
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hpos.le
    have w860464 : (1 : ℝ) ≤ z₀.2 := by exact_mod_cast h1
    linarith
  have w974735 : ∀ z ∈ T, (z.2 : ℝ) ≤ C * (1 + N) ^ max A 0 := by
    intro z hz
    obtain ⟨-, h2⟩ := w167635 z hz
    obtain ⟨-, -, hf⟩ := hT z hz
    have hb : 1 ≤ 1 + |(val f z : ℝ)| := by linarith [abs_nonneg (val f z : ℝ)]
    have e1 : (1 + |(val f z : ℝ)|) ^ A ≤ (1 + |(val f z : ℝ)|) ^ max A 0 :=
      Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _)
    have e2 : (1 + |(val f z : ℝ)|) ^ max A 0 ≤ (1 + N) ^ max A 0 :=
      Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)
    calc (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A := h2
      _ ≤ C * (1 + N) ^ max A 0 := mul_le_mul_of_nonneg_left (e1.trans e2) hC.le
  have hmaps : (T : Set (ℤ × ℤ)).MapsTo v108763
      (Finset.range ⌊w632781 C A δ * N ^ (δ / 2)⌋₊) := by
    intro z hz
    have hz' : z ∈ T := hz
    obtain ⟨h1, -⟩ := w167635 z hz'
    have hj := (w468501 z.2 h1).1
    have := w488263 hC hN hδ (hj.trans (w974735 z hz'))
    simp only [Finset.coe_range, Set.mem_Iio]
    have : v108763 z + 1 ≤ ⌊w632781 C A δ * N ^ (δ / 2)⌋₊ :=
      Nat.le_floor (by unfold v108763; push_cast; exact this)
    omega
  have hrange : ∀ j : ℕ, (({z ∈ T | v108763 z = j} : Finset (ℤ × ℤ)).card : ℝ) ≤ C * N ^ (1 - δ) := by
    intro j
    apply hB N (2 ^ j) hN (one_le_pow₀ (by norm_num))
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨w650175, w004750⟩ := hz
    obtain ⟨w055033, w787437, hf⟩ := hT z w650175
    obtain ⟨h1, -⟩ := w167635 z w650175
    have hb := w468501 z.2 h1
    unfold v108763 at w004750
    rw [w004750] at hb
    exact ⟨w055033, w787437, hf, hb.1, hb.2⟩
  have hX : 0 ≤ w632781 C A δ * N ^ (δ / 2) := by
    have : 0 ≤ w632781 C A δ := by linarith
    positivity
  calc (T.card : ℝ)
      = ∑ j ∈ Finset.range ⌊w632781 C A δ * N ^ (δ / 2)⌋₊,
          (({z ∈ T | v108763 z = j} : Finset (ℤ × ℤ)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _j ∈ Finset.range ⌊w632781 C A δ * N ^ (δ / 2)⌋₊, C * N ^ (1 - δ) :=
        Finset.sum_le_sum fun j _ => hrange j
    _ = (⌊w632781 C A δ * N ^ (δ / 2)⌋₊ : ℝ) * (C * N ^ (1 - δ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (w632781 C A δ * N ^ (δ / 2)) * (C * N ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hX) (by positivity)
    _ = |C| * w632781 C A δ * N ^ (1 - δ / 2) := by
        rw [abs_of_pos hC, show (1 : ℝ) - δ / 2 = δ / 2 + (1 - δ) by ring, Real.rpow_add w595136]
        ring

end w439130.v648205.w626428
