module

public import P.M18924
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import P.M70865
public import P.M09603
public import P.M88661

@[expose] public section

namespace w883580

open Filter NumberField v820467


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def w731303 (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ w844987 L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ w844987 L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem w275523 {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          w731303 L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with w760176
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, w217210, hcg, w376090, hgen⟩ := w634520 L
  set m₀ : ℕ := Nat.factorial ⌈w217210⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! w153902 w366974 w323966 w728969 using hgen
  have w713276 : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ w713276
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have w190203 : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * w217210 / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, w054873⟩ := w284304 L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) w217210 with hC
  have w726338 : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have w082799 : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have w491196 : w217210 ≤ C := le_max_right _ _
  have w819175 : 0 < C := lt_of_lt_of_le w376090 w491196
  refine ⟨B + 1, C, m₀, w819175, hm, ?_⟩
  filter_upwards [w054873, w220287 hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx w463900 hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, w722450, w021753, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have w396909 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have w240249 : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w722450
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈w217210 * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ w844987 L) with hT
  have hTm : ∀ P ∈ T, P ∈ w844987 L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (w323966 P), w600871 s ((w323966 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with w036682
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (w114254 (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with w834108
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have w220496 := w728969 P hPs
    have hh : house ((w323966 P : 𝓞 L) : L) ≤ w217210 * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [w883580.w751820 (by positivity)]
      intro σ
      refine (w220496.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have w046396 := w937752 (R := w217210 * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [w834108, w036682]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨w046396, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) w396909]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [w834108, Finset.card_product, Finset.card_product, Finset.card_univ, w844655,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact w351870 hd hm w376090.le w396909 hζ1 w240249
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have w055743 : 0 < b := by rw [hb]; positivity
  have w172530 : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc w240249]
  have w467251 : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ w172530.choose_spec⟩ w467251
  set F := T.filter (fun P => key P = y) with hF
  have w933724 : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' w933724 with w850221
  have w929447 : Y ∈ F := F.min'_mem w933724
  have w492727 : Y ∈ T := (Finset.mem_filter.mp w929447).1
  have w917051 : key Y = y := (Finset.mem_filter.mp w929447).2
  obtain ⟨w502759, w331114, w594193⟩ := hTm Y w492727
  obtain ⟨w209334, w981415, w856795, -, w363619, w943716⟩ := w728969 Y w502759
  have w439650 : Y.Prime := w502759.1
  have w725724 : x ^ A ≤ Y := w722450.trans w331114
  have w904298 : m₀ < Y := by exact_mod_cast hxm.trans_le w725724
  refine ⟨Y, F.erase Y, w153902 Y, w323966 Y, w153902, w725724, ?_, w904298,
    ⟨w209334.1, w981415, w502759, w677514 w856795 w363619, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := w594193
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := w943716 φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (w323966 Y : L)‖ := mul_le_mul w082799 h1 (by positivity) w819175.le
    · exact h2.trans (mul_le_mul_of_nonneg_right w491196 (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨w768970, w887421⟩ := hP
    have w790002 : P ∈ T := (Finset.mem_filter.mp w887421).1
    have w967363 : key P = y := (Finset.mem_filter.mp w887421).2
    obtain ⟨hPs, w793612, hP2⟩ := hTm P w790002
    obtain ⟨w417653, w683593, w586372, -, w586934, -⟩ := w728969 P hPs
    have hPp : P.Prime := hPs.1
    have w498202 : Y < P := lt_of_le_of_ne (F.min'_le P w887421) (Ne.symm w768970)
    have w780938 : m₀ < P := w904298.trans w498202
    have w058584 := w967363.trans w917051.symm
    simp only [w036682, Prod.mk.injEq] at w058584
    obtain ⟨w094685, w423175, hq3⟩ := w058584
    refine ⟨hPs, w498202, ?_, w417653,
      w870792 hPp w439650 hm w780938 w768970 w417653 w683593 w209334.1 w981415 w856795 w363619, ?_⟩
    · have w599908 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have w694113 : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ w599908, add_mul, div_mul_cancel₀ _ w599908.ne', one_mul] at w694113
      nlinarith
    · have hh : house (((w323966 P - w323966 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := w251409 hs0 w423175
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, w291673⟩ := w515038 hm w094685 hh
      refine ⟨w, w291673.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact w589891 w586372
      · rw [← hw]
        exact w845780 hPp hm w780938 w417653 w586372 w586934
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ w929447
    have w108215 : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast w439650.pos) w594193
    have hl := w463900 Y₀ ζ w722450 hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ w819175]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left w726338 (by linarith)
    linarith

end w883580
