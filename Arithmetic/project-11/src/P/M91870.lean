import P.M04338
import P.M28379

noncomputable section
namespace w403962.w820376.w057328
open w439130 NumberField Module
open w439130.v896959 (w168457 w627752)
open Fintype (card)
private theorem w747217 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      w168457 y ≤ w439130.v023688 m + (2 * (d : ℝ) * (w693281.w153122 d : ℝ) + d) * w627752
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := w487073.v801307.w661453 F d hd
  have hD : 1 ≤ w627752 F := w487073.v801307.w421693
  have hK : w168457 θ ≤ (w693281.w153122 d : ℝ) * w627752 F := hT.w231143
  have hΔ : w439130.v023688 Δ ≤ (w693281.w153122 d : ℝ) * w627752 F := hT.w977616
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.w026292 x, e2, hy]
    ring
  have w647932 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := w525494.w196034 y _ w647932
  rw [hd, w525494.w337652] at h1
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w168457 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w439130.v023688 Δ + w439130.v023688 m + d * w168457 θ := by
    intro a _
    have r1 := w487073.v801307.w102211 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : w439130.v023688 (co x a % (Δ * m)) ≤ w439130.v023688 (Δ * m) := by
      apply w487073.v801307.w089074
      have hn := Int.emod_nonneg (co x a) w892405
      have hl := Int.emod_lt (co x a) w892405
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have w080042 := w487073.v801307.w291279 Δ m
    have w773159 := w525494.w200685 θ a
    have w126696 : (a : ℝ) * w168457 θ ≤ d * w168457 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (w487073.v801307.w779849 θ)
    linarith
  have hB : 0 ≤ w439130.v023688 Δ + w439130.v023688 m + d * w168457 θ := by
    have := w487073.v801307.w796135 Δ; have := w487073.v801307.w796135 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (w487073.v801307.w779849 θ)
    linarith
  have h2 := w487073.v801307.w119883 Finset.univ _ hB w220495
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have w110546 : ((d : ℝ) - 1) * w439130.v023688 Δ ≤ d * w439130.v023688 Δ := by nlinarith [w487073.v801307.w796135 Δ]
  have w041014 : (d : ℝ) * w439130.v023688 Δ ≤ d * ((w693281.w153122 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have w644369 : (d : ℝ) * w168457 θ ≤ d * ((w693281.w153122 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have w811978 : (d : ℝ) ≤ d * w627752 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem w509487 (d k : ℕ) :
    ((d : ℝ) + 1) * (w693281.w153122 d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (w693281.w153122 d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (w693281.w153122 d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [w693281.w153122]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem w922721 (indep : w198181) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, w168457 (y i) ≤ Y) → L + Y + C * w627752 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w627752 F ∧
          w168457 (t b) ≤ 2 * Real.log w ∧ w168457 (v b i) ≤ 2 * Real.log w := by
  classical
  set w230289 : ℝ := 2 * (d : ℝ) * (w693281.w153122 d : ℝ) + d with w465725
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (w693281.w153122 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with w821773
  set w087687 : ℝ := max w230289 0 with w061572
  refine ⟨C1 + d * K + 3 * M + 2 * d + w087687 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [w821773, hMk]
    exact w509487 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + w087687 + 3 with hC
  set D : ℝ := w627752 F with w134855
  have hD : 1 ≤ D := w487073.v801307.w421693
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w854885 : 0 ≤ w087687 := le_max_right _ _
  have w300612 : w230289 ≤ w087687 := le_max_left _ _
  have w881256 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [w821773]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have w786837 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have w272381 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + w087687 * D + 3 * D := by
    rw [hC]; ring
  have w682920 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right w646646 hD
  have w811978 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right w579870 hD
  have w118070 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg w579870 hK0) (by linarith)
  have w453467 : w230289 * D ≤ w087687 * D := mul_le_mul_of_nonneg_right w300612 (by linarith)
  have w271370 : 0 ≤ w087687 * D := mul_nonneg w854885 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have w597482 : 0 ≤ Y := (w487073.v801307.w779849 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have w447218 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have w725344 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w815067 : w168457 (w : 𝓞 F) = Real.log w := by
    have := w525494.w337652 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, w487073.v801307.w154764 hw1] at this
  have w823810 : 0 ≤ Real.log w := Real.log_nonneg w447218
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with w332491
  rcases Nat.eq_zero_or_pos B with hB0 | w633376
  ·
    have w274997 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases w521748 : b = i
        · simp [w521748]
        · simp [w521748]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases w521748 : b = i
        · rw [ite_eq_left w521748, zero_mul, zero_add, mul_one, w815067]
          linarith
        · rw [ite_eq_right w521748, zero_mul, zero_add, mul_zero, w487073.v801307.w214858]
          linarith
      · rw [w487073.v801307.w214858]
        linarith
      · by_cases w521748 : b = i
        · rw [ite_eq_left w521748, w525494.w915336]
          linarith
        · rw [ite_eq_right w521748, w487073.v801307.w214858]
          linarith
  have hB1 : 1 ≤ B := w633376
  have w885552 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w896707 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have w837082 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr w896707
  obtain ⟨θ, f, Δ, co, hT⟩ := w487073.v801307.w661453 F d hd
  have hθ : w168457 θ ≤ K * D := hT.w231143
  have w965683 := w487073.v801307.w779849 θ
  have hind := w960799.w011639 d θ hT.linearIndependent
  have w740289 : Real.log B + (d + 1) * w693281.w153122 d * w627752 F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          w693281.w153122 d * w627752 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 w896707 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        w693281.w153122 d * w627752 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := w725344
  have w654747 := w487073.v801307.w278058 hT y w B hB1 hY hsize w740289 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (w487073.v801307.w489593 y w).comap (w487073.v801307.w430494 (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, w487073.v801307.w512511]
    refine ⟨0, w487073.v801307.w430494 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, w487073.v801307.w792267, w487073.v801307.w792267,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, w973153, w557112, w144868⟩ :=
    indep (μ × Fin d) ((w487073.v801307.w489593 y w).comap (w487073.v801307.w430494 (d := d)
        θ)) w B
    (by omega) (by omega) hU w654747
  rw [← hM] at w144868
  obtain ⟨e, he⟩ := w487073.v801307.w693691 hind hd v w557112
  have w787427 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = w487073.v801307.w430494 θ (v (e k)) i := by
    intro k
    have := w973153 (e k)
    rwa [AddSubgroup.mem_comap, w487073.v801307.w512511] at this
  choose P U hP using w787427
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ w168457 t ≤ w439130.v023688 (w : ℤ) + w230289 * D :=
    fun k => w747217 d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T w334259 w764600 using hres
  choose Q hQ using w334259
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = w487073.v801307.w430494 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have w357609 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (w144868 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have w694113 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have w899229 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have w833991 := mul_le_mul_of_nonneg_right w899229 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have w911673 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right w646646 h5
      have w376869 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right w694113 w376869
      have w033666 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have w574061 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [w574061]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [w725344]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have w786434 : ∀ k i, w168457 (w487073.v801307.w430494 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have w076856 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := w487073.v801307.w032456 θ (v (e k)) i w076856 (fun a => w357609 k (i, a))
    have h2 : (d : ℝ) * w168457 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ w579870
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have w841431 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => w487073.v801307.w430494 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [w841431]
    exact he
  · intro k i
    have w857782 : w168457 (T k) ≤ Real.log w + w230289 * D := by
      have := w764600 k
      rwa [w487073.v801307.w154764 hw1] at this
    have w083031 : w168457 (T k * y i) ≤ Real.log w + w230289 * D + Y := by
      linarith [w525494.w137327 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := w487073.v801307.w571427 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = w487073.v801307.w430494 θ (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := w525494.w608365 (w487073.v801307.w430494 θ (v (e k)) i) (-(T k * y i))
      rw [w525494.w223511] at h1
      have h2 := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (w168457 (w487073.v801307.w430494 θ (v (e k)) i)) (w168457 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) := max_le_max h2 w083031
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem v119957 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem w588037 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have w350180 : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ w522146 a b := by
      unfold w522146
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have w759487 : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (w350180 x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact v119957 w759487 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((w350180 n).trans (h3.trans (h.2 n)))

theorem w627152.w576739 : w426908 w003258.w854760 := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    w922721 (w495598 w334263) d μ
  exact ⟨C, hC.trans (by exact_mod_cast w588037 h _), hP⟩

end w403962.w820376.w057328
