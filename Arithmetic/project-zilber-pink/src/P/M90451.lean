module
public import P.M33057
public import P.M14995
public import P.M56492

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w170122 {c S T n w053045 : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (w404670 : 0 ≤ T) (hT : T ≤ S ^ 2)
    (w143865 : 0 ≤ n) (hn : n ≤ S) (hBs : w053045 ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ w053045 + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have w463900 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have w429335 : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have w329684 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) w823810
  have w424931 : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) w463900 w823810
      (by positivity)
  have w219747 : w053045 ≤ S ^ 2 := by
    calc w053045 ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have w354342 : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [w354342] at w424931
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem w318116 (w : w178017 L) : 0 ≤ w.w809109 :=
  le_trans (Nat.cast_nonneg _) w.w949725.w242273

private theorem w114218 (w : w178017 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.v040221 P (c • y) = c • w.v040221 P y := by
  unfold w178017.v040221
  split_ifs with hP
  · exact w507421.w817772 _ c y
  · first
    | exact (w903466.v171606 c).symm
    | exact (_root_.v171606 c).symm

theorem w492669 (w : w178017 L) (P : Nat.Primes) : dist (w.v040221 P 0) 0 ≤ 0 := by
  unfold w178017.v040221
  split_ifs with hP
  · show w225675 (w.w420401 _ 0) ≤ 0
    rw [(v166225.w194888 w.tov166225 _ 0).2, w986523]
  · simp

theorem w325431 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.w809109 ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (w168020 : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (w944431 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.w809109 * (T + 2) * Real.log S)) ∧
      dist y (w080701.w502595 u j) ≤ j * δ ∧
      ω.w953472 (j * δ) fun P => dist (w.v040221 P y) (w080701.w502595 (fun i => w.v040221 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := w318116 w
  have w221876 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 w.W.mass
  have w404670 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => w221876 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.v665726 (h := w.toExt)
    · simp [w080701.w502595]
    · simpa [w080701.w502595] using
        v052466.w064037 ω (Q := fun P => dist (w.v040221 P 0) 0 ≤ 0) fun P _ => w492669 w P
  | succ j ih =>
    intro hj
    obtain ⟨v, w573381, hd, hm⟩ := ih (by omega)
    have w525050 : j < N := by omega
    have w839087 : (j : ℝ) ≤ S := le_trans (by exact_mod_cast w525050.le) hN
    have w845363 : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) w522544) w168020
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => w221876 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have w563993 := w221876 j w525050
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans w525050)
      simpa using this
    obtain ⟨w962639, w857782, w808111⟩ := w170122 hS hc0 hc w404670 w944431 (Nat.cast_nonneg j) w839087 hBs
    have w022392 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => w221876 i ((Finset.mem_range.1 hi).trans w525050)
    obtain ⟨v', hv', hd', hm'⟩ := w429240 w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.w809109 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j w525050]) w808111 (by linarith [hB j w525050]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      w573381 (hu j w525050)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.w809109 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.w809109 * (T + 2) * Real.log S := by
        calc 10 * w.w809109 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.w809109 * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.w809109 * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) w823810)
          _ = 70 * w.w809109 * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (w080701.w502595 u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (w080701.w502595 u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (w080701.w502595 u j) + dist (u j) (u j)) := add_le_add hd' (w933315 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine v052466.w953472.mono ω (v052466.w953472.v873474 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.v040221 P v') (w080701.w502595 (fun i => w.v040221 P (u i)) (j + 1))
          ≤ dist (w.v040221 P v') (w.v040221 P v ⊞₂ w.v040221 P (u j)) +
            dist (w.v040221 P v ⊞₂ w.v040221 P (u j)) (w080701.w502595 (fun i => w.v040221 P (u i)) j ⊞₂ w.v040221 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.v040221 P v) (w080701.w502595 (fun i => w.v040221 P (u i)) j) +
            dist (w.v040221 P (u j)) (w.v040221 P (u j))) := add_le_add hP.2.1 (w933315 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem w728471 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (w944431 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.w809109 * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.w953472 (l.length * δ) fun P =>
          dist (w.v040221 P y) ((l.map fun i => w.v040221 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := w318116 w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.v665726 (h := w.toExt)
    · simp
    · simpa using
        v052466.w064037 ω (Q := fun P => dist (w.v040221 P 0) 0 ≤ 0) fun P _ => w492669 w P
  | cons a l ih =>
    intro hlen w364971 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen w364971 hsum ⊢
    push_cast at hlen w364971 ⊢
    obtain ⟨hua, w533920, w674354⟩ := hl a (List.mem_cons_self ..)
    have w098980 : 0 ≤ R a := hua.range.v827238 w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have w861575 : (l.length : ℝ) ≤ S := by linarith
    have w229966 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, w573381, hd, hm⟩ := ih w861575 w229966 hl' (by linarith)
    have w735227 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.v827238 w.W.mass
    have w404670 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨w962639, w857782, w808111⟩ := w170122 hS hc0 hc w404670 w944431 (Nat.cast_nonneg _) w861575 hBs
    have w273681 : 0 ≤ (l.map R).sum + l.length * δ := w573381.range.v827238 w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := w429240 w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.w809109 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) w808111
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua w573381
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.w809109 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.w809109 * (T + 2) * Real.log S := by
        calc 10 * w.w809109 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.w809109 * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.w809109 * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) w823810)
          _ = 70 * w.w809109 * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (w933315 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine v052466.w953472.mono ω (v052466.w953472.v873474 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.v040221 P v') (w.v040221 P (u a) ⊞₂ (l.map fun i => w.v040221 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.v040221 P v') (w.v040221 P (u a) ⊞₂ w.v040221 P v) +
            dist (w.v040221 P (u a) ⊞₂ w.v040221 P v)
              (w.v040221 P (u a) ⊞₂ (l.map fun i => w.v040221 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.v040221 P (u a)) (w.v040221 P (u a)) +
            dist (w.v040221 P v) ((l.map fun i => w.v040221 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (w933315 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem w571736 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.w809109 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (w080701.w502595 u N) ≤ δ ∧
      ω.w953472 δ fun P => dist (w.v040221 P y) (w080701.w502595 (fun i => w.v040221 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := w318116 w
  have w221876 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w115471 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with w595136 | w595136
  · subst w595136
    refine ⟨0, (Ext.IsRat.v665726 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [w080701.w502595]; linarith, ?_⟩
    exact v052466.w953472.mono ω
      (v052466.w064037 ω (Q := fun P => dist (w.v040221 P 0) 0 ≤ 0) fun P _ => w492669 w P) w522544.le
      fun P _ h => show dist (w.v040221 P 0) 0 ≤ δ by linarith
  · have w128625 : (0 : ℝ) < N := by exact_mod_cast w595136
    have w692944 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   w115471
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ w522544.le hδ w128625 hN
    have w560581 : δ / N ≤ 1 := le_trans (div_le_self w522544.le (Nat.one_le_cast.2 w595136)) hδ₁
    have w168020 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, w573381, hd, hm⟩ := w325431 w ω hω hS hc w692944 w560581 hN (by rw [w168020]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [w168020] at hd hm
    refine ⟨v, w573381.mono (by rw [w168020]) ?_, hd, hm⟩
    have w022392 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => w221876 i (Finset.mem_range.1 hi)
    have h1 : 70 * w.w809109 * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.w809109 * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 w022392]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg w128625.le w823810)
    nlinarith

theorem w529899 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.w809109 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (w381257 s u) ≤ δ ∧ ω.w953472 δ fun P => dist (w.v040221 P y) (w381257 s fun i => w.v040221 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := w318116 w
  have w221876 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w115471 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have w048101 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have w671154 : s = ∅ := Finset.card_eq_zero.1 hs0
    subst w671154
    refine ⟨0, (Ext.IsRat.v665726 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [w080701.w381257]; linarith, ?_⟩
    exact v052466.w953472.mono ω
      (v052466.w064037 ω (Q := fun P => dist (w.v040221 P 0) 0 ≤ 0) fun P _ => w492669 w P) w522544.le
      fun P _ h => by simpa [w080701.w381257] using h.trans w522544.le
  · have w128625 : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have w692944 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := w115471
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ w522544.le hδ w128625 hs
    have w560581 : δ / s.card ≤ 1 := le_trans (div_le_self w522544.le (Nat.one_le_cast.2 hs0)) hδ₁
    have w168020 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, w573381, hd, hm⟩ := w728471 w ω hω (u := u) (R := R) (B := B) hS hc w692944 w560581 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, w168020]; exact hδ₁) hl (by rw [w048101])
    rw [hlen, w168020, w048101, hsB] at w573381
    rw [hlen, w168020] at hd hm
    refine ⟨v, w573381.mono le_rfl ?_, hd, hm⟩
    have w022392 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg w221876
    have h1 : 70 * w.w809109 * (∑ i ∈ s, R i + 2) ≤ 200 * w.w809109 * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 w022392]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg w128625.le w823810)
    nlinarith

theorem w030720 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.w809109 * N * (R + 1) * Real.log S) ∧ dist y (w080701.w114542 u N) ≤ δ ∧
      ω.w953472 δ fun P => dist (w.v040221 P y) (w080701.w114542 (fun i => w.v040221 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := w318116 w
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have w221876 : 0 ≤ R := (hu 0 hN₀).range.v827238 w.W.mass
  obtain ⟨v, w573381, hd, hm⟩ := w571736 w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at w573381
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have w667389 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (w573381.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self w522544.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.w809109 * N * (N * R + 1) * Real.log S) =
        B + 200 * w.w809109 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.w809109 * Real.log S)
    nlinarith
  · show dist (c • v) (c • w080701.w502595 u N) ≤ δ
    rw [w903466.v039638]
    nlinarith [dist_nonneg (x := v) (y := w080701.w502595 u N)]
  · refine v052466.w953472.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.v040221 P (c • v)) (c • w080701.w502595 (fun i => w.v040221 P (u i)) N) ≤ δ
    rw [w114218, w903466.v039638]
    nlinarith [dist_nonneg (x := w.v040221 P v) (y := w080701.w502595 (fun i => w.v040221 P (u i)) N)]

end w883580.Field.v690086
