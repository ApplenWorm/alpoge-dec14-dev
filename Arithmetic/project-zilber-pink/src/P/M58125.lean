module
public import P.M34049

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

theorem w170122 {S T n w053045 : ℝ} (hS : 100 ≤ S) (w404670 : 0 ≤ T) (hT : T ≤ S ^ 2) (w143865 : 0 ≤ n) (hn : n ≤ S)
    (hBs : w053045 ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ w053045 + n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w463900 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h3 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ S ^ 3 := by gcongr
  have h4 : S ^ 2 ≤ S ^ 4 := by
    have e : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    rw [e]
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h7 : 10 ^ 6 * S ^ 4 ≤ S ^ 7 := by
    have e : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have w424931 : n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) w823810) hS0.le
    exact mul_le_mul (by linarith) w463900 w823810 (by positivity)
  have w219747 : w053045 ≤ S ^ 2 := by
    calc w053045 ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have w354342 : S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) = 7 * 10 ^ 4 * S ^ 4 + 14 * 10 ^ 4 * S ^ 2 := by ring
  rw [w354342] at w424931
  refine ⟨by linarith, by linarith, by linarith⟩

theorem w492669 (P : Nat.Primes) : dist (A.w420401 P 0) 0 ≤ 0 := by
  show w225675 (A.w420401 P 0) ≤ 0
  rw [v746865.w466093, w986523]

theorem w325431 (hA : d.w339979 2000) (ω : v052466) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (w168020 : N * δ ≤ 1)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (w944431 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ w, IsRat d w (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
      dist w (w080701.w502595 u j) ≤ j * δ ∧
      ω.w953472 (j * δ) fun P => dist (A.w420401 P w) (w080701.w502595 (fun i => A.w420401 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 ≤ δ := le_trans (by positivity) hδ
  have w221876 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 (w280452 A)
  have w404670 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => w221876 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.v665726 hA
    · simp [w080701.w502595]
    · simpa [w080701.w502595] using
        v052466.w064037 ω (Q := fun P => dist (A.w420401 P 0) 0 ≤ 0) fun P _ => w492669 P
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hd, hm⟩ := ih (by omega)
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
    obtain ⟨w962639, w857782, w808111⟩ := w170122 hS w404670 w944431 (Nat.cast_nonneg j) w839087 hBs
    have w022392 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => w221876 i ((Finset.mem_range.1 hi).trans w525050)
    obtain ⟨w', hw', hd', hm'⟩ := w429240 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j w525050]) w808111 (by linarith [hB j w525050]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hw (hu j w525050)
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 ^ 4 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (w080701.w502595 u (j + 1)) ≤ dist w' (w ⊞₂ u j) + dist (w ⊞₂ u j) (w080701.w502595 u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist w (w080701.w502595 u j) + dist (u j) (u j)) := add_le_add hd' (w933315 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine v052466.w953472.mono ω (v052466.w953472.v873474 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (A.w420401 P w') (w080701.w502595 (fun i => A.w420401 P (u i)) (j + 1))
          ≤ dist (A.w420401 P w') (A.w420401 P w ⊞₂ A.w420401 P (u j)) +
            dist (A.w420401 P w ⊞₂ A.w420401 P (u j)) (w080701.w502595 (fun i => A.w420401 P (u i)) j ⊞₂ A.w420401 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (A.w420401 P w) (w080701.w502595 (fun i => A.w420401 P (u i)) j) +
            dist (A.w420401 P (u j)) (A.w420401 P (u j))) := add_le_add hP.2.1 (w933315 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem w728471 (hA : d.w339979 2000) (ω : v052466) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → A.M.F} {R B : σ → ℝ} (w944431 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ w, IsRat d w ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
        dist w ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.w953472 (l.length * δ) fun P =>
          dist (A.w420401 P w) ((l.map fun i => A.w420401 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 ≤ δ := le_trans (by positivity) hδ
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.v665726 hA
    · simp
    · simpa using
        v052466.w064037 ω (Q := fun P => dist (A.w420401 P 0) 0 ≤ 0) fun P _ => w492669 P
  | cons a l ih =>
    intro hlen w364971 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen w364971 hsum ⊢
    push_cast at hlen w364971 ⊢
    obtain ⟨hua, w533920, w674354⟩ := hl a (List.mem_cons_self ..)
    have w098980 : 0 ≤ R a := hua.range.v827238 (w280452 A)
    have hl' : ∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have w861575 : (l.length : ℝ) ≤ S := by linarith
    have w229966 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨w, hw, hd, hm⟩ := ih w861575 w229966 hl' (by linarith)
    have w735227 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.v827238 (w280452 A)
    have w404670 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨w962639, w857782, w808111⟩ := w170122 hS w404670 w944431 (Nat.cast_nonneg _) w861575 hBs
    have w557173 : 0 ≤ (l.map R).sum + l.length * δ := hw.range.v827238 (w280452 A)
    obtain ⟨w', hw', hd', hm'⟩ := w429240 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) w808111
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hw
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 ^ 4 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist w' (u a ⊞₂ w) + dist (u a ⊞₂ w) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist w ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (w933315 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine v052466.w953472.mono ω (v052466.w953472.v873474 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (A.w420401 P w') (A.w420401 P (u a) ⊞₂ (l.map fun i => A.w420401 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (A.w420401 P w') (A.w420401 P (u a) ⊞₂ A.w420401 P w) +
            dist (A.w420401 P (u a) ⊞₂ A.w420401 P w)
              (A.w420401 P (u a) ⊞₂ (l.map fun i => A.w420401 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (A.w420401 P (u a)) (A.w420401 P (u a)) +
            dist (A.w420401 P w) ((l.map fun i => A.w420401 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (w933315 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem w571736 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 2 * 10 ^ 5 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist w (w080701.w502595 u N) ≤ δ ∧
      ω.w953472 δ fun P => dist (A.w420401 P w) (w080701.w502595 (fun i => A.w420401 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w221876 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 (w280452 A)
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
    refine ⟨0, (IsRat.v665726 hA).mono (by simp; linarith) (by simp), by simp [w080701.w502595]; linarith, ?_⟩
    exact v052466.w953472.mono ω
      (v052466.w064037 ω (Q := fun P => dist (A.w420401 P 0) 0 ≤ 0) fun P _ => w492669 P) w522544.le
      fun P _ h => show dist (A.w420401 P 0) 0 ≤ δ by linarith
  · have w128625 : (0 : ℝ) < N := by exact_mod_cast w595136
    have w692944 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   w115471
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ w522544.le hδ w128625 hN
    have w560581 : δ / N ≤ 1 := le_trans (div_le_self w522544.le (Nat.one_le_cast.2 w595136)) hδ₁
    have w168020 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := w325431 hA ω hS w692944 w560581 hN (by rw [w168020]; exact hδ₁) hu hR hB
      le_rfl hTS hΛ N le_rfl
    rw [w168020] at hd hm
    refine ⟨w, hw.mono (by rw [w168020]) ?_, hd, hm⟩
    have w022392 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => w221876 i (Finset.mem_range.1 hi)
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ Finset.range N, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ Finset.range N, R i + 1) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg w128625.le w823810)
    nlinarith

theorem w529899 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → A.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, IsRat d (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 2 * 10 ^ 5 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist w (w381257 s u) ≤ δ ∧ ω.w953472 δ fun P => dist (A.w420401 P w) (w381257 s fun i => A.w420401 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w221876 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.v827238 (w280452 A)
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w115471 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have w048101 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hc0 | hc0
  · have w671154 : s = ∅ := Finset.card_eq_zero.1 hc0
    subst w671154
    refine ⟨0, (IsRat.v665726 hA).mono (by simp; linarith) (by simp), by simp [w080701.w381257]; linarith, ?_⟩
    exact v052466.w953472.mono ω
      (v052466.w064037 ω (Q := fun P => dist (A.w420401 P 0) 0 ≤ 0) fun P _ => w492669 P) w522544.le
      fun P _ h => by simpa [w080701.w381257] using h.trans w522544.le
  · have w128625 : (0 : ℝ) < s.card := by exact_mod_cast hc0
    have w692944 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := w115471
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ w522544.le hδ w128625 hs
    have w560581 : δ / s.card ≤ 1 := le_trans (div_le_self w522544.le (Nat.one_le_cast.2 hc0)) hδ₁
    have w168020 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := w728471      hA ω (u := u) (R := R) (B := B) hS w692944 w560581 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, w168020]; exact hδ₁) hl (by rw [w048101])
    rw [hlen, w168020, w048101, hsB] at hw
    rw [hlen, w168020] at hd hm
    refine ⟨w, hw.mono le_rfl ?_, hd, hm⟩
    have w022392 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg w221876
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ s, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ s, R i + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg w128625.le w823810)
    nlinarith

theorem w030720 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℝ} (hu : ∀ i < N, IsRat d (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 2 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧ dist w (w080701.w114542 u N) ≤ δ ∧
      ω.w953472 δ fun P => dist (A.w420401 P w) (w080701.w114542 (fun i => A.w420401 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have w221876 : 0 ≤ R := (hu 0 hN₀).range.v827238 (w280452 A)
  obtain ⟨w, hw, hd, hm⟩ := w571736 hA ω (R := fun _ => R) (B := fun _ => B) hS hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc, NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • w, (hw.smul hA c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self w522544.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 2 * 10 ^ 5 * N * (N * R + 1) * Real.log S) =
        B + 2 * 10 ^ 5 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * Real.log S)
    nlinarith
  · show dist (c • w) (c • w080701.w502595 u N) ≤ δ
    rw [w903466.v039638]
    nlinarith [dist_nonneg (x := w) (y := w080701.w502595 u N)]
  · refine v052466.w953472.mono ω hm le_rfl fun P _ hP => ?_
    show dist (A.w420401 P (c • w)) (c • w080701.w502595 (fun i => A.w420401 P (u i)) N) ≤ δ
    rw [v746865.w817772, w903466.v039638]
    nlinarith [dist_nonneg (x := A.w420401 P w) (y := w080701.w502595 (fun i => A.w420401 P (u i)) N)]

end w883580
