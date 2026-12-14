module
public import P.M10717

@[expose] public section

namespace w387988.w875162

open Finset Filter Topology

namespace w925277

theorem w300343 {Λ : PeriodPair} (hΛ : w707386 Λ) (a b : ℝ) :
    3 / 4 * a ^ 2 * ‖Λ.ω₁‖ ^ 2 ≤ ‖(a : ℂ) * Λ.ω₁ + b * Λ.ω₂‖ ^ 2 ∧
      3 / 4 * b ^ 2 * ‖Λ.ω₁‖ ^ 2 ≤ ‖(a : ℂ) * Λ.ω₁ + b * Λ.ω₂‖ ^ 2 := by
  have h₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  obtain ⟨hle, w795422⟩ := hΛ
  set τ := Λ.ω₂ / Λ.ω₁ with hτ
  have hω₂ : Λ.ω₂ = τ * Λ.ω₁ := by rw [hτ]; field_simp
  have hnorm : ‖(a : ℂ) * Λ.ω₁ + b * Λ.ω₂‖ ^ 2 =
      ((a + b * τ.re) ^ 2 + (b * τ.im) ^ 2) * ‖Λ.ω₁‖ ^ 2 := by
    rw [hω₂, show (a : ℂ) * Λ.ω₁ + b * (τ * Λ.ω₁) = (a + b * τ) * Λ.ω₁ by ring, norm_mul, mul_pow,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    ring
  have hτ1 : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h1 : 1 ≤ ‖τ‖ := by
      rw [hτ, norm_div, le_div_iff₀ (norm_pos_iff.2 h₁)]
      simpa using hle
    have h2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith
  have w584730 : τ.re ^ 2 ≤ 1 / 4 := by
    have := abs_le.1 w795422
    nlinarith
  rw [hnorm]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (a / 2 + 2 * b * τ.re),
      mul_nonneg (sq_nonneg b) (show 0 ≤ τ.im ^ 2 - 3 * τ.re ^ 2 by nlinarith)]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (a + b * τ.re),
      mul_nonneg (sq_nonneg b) (show 0 ≤ τ.im ^ 2 - 3 / 4 by nlinarith)]

theorem w268663 (v : Fin 2 → ℤ) : ‖v‖ = max |(v 0 : ℝ)| |(v 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · simp [Int.norm_eq_abs]
    · simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm v 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm v 1

theorem w694219 {v : Fin 2 → ℤ} (w573381 : v ≠ 0) : 1 ≤ ‖v‖ := by
  rw [w268663]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => w573381 (funext fun i => by fin_cases i <;> simp [h0, h1])
    have : (1 : ℝ) ≤ |(v 1 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h1
    exact this.trans (le_max_right _ _)
  · have : (1 : ℝ) ≤ |(v 0 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    exact this.trans (le_max_left _ _)

theorem w635190 {Λ : PeriodPair} (hΛ : w707386 Λ) (v : Fin 2 → ℤ) :
    3 / 4 * ‖v‖ ^ 2 * ‖Λ.ω₁‖ ^ 2 ≤ ‖(v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂‖ ^ 2 := by
  have h := w300343 hΛ (v 0) (v 1)
  simp only [Complex.ofReal_intCast] at h
  rw [w268663]
  rcases le_total |(v 0 : ℝ)| |(v 1 : ℝ)| with w573381 | w573381
  · rw [max_eq_right w573381, sq_abs]
    exact h.2
  · rw [max_eq_left w573381, sq_abs]
    exact h.1

theorem w559209 {Λ : PeriodPair} (hΛ : w707386 Λ) {s t : ℝ} (hs : |s| ≤ 1 / 2)
    (ht : |t| ≤ 1 / 2) {v : Fin 2 → ℤ} (w573381 : v ≠ 0) :
    3 / 16 * ‖v‖ ^ 2 * ‖Λ.ω₁‖ ^ 2 ≤
      ‖((s : ℂ) * Λ.ω₁ + t * Λ.ω₂) - ((v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂)‖ ^ 2 := by
  have hv1 := w694219 w573381
  have heq : ((s : ℂ) * Λ.ω₁ + t * Λ.ω₂) - ((v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂) =
      ((s - v 0 : ℝ) : ℂ) * Λ.ω₁ + ((t - v 1 : ℝ) : ℂ) * Λ.ω₂ := by
    push_cast
    ring
  have h := w300343 hΛ (s - v 0) (t - v 1)
  rw [heq]
  have key : ∀ (c : ℝ) (n : ℤ), |c| ≤ 1 / 2 → 1 ≤ ‖v‖ → ‖v‖ = |(n : ℝ)| →
      ‖v‖ ^ 2 / 4 ≤ (c - n) ^ 2 := by
    intro c n hc h1 hn
    have h2 : ‖v‖ / 2 ≤ |c - n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) c
      rw [abs_sub_comm] at this
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_abs] at h3
    linarith
  rw [w268663] at hv1 ⊢
  rcases le_total |(v 0 : ℝ)| |(v 1 : ℝ)| with hle | hle
  · rw [max_eq_right hle] at hv1 ⊢
    have := key t (v 1) ht (by rw [w268663, max_eq_right hle]; exact hv1) (by rw [w268663, max_eq_right hle])
    rw [w268663, max_eq_right hle] at this
    nlinarith [h.2, sq_nonneg ‖Λ.ω₁‖]
  · rw [max_eq_left hle] at hv1 ⊢
    have := key s (v 0) hs (by rw [w268663, max_eq_left hle]; exact hv1) (by rw [w268663, max_eq_left hle])
    rw [w268663, max_eq_left hle] at this
    nlinarith [h.1, sq_nonneg ‖Λ.ω₁‖]

def v232916 (v : Fin 2 → ℤ) : ℕ := max (v 0).natAbs (v 1).natAbs

theorem w649115 (v : Fin 2 → ℤ) : (v232916 v : ℝ) = ‖v‖ := by
  rw [w268663, v232916, Nat.cast_max]
  simp [Nat.cast_natAbs, Int.cast_abs]

def w884670 (N : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

theorem w439845 {N : ℕ} {v : Fin 2 → ℤ} : v ∈ w884670 N ↔ v232916 v ≤ N := by
  simp only [w884670, Fintype.mem_piFinset, Fin.forall_fin_two, mem_Icc, v232916, max_le_iff]
  omega

theorem w113221 (N : ℕ) : (w884670 N).card = (2 * N + 1) ^ 2 := by
  rw [w884670, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, sq]
  congr 1 <;> omega

theorem w142641 {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ((w884670 N).filter (v232916 · = m)).card = 8 * m := by
  have hle : ∀ k ≤ N, (w884670 N).filter (v232916 · ≤ k) = w884670 k := by
    intro k hk
    ext v
    simp only [mem_filter, w439845]
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsplit : (w884670 N).filter (v232916 · ≤ k + 1) =
      (w884670 N).filter (v232916 · ≤ k) ∪ (w884670 N).filter (v232916 · = k + 1) := by
    ext v
    simp only [mem_filter, mem_union, w439845]
    omega
  have hdisj : Disjoint ((w884670 N).filter (v232916 · ≤ k)) ((w884670 N).filter (v232916 · = k + 1)) := by
    rw [disjoint_filter]
    intro v _ h
    omega
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit, hle _ hmN, hle _ (by omega), w113221, w113221] at hc
  nlinarith

theorem w970733 (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) (h0 : g 0 = 0) (B : ℝ)
    (hB : ∀ N, ∑ m ∈ range (N + 1), 8 * (m : ℝ) * g m ≤ B) (s : Finset (Fin 2 → ℤ)) :
    ∑ v ∈ s, g (v232916 v) ≤ B := by
  set N := s.sup v232916
  have hsub : s ⊆ w884670 N := fun v w573381 => w439845.2 (le_sup (f := v232916) w573381)
  calc ∑ v ∈ s, g (v232916 v) ≤ ∑ v ∈ w884670 N, g (v232916 v) :=
        sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hg _
    _ = ∑ m ∈ range (N + 1), ∑ v ∈ w884670 N with v232916 v = m, g (v232916 v) :=
        (sum_fiberwise_of_maps_to (fun v w573381 => mem_range.2 (Nat.lt_succ_of_le (w439845.1 w573381))) _).symm
    _ = ∑ m ∈ range (N + 1), 8 * (m : ℝ) * g m := by
        refine sum_congr rfl fun m hm => ?_
        rw [sum_congr rfl fun v w573381 => by rw [(mem_filter.1 w573381).2], sum_const, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [h0]
        · rw [w142641 hm0 (Nat.lt_succ_iff.1 (mem_range.1 hm))]
          push_cast
          ring
    _ ≤ B := hB N

noncomputable def v440542 (R : ℝ) (k : ℕ) (m : ℕ) : ℝ := if R ≤ (m : ℝ) then ((m : ℝ) ^ k)⁻¹ else 0

theorem w507867 (R : ℝ) (k m : ℕ) : 0 ≤ v440542 R k m := by
  unfold v440542
  split_ifs <;> positivity

theorem w340951 {R : ℝ} (hR : 0 < R) (k : ℕ) : v440542 R k 0 = 0 := by
  simp [v440542, not_le.2 hR]

theorem w517165 (N : ℕ) :
    ∑ m ∈ range (N + 1), 8 * (m : ℝ) * v440542 1 3 m ≤ 16 - 16 / (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp [v440542]
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have w220495 : 8 * ((N + 1 : ℕ) : ℝ) * v440542 1 3 (N + 1) = 8 / ((N : ℝ) + 1) ^ 2 := by
      rw [v440542, ite_eq_left (by push_cast; linarith)]
      push_cast
      field_simp
    have w424931 : 8 / ((N : ℝ) + 1) ^ 2 ≤ 16 / (2 * N + 1) - 16 / (2 * ((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [w220495]
    linarith

theorem w383079 {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ m ∈ range (N + 1), 8 * (m : ℝ) * v440542 R 4 m +
      (if R ≤ (N : ℝ) then 16 / (2 * (N : ℝ) + 1) ^ 2 else 16 / R ^ 2) ≤ 16 / R ^ 2 := by
  induction N with
  | zero => simp [v440542, not_le.2 (show (0 : ℝ) < R by linarith)]
  | succ N ih =>
    rw [sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    by_cases w266954 : R ≤ (N : ℝ) + 1
    · have ht : 8 * ((N : ℝ) + 1) * v440542 R 4 (N + 1) = 8 / ((N : ℝ) + 1) ^ 3 := by
        simp only [v440542, Nat.cast_add, Nat.cast_one, ite_eq_left w266954]
        field_simp
      rw [ht, ite_eq_left w266954]
      by_cases w915556 : R ≤ (N : ℝ)
      · rw [ite_eq_left w915556] at ih
        have e : 16 / (2 * (N : ℝ) + 1) ^ 2 - 16 / (2 * ((N : ℝ) + 1) + 1) ^ 2 =
            128 * ((N : ℝ) + 1) / ((2 * (N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) + 1) ^ 2) := by
          field_simp
          ring
        have w424931 : 8 / ((N : ℝ) + 1) ^ 3 ≤
            128 * ((N : ℝ) + 1) / ((2 * (N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) + 1) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          ring_nf
          nlinarith [sq_nonneg (N : ℝ)]
        linarith
      · rw [ite_eq_right w915556] at ih
        have hn1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
        have h1 : 8 / ((N : ℝ) + 1) ^ 3 ≤ 8 / ((N : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
        have h2 : 16 / (2 * ((N : ℝ) + 1) + 1) ^ 2 ≤ 4 / ((N : ℝ) + 1) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h3 : 12 / ((N : ℝ) + 1) ^ 2 ≤ 16 / R ^ 2 :=
          (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ (by linarith) w266954 2))
        have h5 : ∑ m ∈ range (N + 1), 8 * (m : ℝ) * v440542 R 4 m = 0 := by
          refine sum_eq_zero fun m hm => ?_
          have hm' : (m : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hm)
          have : ¬ R ≤ (m : ℝ) := fun h => w915556 (h.trans hm')
          simp [v440542, this]
        have w911673 : 8 / ((N : ℝ) + 1) ^ 2 + 4 / ((N : ℝ) + 1) ^ 2 ≤ 16 / R ^ 2 := by
          rw [← add_div]
          norm_num
          exact h3
        rw [h5]
        linarith
    · have w915556 : ¬ R ≤ (N : ℝ) := fun h => w266954 (h.trans (by linarith))
      have ht : v440542 R 4 (N + 1) = 0 := by
        simp only [v440542, Nat.cast_add, Nat.cast_one, ite_eq_right w266954]
      rw [ite_eq_right w915556] at ih
      rw [ht, ite_eq_right w266954]
      linarith

theorem w456285 {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ m ∈ range (N + 1), 8 * (m : ℝ) * v440542 R 4 m ≤ 16 / R ^ 2 := by
  have h := w383079 hR N
  have : 0 ≤ (if R ≤ (N : ℝ) then 16 / (2 * (N : ℝ) + 1) ^ 2 else 16 / R ^ 2) := by
    split_ifs <;> positivity
  linarith

theorem w826908 {Λ : PeriodPair} (hΛ : w707386 Λ) {R : ℝ} (hR : 1 ≤ R) :
    ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4) := by
  have hA : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 (by simpa using Λ.indep.ne_zero 0)
  have w167635 : ∀ v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      16 / 9 / ‖Λ.ω₁‖ ^ 4 * v440542 R 4 (v232916 v) := by
    intro v
    rw [v440542, w649115]
    split_ifs with w573381
    · have w961853 : 0 < ‖v‖ := by linarith
      have h := w635190             hΛ v
      have h4 : 9 / 16 * ‖v‖ ^ 4    * ‖Λ.ω₁‖ ^ 4 ≤ ‖(v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂‖ ^ 4 := by
        have := pow_le_pow_left₀    (by positivity) h 2
        rw [← pow_mul] at this
        nlinarith [this]
      rw [inv_pow]
      calc _ ≤ (9 / 16 * ‖v‖ ^ 4    * ‖Λ.ω₁‖ ^ 4)⁻¹ := inv_anti₀ (by positivity) h4
        _ = _ := by field_simp
    · rw [mul_zero]
  have w201631 : ∀ v : Fin 2 → ℤ, 0 ≤ (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
    intro v
    split_ifs <;> positivity
  refine Real.tsum_le_of_sum_le w201631 fun s => ?_
  calc ∑ v ∈ s, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0)
      ≤ ∑ v ∈ s, 16 / 9 / ‖Λ.ω₁‖ ^ 4 * v440542 R 4 (v232916 v) := sum_le_sum fun v _ => w167635 v
    _ = 16 / 9 / ‖Λ.ω₁‖ ^ 4 * ∑ v ∈ s, v440542 R 4 (v232916 v) := (mul_sum _ _ _).symm
    _ ≤ 16 / 9 / ‖Λ.ω₁‖ ^ 4 * (16 / R ^ 2) := by
        gcongr
        exact w970733 _ (w507867 R 4) (w340951 (by linarith) 4) _
          (w456285 hR) s
    _ ≤ 30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hA 4, pow_pos (show 0 < R by linarith) 2]

theorem w813690 {ι : Type*} {f : ι → ℂ} {a : ℂ} {c : ℝ} (hf : HasSum f a)
    (h : ∀ S : Finset ι, ∑ i ∈ S, ‖f i‖ ≤ c) : ‖a‖ ≤ c := by
  have ht : Tendsto (fun S : Finset ι => ∑ i ∈ S, f i) atTop (𝓝 a) := hf
  exact le_of_tendsto' ht.norm fun S => (norm_sum_le _ _).trans (h S)

theorem w028927 {w lam : ℂ} {A T m : ℝ} (hA : 0 < A) (hT : 1 ≤ T) (hm : 1 ≤ m)
    (hw : ‖w‖ ≤ T * A) (hd : 3 / 16 * m ^ 2 * A ^ 2 ≤ ‖w - lam‖ ^ 2)
    (hl : 3 / 4 * m ^ 2 * A ^ 2 ≤ ‖lam‖ ^ 2) :
    ‖1 / (w - lam) ^ 2 - 1 / lam ^ 2‖ ≤ 14 * T ^ 2 / A ^ 2 * (m ^ 3)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hD : 2 * m * A / 5 ≤ ‖w - lam‖ := by
    have hsq : (2 * m * A / 5) ^ 2 ≤ ‖w - lam‖ ^ 2 := by nlinarith [sq_nonneg (m * A)]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq
  have w348293 : 0 < ‖w - lam‖ := lt_of_lt_of_le (by positivity) hD
  have w445726 : 0 < ‖lam‖ ^ 2 := lt_of_lt_of_le (by positivity) hl
  have w579870 : w - lam ≠ 0 := norm_pos_iff.1 w348293
  have w308160 : lam ≠ 0 := by
    rintro rfl
    simp at w445726
  have w759487 : 1 / (w - lam) ^ 2 - 1 / lam ^ 2 = w * (w - 2 * (w - lam)) / ((w - lam) ^ 2 * lam ^ 2) := by
    field_simp
    ring
  have hnum : ‖w - 2 * (w - lam)‖ ≤ T * A + 2 * ‖w - lam‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    linarith
  rw [w759487, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖w‖ * ‖w - 2 * (w - lam)‖ / (‖w - lam‖ ^ 2 * ‖lam‖ ^ 2)
      ≤ T * A * (T * A + 2 * ‖w - lam‖) / (‖w - lam‖ ^ 2 * ‖lam‖ ^ 2) := by
        gcongr
    _ = (T ^ 2 * A ^ 2 / ‖w - lam‖ ^ 2 + 2 * T * A / ‖w - lam‖) / ‖lam‖ ^ 2 := by
        field_simp
    _ ≤ (T ^ 2 * A ^ 2 / (3 / 16 * m ^ 2 * A ^ 2) + 2 * T * A / (2 * m * A / 5)) /
          (3 / 4 * m ^ 2 * A ^ 2) := by
        gcongr
    _ ≤ 14 * T ^ 2 / A ^ 2 * (m ^ 3)⁻¹ := by
        have e1 : T ^ 2 * A ^ 2 / (3 / 16 * m ^ 2 * A ^ 2) = 16 / 3 * T ^ 2 / m ^ 2 := by
          field_simp
        have e2 : 2 * T * A / (2 * m * A / 5) = 5 * T / m := by
          field_simp
        have w694113 : 14 * T ^ 2 / A ^ 2 * (m ^ 3)⁻¹ * (3 / 4 * m ^ 2 * A ^ 2) = 21 / 2 * T ^ 2 / m := by
          field_simp
          ring
        rw [e1, e2, div_le_iff₀ (by positivity), w694113]
        have h1 : 16 / 3 * T ^ 2 / m ^ 2 ≤ 16 / 3 * T ^ 2 / m :=
          div_le_div_of_nonneg_left (by positivity) hm0 (by nlinarith)
        have h2 : 5 * T / m ≤ 5 * T ^ 2 / m := div_le_div_of_nonneg_right (by nlinarith) hm0.le
        have h3 : 16 / 3 * T ^ 2 / m + 5 * T ^ 2 / m = 31 / 3 * T ^ 2 / m := by ring
        have h4 : 31 / 3 * T ^ 2 / m ≤ 21 / 2 * T ^ 2 / m :=
          div_le_div_of_nonneg_right (by nlinarith) hm0.le
        linarith

theorem w887330 {Λ : PeriodPair} (hΛ : w707386 Λ) (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) :
    ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 := by
  have h₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hA : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h₁
  set T := ‖Λ.ω₂ / Λ.ω₁‖ with w954161
  have hT : 1 ≤ T := by
    rw [w954161, norm_div, le_div_iff₀ hA, one_mul]
    exact hΛ.1
  have hω₂ : ‖Λ.ω₂‖ = T * ‖Λ.ω₁‖ := by rw [w954161, norm_div, div_mul_cancel₀ _ hA.ne']
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, z = x * Λ.ω₁ + y * Λ.ω₂ := by
    refine ⟨Λ.basis.repr z 0, Λ.basis.repr z 1, ?_⟩
    have h := Λ.basis.sum_repr z
    rw [Fin.sum_univ_two, Λ.basis_zero, Λ.basis_one, Complex.real_smul, Complex.real_smul] at h
    exact h.symm
  let l : Λ.lattice := Λ.latticeEquivProd.symm (round x, round y)
  have hl : (l : ℂ) = (round x : ℤ) * Λ.ω₁ + (round y : ℤ) * Λ.ω₂ := Λ.latticeEquiv_symm_apply _
  have hs : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have ht : |y - round y| ≤ 1 / 2 := abs_sub_round y
  have hw : z - l = ((x - round x : ℝ) : ℂ) * Λ.ω₁ + ((y - round y : ℝ) : ℂ) * Λ.ω₂ := by
    rw [hl, hxy]
    push_cast
    ring
  have w132338 : ‖z - l‖ ≤ T * ‖Λ.ω₁‖ := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hω₂]
    have h1 := mul_le_mul_of_nonneg_right hs hA.le
    have h2 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T * ‖Λ.ω₁‖)
    have h3 : ‖Λ.ω₁‖ ≤ T * ‖Λ.ω₁‖ := by nlinarith
    linarith
  have w780382 : δ ≤ ‖z - l‖ := hz l l.2
  rw [← Λ.weierstrassP_sub_coe z l]
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, (e v : ℂ) = v 0 * Λ.ω₁ + v 1 * Λ.ω₂ := fun v => Λ.latticeEquiv_symm_apply _
  have hsum := (e.hasSum_iff).2 (Λ.hasSum_weierstrassP (z - l))
  have w167635 : ∀ v : Fin 2 → ℤ, ‖((fun l' : Λ.lattice => 1 / (z - l - l') ^ 2 - 1 / (l' : ℂ) ^ 2) ∘ e) v‖ ≤
      (if v = 0 then δ⁻¹ ^ 2 else 0) + 14 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 * v440542 1 3 (v232916 v) := by
    intro v
    simp only [Function.comp_apply, he]
    rw [v440542, w649115]
    by_cases w573381 : v = 0
    · subst w573381
      have w252856 : δ ^ 2 ≤ ‖z - l‖ ^ 2 := pow_le_pow_left₀ hδ.le w780382 2
      have hn : ¬ (1 : ℝ) ≤ ‖(0 : Fin 2 → ℤ)‖ := by simp
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, ite_true, hn, ite_false, mul_zero, norm_div, norm_one,
        norm_pow, inv_pow]
      rw [one_div]
      exact inv_anti₀ (by positivity) w252856
    · have hv1 := w694219 w573381
      rw [ite_eq_right w573381, zero_add, ite_eq_left hv1, hw]
      refine w028927 hA hT hv1 (hw ▸ w132338) ?_ (w635190 hΛ v)
      exact w559209 hΛ hs ht w573381
  refine w813690 hsum fun S => ?_
  have w570746 : ∑ v ∈ S, v440542 1 3 (v232916 v) ≤ 16 :=
    w970733 _ (w507867 1 3) (w340951 one_pos 3) 16
      (fun N => (w517165 N).trans (by
        have : (0 : ℝ) ≤ 16 / (2 * (N : ℝ) + 1) := by positivity
        linarith)) S
  have w579418 : ∑ v ∈ S, (if v = 0 then δ⁻¹ ^ 2 else 0) ≤ δ⁻¹ ^ 2 := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  calc ∑ v ∈ S, ‖((fun l' : Λ.lattice => 1 / (z - l - l') ^ 2 - 1 / (l' : ℂ) ^ 2) ∘ e) v‖
      ≤ ∑ v ∈ S, ((if v = 0 then δ⁻¹ ^ 2 else 0) + 14 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 * v440542 1 3 (v232916 v)) :=
        sum_le_sum fun v _ => w167635 v
    _ = ∑ v ∈ S, (if v = 0 then δ⁻¹ ^ 2 else 0) +
          14 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 * ∑ v ∈ S, v440542 1 3 (v232916 v) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ δ⁻¹ ^ 2 + 14 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 * 16 := by gcongr
    _ ≤ δ⁻¹ ^ 2 + 300 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 := by
        have : 14 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 * 16 ≤ 300 * T ^ 2 / ‖Λ.ω₁‖ ^ 2 := by
          rw [mul_comm, ← mul_div_assoc, ← mul_assoc]
          gcongr
          norm_num
        linarith

end w925277

theorem w806611 : w925277 := fun _ hΛ =>
  ⟨fun z δ hδ hz => w925277.w887330 hΛ z δ hδ hz,
    fun _ hR => w925277.w826908 hΛ hR⟩

end w387988.w875162
