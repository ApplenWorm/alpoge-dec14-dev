module

public import P.M76324

@[expose] public section

open Bornology Real
noncomputable section
namespace w357961.v174784.w826420
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem w411134 (p q r : v297605) (θ : ℝ) :
    v928440 (Set.range ![p, q, r]) θ + v928440 (Set.range ![p, q, r]) (θ + π) =
      (|w295566 θ (p - q)| + |w295566 θ (q - r)| + |w295566 θ (r - p)|) / 2 := by
  rw [w390878, w390878, w579733, w579733, w579733, w491865,
    w491865, w491865]
  rcases abs_cases (w295566 θ p - w295566 θ q) with ⟨h1, w860464⟩ | ⟨h1, w860464⟩ <;>
  rcases abs_cases (w295566 θ q - w295566 θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (w295566 θ r - w295566 θ p) with ⟨h3, w977972⟩ | ⟨h3, w977972⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem w988053 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    v928440 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (w295566 θ !₂[a', 0]) (w295566 θ !₂[c', L]) := by
  refine le_antisymm (w275308 fun i => ?_) (max_le
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [w731891, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem w122476 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    v928440 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (w295566 θ !₂[a, 0]) (w295566 θ !₂[c, L]) := by
  refine le_antisymm (w275308 fun i => ?_) (max_le
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [w731891, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem w910118 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    v928440 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = v928440 (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (w275308 ?_) (w275308 fun v =>
    w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact w859311 k v θ
  · fin_cases j
    · refine le_trans ?_ (w859311 k i θ)
      simp [w731891, w295566, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (w859311 k i' θ)
      simp [w731891, w295566, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem w142719 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    v928440 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (w295566 θ !₂[a, -d]) (w295566 θ !₂[a', -d]) := by
  refine le_antisymm (w275308 ?_)
    (max_le (w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, w731891, w731891, w295566, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem w220086 {p : v297605} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    w295566 θ p ≤ max (w295566 θ 0) (w295566 θ !₂[0, H]) := by
  rw [w525639, w731891, w295566, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem w316584 (y : V → v297605) {u v : V} {H : ℝ} (hu : y u = 0) (w573381 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : v297605)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    v928440 (Set.range fun o : Option V => o.elim b y) θ - v928440 (Set.range y) θ =
      v928440 (Set.range ![0, !₂[0, H], b]) θ - v928440 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (w295566 θ 0) (w295566 θ !₂[0, H]) ≤ v928440 (Set.range y) θ :=
    max_le (by rw [← hu]; exact w859311 y u θ) (by rw [← w573381]; exact w859311 y v θ)
  rw [w219016, w390878, w592932]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := w220086 (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : v928440 (Set.range y) θ = max (w295566 θ 0) (w295566 θ !₂[0, H]) :=
      le_antisymm (w275308 fun w => w220086 (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (w295566 θ b), max_assoc]

theorem w346048 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have w743125 : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := w743125.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem w797063 {p : v297605} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    w295566 θ p ≤ w295566 θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have w010919 := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [w295566, w731891, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := w346048 (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := w346048 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem w707306 (base : V → v297605) (k : V' → v297605) (t : v297605) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    v928440 (Set.range fun o : Option V => o.elim t base) θ ≤
      v928440 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine w275308 ?_
  rintro (_ | v)
  · show w295566 θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      w859311 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact w859311 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem w869631 [Nonempty V'] (base : V → v297605) (k : V' → v297605) (t : v297605)
    (h : ∀ v, w295566 θ (base v) ≤ w295566 θ t) :
    v928440 (Set.range fun o : Option V => o.elim t base) θ + v928440 (Set.range k) θ ≤
      v928440 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : v928440 (Set.range fun o : Option V => o.elim t base) θ ≤ w295566 θ t :=
    w275308 fun o => by cases o; exacts [le_rfl, h _]
  have h2 : v928440 (Set.range k) θ ≤
      v928440 (Set.range (Sum.elim base fun i => t + k i)) θ - w295566 θ t :=
    w275308 fun i => by
      rw [le_sub_iff_add_le, add_comm, ← w781505]
      exact w859311 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem w121629 [Nonempty V'] {k : V' → v297605} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    v928440 (Set.range k) θ ≤ δ :=
  w275308 fun i => (le_abs_self _).trans ((w110923 θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem w982925 [Nonempty V'] {k : V' → v297605} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : v928440 (Set.range k) θ ≤ δ * s := by
  refine w275308 fun i => ?_
  obtain ⟨w806280, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have w860464 : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans w860464
  rw [w295566]
  nlinarith [mul_le_mul_of_nonneg_right w806280 hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right w860464 hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end w357961.v174784.w826420
