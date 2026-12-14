module

public import P.M76324

@[expose] public section

open Bornology Real
noncomputable section
namespace w357961.v174784.w826420
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem w088320 (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem w411134 (p q r : v297605) (θ : ℝ) :
    v928440 (Set.range ![p, q, r]) θ + v928440 (Set.range ![p, q, r]) (θ + π) =
      (|w295566 θ (p - q)| + |w295566 θ (q - r)| + |w295566 θ (r - p)|) / 2 := by
  simp only [w390878, w579733, w491865, w088320]

theorem w988053 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    v928440 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (w295566 θ !₂[a', 0]) (w295566 θ !₂[c', L]) := by
  refine le_antisymm (w275308 fun i => ?_) (max_le
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : w295566 θ !₂[a, 0] ≤ w295566 θ !₂[a', 0] := by
    simpa only [w731891, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : w295566 θ !₂[c, L] ≤ w295566 θ !₂[c', L] := by
    simpa only [w731891, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem w122476 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    v928440 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (w295566 θ !₂[a, 0]) (w295566 θ !₂[c, L]) := by
  refine le_antisymm (w275308 fun i => ?_) (max_le
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (w859311 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : w295566 θ !₂[a', 0] ≤ w295566 θ !₂[a, 0] := by
    simpa only [w731891, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : w295566 θ !₂[c', L] ≤ w295566 θ !₂[c, L] := by
    simpa only [w731891, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem w910118 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    v928440 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = v928440 (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → w295566 θ !₂[x, -d] ≤ v928440 (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (w859311 k i θ)
    rw [w731891, w295566]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (w275308 ?_)
    (w275308 fun i => w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact w859311 k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem w142719 (k : V → v297605) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    v928440 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (w295566 θ !₂[a, -d]) (w295566 θ !₂[a', -d]) := by
  refine le_antisymm (w275308 ?_) (max_le
    (w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (w859311 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, w731891, w731891, w295566]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem w220086 {p : v297605} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    w295566 θ p ≤ max (w295566 θ 0) (w295566 θ !₂[0, H]) := by
  rw [w525639, w731891, w295566]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem w316584 (y : V → v297605) {u v : V} {H : ℝ} (hu : y u = 0) (w573381 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : v297605) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    v928440 (Set.range fun o : Option V => o.elim b y) θ - v928440 (Set.range y) θ =
      v928440 (Set.range ![0, !₂[0, H], b]) θ - v928440 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have w107963 : max (w295566 θ 0) (w295566 θ !₂[0, H]) ≤ v928440 (Set.range y) θ :=
    max_le (hu ▸ w859311 y u θ) (w573381 ▸ w859311 y v θ)
  rw [w219016, w390878, w592932, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := w220086 (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans w107963), max_eq_left hle, sub_self, sub_self]
  · have heq : v928440 (Set.range y) θ = max (w295566 θ 0) (w295566 θ !₂[0, H]) :=
      le_antisymm (w275308 fun w =>
        w220086 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) w107963
    rw [heq, max_comm]

theorem w346048 {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have w743125 : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := w743125.trans (le_tan (hs.trans w743125) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem w797063 {p : v297605} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    w295566 θ p ≤ w295566 θ !₂[0, H] := by
  rw [w731891, w295566, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have w784412 := w346048 (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at w784412
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans w784412
  · have w784412 := w346048 (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at w784412
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem w707306 (base : V → v297605) (k : V' → v297605) (t : v297605) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    v928440 (Set.range fun o : Option V => o.elim t base) θ ≤ v928440 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine w275308 ?_
  rintro (_ | v)
  · simpa [hi] using w859311 (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact w859311 (Sum.elim base fun i => t + k i) (.inl v) θ

theorem w869631 [Nonempty V'] (base : V → v297605) (k : V' → v297605) (t : v297605)
    (h : ∀ v, w295566 θ (base v) ≤ w295566 θ t) :
    v928440 (Set.range fun o : Option V => o.elim t base) θ + v928440 (Set.range k) θ ≤
      v928440 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : v928440 (Set.range fun o : Option V => o.elim t base) θ ≤ w295566 θ t := by
    refine w275308 ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : v928440 (Set.range k) θ ≤ v928440 (Set.range (Sum.elim base fun i => t + k i)) θ - w295566 θ t :=
    w275308 fun i => by
      rw [le_sub_iff_add_le', ← w781505]
      exact w859311 (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem w121629 [Nonempty V'] {k : V' → v297605} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    v928440 (Set.range k) θ ≤ δ :=
  w275308 fun i => (le_abs_self _).trans ((w110923 θ _).trans (hk i))

omit [Fintype V'] in
theorem w982925 [Nonempty V'] {k : V' → v297605} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : v928440 (Set.range k) θ ≤ δ * s := by
  refine w275308 fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have w578897 : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul w578897 ((sin_le h0).trans h1) hs hδ
  rw [w295566]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end w357961.v174784.w826420
