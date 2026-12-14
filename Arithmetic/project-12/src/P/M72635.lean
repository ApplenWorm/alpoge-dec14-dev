import P.M20330

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w000174 {w : Valuation F Γ} {δ q : F → F} (ap : v090508 2 w δ) (fr : w702175 w δ q) (w570428 : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * w403562 D δ g h) ≤ Y) (h2 : w (c * v407895 D g) ≤ Y) (h3 : w (c * v407895 D h) ≤ Y) :
    w (c ^ 2 * v489398 D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [w570428, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * v489398 D δ q (-g) h = (c * w403562 D δ g h - (δ g + δ (-g)) / (2 * g) * (c * v407895 D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * v407895 D h) ^ 2 + q h / h ^ 2 * (c * v407895 D g) ^ 2 + c * v407895 D g * (c * v407895 D h) := by
    simp only [v489398, w403562, symbol, v407895, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem w316556 (hD : w294410) : w833231 := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr w702372 l1 ⟨σ, E, w118748, w680519, w277091⟩
  have w419095 := hS K F D u s w δ q h2 ap fr
  have w570428 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, w780697, w991243⟩ := (w959239 s (w.map_add_lt w702372 l1)).resolve_left fun c => w702372.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have w097164 : w (u 3 / u 2) = 1 := by rw [map_div₀, w991243.trans w780697.symm, div_self (pos v2).ne']
  have w021384 := lt v2 (w780697 ▸ w702372)
  have w641148 : ∀ {a b : F}, w a < n746359 w u → w b = n746359 w u → w (a + b) = n746359 w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ w492462 D w δ u → v885041 w u G < w492462 D w δ u :=
    fun e hf hk => by
      rw [v885041, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 w419095.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have w951349 : ∀ G, v885041 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := w971804 w u 1
  have R : (f670928 D w u * o153732 D w u) ^ 7 ≤ w492462 D w δ u := by
    by_cases z : o153732 D w u < f670928 D w u
    · rw [w419095.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ w381277 D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.v639631 (Equiv.swap 1 i.succ)) w (by rw [w627610]; exact hi)).1
      rw [w877134] at this
      fin_cases i
      · exact z (by rw [w694462, o153732, w216426, w216426] at hi; exact hi)
      · exact this.ne (w641148 w702372 w780697)
      · exact this.ne (w641148 w702372 w991243)
    have : o153732 D w u ≤ f670928 D w u := max_le (w848307 _ _ _ _) (w848307 _ _ _ _)
    calc _ ≤ (f670928 D w u * f670928 D w u) ^ 7 := by gcongr
      _ = f670928 D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ w492462 D w δ u := by rw [w492462, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ o153732 D w u → w (v602622 D u i j 3 * v602622 D u k l 3) ^ 7 ≤ w492462 D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← w535065 w991243, ← w535065 w991243]; gcongr; exact w848307 _ _ _ _) R
  suffices h : ∃ E' M, w293445 D w δ q u E' ∧ v885041 w u (E' - M) < w492462 D w δ u ∧
      w M = w (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E w118748 w680519).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 w419095.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [w971804, w118748] at w277091
    rw [w951349] at a c
    rw [← w.map_eq_of_sub_lt (w093844 (a.trans_eq w277091.symm))] at w277091
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (w093844 (c.trans_eq w277091.symm)), m, ← w951349, v885041,
      show (∏ i, u i) ^ 2 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (v602622 D u 0 1 3 * v602622 D u 1 3 3) by
          rw [P]; unfold v602622; generalize v407895 D (u 1 / u 3) = x; generalize v407895 D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, w097164, one_pow, one_mul, map_mul] at w277091
    rwa [w535065 w991243, w535065 w991243]
  obtain ⟨w802905, w538570⟩ := s.w934873
  by_cases N : w623087 D w u
  · have w564077 := s.off 0 1 (by decide)
    have w704676 : w (u 0) = w (u 1) := w845403 (by rw [add_comm]; exact N.2.1)
    have w344252 : w (u 1 / u 0) = 1 := by rw [map_div₀, w704676, div_self (pos v1).ne']
    have w557745 : (u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) + u 0 * v407895 D (u 0 / u 1) / u 3 := by
      rw [w829665 w564077 v3, w829665 v1 v3, w829665 v0 v1, map_add]; field_simp; ring
    have w747348 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.v715385
    have on : v407895 D (-(u 1 / u 3)) = v407895 D (u 1 / u 3) := by simp [v407895, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, w097164, one_mul]⟩
    have e : w057948 D δ q u / u 0 - u 3 / u 2 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [w057948, neg_div, w747348, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, w557745]
      generalize v489398 D δ q _ _ = f; generalize v407895 D (u 1 / u 3) = x; generalize v407895 D (u 0 / u 1) = y
      field_simp; ring
    have Z := w419095.2.2 N.1
    have key : ∀ y : F, v885041 w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < w492462 D w δ u → w (u 1 * w793085 D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3)) ≤ w y → w (u 0 * v407895 D (u 0 / u 1) / u 3) ≤ w y →
        v885041 w u (w057948 D δ q u / u 0 - u 3 / u 2 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2)) < w492462 D w δ u := fun y h a b c => by
      have := w000174 (D := D) ap fr w570428 (div_ne_zero v1 v3) (div_ne_zero w564077 v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold w793085; generalize w403562 D δ _ _ = j; field_simp) b (w557745 ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, w951349, w951349, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have w456038 := key (u 1 * w793085 D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * w793085 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize w793085 D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, w344252, w097164, one_pow, mul_one]; exact pow_lt_one₀ zero_le' w021384 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), w991243]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [w541482, if_pos N])) le_rfl
    have w475049 := key ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * v602622 D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold v602622; generalize v407895 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, w344252, w097164, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [v081207, w704676, w780697, w991243, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, w991243, ← w535065 w991243]
          have := w848307 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have w303567 := key (u 0 * v407895 D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := v602622 D u 0 1 3 * v602622 D u 0 1 3) (by rw [P]; unfold v602622; generalize v407895 D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, w097164, one_pow, mul_one]; exact pow_lt_one₀ zero_le' w021384 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (w456038 a b); have c2 := fun a b => c (w475049 a le_rfl b); have w915672 := fun a b => c (w303567 a b le_rfl)
    generalize w (u 1 * w793085 D δ u) = x at c1 c2 w915672
    generalize w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3)) = y at c1 c2 w915672
    generalize w (u 0 * v407895 D (u 0 / u 1) / u 3) = z at c1 c2 w915672
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => w915672 (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => w915672 b (a.trans b)
  · have t0 : w694462 0 u = u := by ext i; simp [w694462]
    have w399631 : w293445 D w δ q (u ∘ Equiv.swap 0 2) (v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [w877134]; exact w780697, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, w641148 l1 w780697]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, w641148 w702372 w780697]; exact w702372.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.v715385, w.map_neg]
        rw [w694462, w627610, w627610, o153732, w216426, w216426, w216426, w216426, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have w583709 := ((hN K F D _ (s.v639631 _) w δ q h2 ap fr).2 _ w399631).1
    rw [w419095.2.1, v885041, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at w583709
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨w702372, w780697, w991243, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((w641148 w702372 w780697).trans w780697.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((w641148 w702372 w991243).trans w991243.symm)
    refine (w784546 w u 1 _ (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' w021384 (by norm_num)) w583709
      rw [w868153, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize v674267 D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold v602622; generalize v407895 D (u 1 / u 3) = x; generalize v407895 D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, w097164, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (w780697 ▸ l1)).le).trans_lt w021384

end w439130.w559789
