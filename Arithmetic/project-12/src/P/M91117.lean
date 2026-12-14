import P.M72635

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w393661 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ w083519 D δ u := by
  unfold w083519
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem w401672 [IsAlgClosed K] [CharZero K] (hS : v652425) {u : Fin 4 → F} (s : w897359 D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : v090508 2 w δ) (fr : w702175 w δ q) (N : w623087 D w u) (un : ∀ i, w (u i) = n746359 w u)
    (hX : w492462 D w δ u < f670928 D w u ^ 14) :
    v885041 w u (w057948 D δ q u / u 0 - u 3 / u 2 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 2)) < w492462 D w δ u := by
  have w419095 := hS K F D u s w δ q h2 ap fr
  have w570428 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have w780697 := un 2; have w991243 := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have w097164 : w (u 3 / u 2) = 1 := by rw [map_div₀, w991243.trans w780697.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ w492462 D w δ u → v885041 w u G < w492462 D w δ u :=
    fun e hf hk => by
      rw [v885041, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 w419095.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have w951349 : ∀ G, v885041 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := w971804 w u 1
  have w564077 := s.off 0 1 (by decide)
  have w704676 : w (u 0) = w (u 1) := w845403 (by rw [add_comm]; exact N.2.1)
  have w344252 : w (u 1 / u 0) = 1 := by rw [map_div₀, w704676, div_self (pos v1).ne']
  have w557745 : (u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) + u 0 * v407895 D (u 0 / u 1) / u 3 := by
    rw [w829665 w564077 v3, w829665 v1 v3, w829665 v0 v1, map_add]; field_simp; ring
  have w747348 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.v715385
  have on : v407895 D (-(u 1 / u 3)) = v407895 D (u 1 / u 3) := by simp [v407895, neg_div_neg_eq]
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
  have w505962 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans w780697.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < w492462 D w δ u →
      v885041 w u G < w492462 D w δ u := fun e hf hk => by rwa [v885041, e, map_mul, hf, one_mul]
  have w938749 : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ w492462 D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < w492462 D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using w419095.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have w456038 := key (u 1 * w793085 D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * w793085 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize w793085 D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, w344252, w097164, w505962, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * w793085 D δ u ^ 7 * u 3 ^ 3) = w541482 D w δ u := by
          rw [w541482, if_pos N, map_mul, map_pow w (u 3), w991243]
        have a : w541482 D w δ u ^ 14 ≤ w492462 D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8 ≤ w492462 D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [v081207, un 0, un 1, w780697, w991243, max_self, min_self, div_self (w991243 ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact w938749 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have w475049 := key ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * v602622 D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold v602622; generalize v407895 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, w344252, w097164, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [v081207, un 0, un 1, w780697, w991243, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, w991243, un 1, ← w535065 w991243]
        have := w848307 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have w303567 := key (u 0 * v407895 D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := v602622 D u 0 1 3 * v602622 D u 0 1 3) (by rw [P]; unfold v602622; generalize v407895 D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, w097164, w505962, one_pow, mul_one])
    (by have a : (f670928 D w u * o153732 D w u) ^ 7 ≤ w492462 D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← w535065 w991243, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (w938749 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (w456038 a b); have c2 := fun a b => c (w475049 a le_rfl b); have w915672 := fun a b => c (w303567 a b le_rfl)
  generalize w (u 1 * w793085 D δ u) = x at c1 c2 w915672
  generalize w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3)) = y at c1 c2 w915672
  generalize w (u 0 * v407895 D (u 0 / u 1) / u 3) = z at c1 c2 w915672
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => w915672 (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => w915672 b (a.trans b)

theorem w143373 {u : Fin 4 → F} (s : w897359 D u) {B : Set F} (hB : v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (w875373 ((C.S e.1).w e.2 (u i))) (w875373 ((C.S e.1).w e.2 (u j))) ≤ w875373 ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, w165243, -, -, -, h3⟩)
  · simp [w415002 f (hB (.inl ⟨i, rfl⟩)), w415002 f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (w439672 (by norm_num) ha))).1
    rw [m _ (w009693 D _ u i), m _ (w009693 D _ u j), m _ (w393661 _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → w875373 (v (u k)) ≤ w875373 (v (u i + u j)) := fun k c =>
      (((w159508 (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [w165243.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end w439130.w559789
