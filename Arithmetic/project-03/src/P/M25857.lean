module
public import P.M90593
public import P.M28838
public import P.M12445
public import P.M53450

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {A B : s.σ.Γ}
  {f : w962455 s.σ.g → X.K} {b : w201712 s X.F} {P : w001041 X.F}

theorem w542772.w709072 (h : C.w542772 A B P) : P.w474787 = C.w778860 A B := by
  rw [w001041.w474787, h.eqn, h.lcInv]

theorem w542772.w380616 (h : C.w542772 A B P) (hb : C.w200862 f b)
    (hm : w829881 (s.σ.w095456 * s.σ.w095456) (C.w778860 A B)) : P.w776169 b A B s.w441915 := by
  obtain ⟨hgA, w239323, hδ⟩ := (C.w400542 A).v915263
  obtain ⟨hgB, -, -⟩ := (C.w400542 B).v915263
  have w472162 : w093574 X.F X.x (C.w940468 A) ≠ 0 := hδ
  have w551916 : w309741 (C.w940468 A) (C.w225255 A) (C.G A) := (C.w400542 A).w342427
  obtain ⟨t, -, ht⟩ := hb.w667821
  have key : ∀ c' j, aevalAeval (C.w940468 A) (C.w225255 A) (b.w136368 A (s.σ.s c' j)) =
      t • w816767 e (la c') j * C.v969489 A ^ (4 * s.σ.w095456) / w093574 X.F X.x (C.w940468 A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have w795580 : (C.v761929 (.inl A)).v838020 = s.σ.w095456 := by
    rw [C.w658001]; simp [w119141.w044206]
  have hn : 1 ≤ s.σ.w095456 := by have := s.σ.two_le; simp only [v088177.w095456]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?w942209, ?w281910, ?eqn, ?w880696, h.w096180⟩
  case fraction =>
    rw [hb.w399135 A, ← w551916.w316870]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, w975593, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.w399135 A, ← w551916.w316870]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ w239323), sub_self]
  case wronskian =>
    rw [hb.w399135 A, ← w551916.w316870]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.w834958 A B h.num h.den), map_mul, sub_self]
  case w942209 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.w943751 _).trans_le w795580.le⟩
    have := (Frame.w802296 (η := C.v761929 (.inl A)) (C.w167766 A B)).coeff_natDegree
    rwa [Frame.w943751, w795580] at this
  case w281910 =>
    intro j
    have := (C.w933101 A B).w470994 j
    rw [w795580] at this
    rw [h.eqn]
    exact this
  case w880696 =>
    rw [h.w709072]; exact hm
  case eqn =>
    set n := s.σ.w095456 with w910356
    set r := C.w167766 A B with w125413
    set z := aevalAeval (C.w940468 A) (C.w225255 A) (b.w136368 A (s.σ.s A 0)) with w287964
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.w940468 A) ((C.w791278 A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.w933101 A B).1.w140837
      rw [as_sum_range_C_mul_X_pow ((C.v761929 (.inl A)).v167555 (C.w167766 A B)), Frame.w943751,
        w795580] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have w920755 : aevalAeval (C.w940468 A) (C.w225255 A) (s.σ.w673880 b.w399135 (b.w136368 A) B) =
        aevalAeval (C.w940468 A) (C.w225255 A) (b.w136368 A (s.σ.s B 0)) ^ (n - 1) * C.v969489 B := by
      rw [v088177.w673880, v088177.w561856 (u := C.w940468 B) (v := C.w225255 B) ?_ ?_
        (v088177.w614655 b.core B).v367928]
      · have hBe := hb.w399135 B
        simp only [w201712.w399135] at hBe
        rw [hBe, ← w910356]
      · rw [key, key]; simp only [w940468, w125730, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [w225255, w949413, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.w940468 A) (C.w225255 A) (b.w136368 A (s.σ.s B 0)) *
        aevalAeval (C.w940468 A) (C.w225255 A) (s.σ.w673880 b.w399135 (b.w136368 A) B) = r * z ^ n := by
      rw [w920755, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, w125413, w287964, w167766, w975593, key,
        key, ← w910356]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.w399135 A, ← w551916.w316870, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.w940468 A) ((C.w791278 A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have w808970 : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← w287964, map_mul, hap, w808970, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end w433795

end w439130.w250134
