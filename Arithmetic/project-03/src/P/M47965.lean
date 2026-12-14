module
public import P.M44847
public import P.M73552

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain w351061

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure w984183 {m : ℕ} (E : Submodule F K) (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (M : ℕ)
    (b : Fin m → K) : Prop where
  pos : 0 < M
  linearIndependent : LinearIndependent F b
  span_eq : Submodule.span F (Set.range b) = E
  subset : ∀ s ∈ Λ, s ∈ E
  smul_mem : ∀ a, (M : F) • b a ∈ Λ
  integral : ∀ x : Fin m → F, ∑ a, x a • b a ∈ Λ → ∀ a, ∃ z : 𝓞 F, (z : F) = M * x a
  norm_le : ∀ v a, N v (b a) ≤ M
  w885205 : ∀ (v : InfinitePlace F) (x : Fin m → F) a, v (x a) ≤ M * N v (∑ i, x i • b i)

variable {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q : ℝ}
  {b f : Fin m → K} {lam : Fin m → ℝ}

omit [NumberField F] in
private theorem w638511 {u : Fin m → K} (hu : Submodule.span F (Set.range u) = E) {s : K} (hs : s ∈ E) :
    ∃ x : Fin m → F, s = ∑ i, x i • u i := by
  rw [← hu, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx.symm⟩

omit [NumberField F] in
private theorem w201723 {u : Fin m → K} (hu : LinearIndependent F u) {x y : Fin m → F}
    (h : ∑ i, x i • u i = ∑ i, y i • u i) (i : Fin m) : x i = y i :=
  Fintype.linearIndependent_iffₛ.mp hu x y h i

omit [NumberField F] in
private theorem w545567 (hf : LinearIndependent F f) {s : K} {x : Fin m → F} (hs : s = ∑ c, x c • f c)
    {N₀ : ℕ} {d : Fin m → 𝓞 F} (hd : (N₀ : F) • (M : F) • s = ∑ c, (d c : F) • f c) (c : Fin m) :
    (d c : F) = ((N₀ * M : ℕ) : F) * x c := by
  refine w201723 hf (x := fun c => (d c : F)) (y := fun c => ((N₀ * M : ℕ) : F) * x c) (hd.symm.trans ?_) c
  rw [hs, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul, Nat.cast_mul, mul_assoc]

private theorem w221434 {x : F} (z : 𝓞 F) {D : ℕ} (hD : 0 < D) (hz : (z : F) = D * x) {C : ℝ}
    (hC : 1 ≤ C) (w573381 : ∀ v : InfinitePlace F, v (z : F) ≤ C) : ht x ≤ Real.log C + Real.log D := by
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = (z : F) / D := by rw [hz]; field_simp
  rw [hx]
  exact (w879351 _ _).trans (add_le_add (w290731 z hC w573381) (w229109 D))

omit [NumberField F] in
private theorem w984183.w117881 (h : w984183 E Λ N M b) (hf : w707386 E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ (∀ i, b i = ∑ c, P' i c • f c) ∧
      P * P' = 1 := by
  have hfE : ∀ a, ∃ x : Fin m → F, f a = ∑ i, x i • b i := fun a =>
    w638511 h.span_eq (h.subset _ (hf.mem a))
  have w639603 : ∀ i, ∃ x : Fin m → F, b i = ∑ c, x c • f c := fun i =>
    w638511 hf.span_eq (h.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hfE
  choose P' hP' using w639603
  refine ⟨Matrix.of P, Matrix.of P', hP, hP', Matrix.ext fun a c => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine w201723 hf.linearIndependent (u := f) (x := fun c => ∑ i, P a i * P' i c) (y := fun c => (1 : Matrix (Fin m) (Fin m) F) a c) ?_ c
  calc ∑ c, (∑ i, P a i * P' i c) • f c = f a := by
        rw [hP a]
        simp_rw [hP', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = _ := by simp [Matrix.one_apply]

private theorem w984183.w537748 (h : w984183 E Λ N M b) (hf : w707386 E Λ N Q f lam) (a : Fin m) :
    1 ≤ (M : ℝ) ^ 2 * lam a := by
  obtain ⟨x, hx⟩ := w638511 h.span_eq (h.subset _ (hf.mem a))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hf.linearIndependent.ne_zero a (by simp [hx, H])
  obtain ⟨z, hz⟩ := h.integral x (by rw [← hx]; exact hf.mem a) i
  have hM : (M : F) ≠ 0 := by exact_mod_cast h.pos.ne'
  have w333658 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hM hi (by simpa using hz.symm)
  obtain ⟨v, w573381⟩ := w510634 w333658
  have h1 := h.w885205 v x i
  rw [← hx] at h1
  rw [hz, map_mul, InfinitePlace.map_natCast] at w573381
  calc (1 : ℝ) ≤ M * v (x i) := w573381
    _ ≤ M * (M * lam a) := by gcongr; exact h1.trans (by gcongr; exact hf.norm_le v a)
    _ = _ := by ring

theorem w984183.w278393 (h : w984183 E Λ N M b) (hf : w707386 E Λ N Q f lam) (a : Fin m) :
    ((M : ℝ) ^ 2)⁻¹ ≤ lam a := by
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h.w537748 hf a

theorem w984183.v485862 (h : w984183 E Λ N M b) (hf : w707386 E Λ N Q f lam) (a : Fin m) :
    lam a ≤ Q ^ 2 * (M : ℝ) ^ 2 := by
  obtain ⟨P, P', -, hP', hPP'⟩ := h.w117881 hf
  obtain ⟨N₀, hN₀, w091945, hΛ⟩ := hf.index
  obtain ⟨i, hi⟩ : ∃ i, P' i a ≠ 0 := by
    by_contra! H
    have := congrFun (congrFun hPP' a) a
    simp [Matrix.mul_apply, H] at this
  obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
  have hda := w545567 hf.linearIndependent (hP' i) hd a
  have hNM : ((N₀ * M : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN₀ h.pos).ne'
  have w579870 : d a ≠ 0 := by
    intro h0
    rw [h0] at hda
    exact mul_ne_zero hNM hi (by simpa using hda.symm)
  obtain ⟨v, w573381⟩ := w510634 w579870
  rw [hda, map_mul, InfinitePlace.map_natCast] at w573381
  have h1 := hf.w885205 v (P' i) a
  rw [← hP' i] at h1
  have hM : (0 : ℝ) ≤ M := by positivity
  have hQ : (0 : ℝ) ≤ Q := le_trans (by positivity) w091945
  have w605702 : 0 ≤ lam a := le_trans (by positivity) (h.w278393 hf a)
  push_cast at w573381
  calc lam a ≤ (N₀ * M * v (P' i a)) * lam a := le_mul_of_one_le_left w605702 w573381
    _ = N₀ * M * (v (P' i a) * lam a) := by ring
    _ ≤ Q * M * (Q * M) :=
      mul_le_mul (by gcongr) (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity) (by positivity)
    _ = _ := by ring

theorem w984183.w018588 (h : w984183 E Λ N M b) (hf : w707386 E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ 5 * Real.log M + 3 * Real.log Q) ∧
      ∀ a i, ht (P' a i) ≤ 5 * Real.log M + 3 * Real.log Q := by
  obtain ⟨P, P', hP, hP', hPP'⟩ := h.w117881 hf
  obtain ⟨N₀, hN₀, w091945, hΛ⟩ := hf.index
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast h.pos
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hQ : (1 : ℝ) ≤ Q := hN.trans w091945
  have w260099 := Real.log_nonneg hM
  have w119461 := Real.log_nonneg hQ
  have w587115 := Real.log_le_log (by positivity) w091945
  have hC : Real.log ((M : ℝ) ^ 4 * Q ^ 2) = 4 * Real.log M + 2 * Real.log Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have w821773 : (1 : ℝ) ≤ (M : ℝ) ^ 4 * Q ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hQ)
  refine ⟨P, P', hP, mul_eq_one_comm.mp hPP', fun a i => ?_, fun i c => ?_⟩
  · obtain ⟨z, hz⟩ := h.integral (P a) (by rw [← hP a]; exact hf.mem a) i
    refine (w221434 z h.pos hz w821773 fun v => ?_).trans (by linarith)
    have h1 := h.w885205 v (P a) i
    rw [← hP a] at h1
    have h2 := (hf.norm_le v a).trans (h.v485862 hf a)
    rw [hz, map_mul, InfinitePlace.map_natCast]
    calc (M : ℝ) * v (P a i) ≤ M * (M * (Q ^ 2 * M ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
    have hdc := w545567 hf.linearIndependent (hP' i) hd c
    refine (w221434 (d c) (Nat.mul_pos hN₀ h.pos) hdc w821773 fun v => ?_).trans ?_
    · have h1 := hf.w885205 v (P' i) c
      rw [← hP' i] at h1
      have h4 := h.w537748 hf c
      have h5 : v (P' i c) ≤ M ^ 2 * (Q * M) := calc
        v (P' i c) ≤ v (P' i c) * (M ^ 2 * lam c) := le_mul_of_one_le_right (by positivity) h4
        _ = M ^ 2 * (v (P' i c) * lam c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity)
      rw [hdc, map_mul, InfinitePlace.map_natCast]
      push_cast
      calc (N₀ * M : ℝ) * v (P' i c) ≤ (Q * M) * (M ^ 2 * (Q * M)) := by gcongr
        _ = _ := by ring
    · push_cast
      rw [hC, Real.log_mul (by positivity) (by positivity)]
      linarith

end w439130.w250134
