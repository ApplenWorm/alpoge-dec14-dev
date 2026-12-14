import P.M60413

namespace w439130.w559789
open w439130.w469703 Classical

theorem w159508 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w089301 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a = w553964 b) (h' : w875373 a = w875373 b) : a = b :=
  le_antisymm ((w159508 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((w159508 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem w589295 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  rw [← not_le, w159508 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem w094607 : w553964 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem w291038 : w875373 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this
theorem w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n h => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w650837 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ n h => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem w259413 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ w553964 Y = r ∧ w875373 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [w553964], by simp [w875373]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w749994 (N : ℕ) (L : List F) : (w111896 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem w439672 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem w467370 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem w411942 (u : Fin 4 → F) : (v929462 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem w009693 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w083519 D δ u := by
  unfold w083519
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem v323729 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ w982453 D δ u, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : v121985 w u i = v121985 v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have w573381 : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (w467370 (by norm_num) (w009693 D δ u k) (w009693 D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (w439672 (by norm_num) (w009693 D δ u k))).1
  unfold v121985
  rw [w573381, show n746359 w u = w (u j) from hj, e, e]

end w439130.w559789
