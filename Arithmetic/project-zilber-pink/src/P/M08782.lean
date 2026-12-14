import P.M72490

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.E
open Matrix w581521 w581521.L w175273 w399838.K w399838.w060607 Filter
open w175273.S hiding w946320 w704041
open w399838 (w524132 A w123946 w436018 v405338 v811181 w309952)
variable {s : Sc} {n m g r i j l R : ℕ} {D : w194980 n}

theorem w985551 [u : w812906 s D.L 0] [w779472 ℚ s D.w 0] : ∃ (m : ℕ) (L' : w148367 m), ∃ α β, v393366 D L' α β ∧ w812906 s L' 60 ∧ w779472 ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, w779472 ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ v132881 D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (v132881 D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨v015092 s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := w581994 M
  have : w219439 s m 0 := ⟨l.trans (o097893 s _ 0)⟩
  have : w779472 ℚ s (M.submatrix p id) 11 := ⟨v015092 s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, w779472 ℚ s β 22 ∧ α * β = 1 :=
    have : w779472 ℚ s (α * αᵀ) 13 := ⟨v015092 s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨v015092 s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den v783589.w085240 (v599770 s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have w314287 : ((s.v836415 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : w779472 ℚ s ((s.v836415 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.v836415 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ w314287, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero w314287), a]
  obtain ⟨L', q⟩ := w938615 (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [w343292, mul_sub, ← mul_assoc, ← mul_assoc, h, ← w504828, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, w758509, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ w314287, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, v132881 D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, v604374 fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, w607316], a', q⟩,
    ⟨o097893 s _ _, fun i j k => w273351 v783589.w085240 ?_⟩, ⟨v015092 s _⟩⟩
  have := v599770 s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : w524132 R) [u : w812906 (w975141 B) D.L 0] [w779472 ℚ (w975141 B) D.w 0] {y : w295602 n ℝ} (h : v229830 D y)
include h
theorem w040275 {L' : w148367 m} {α β} (a : v393366 D L' α β) [w779472 ℚ (w975141 B) α 0] [w779472 ℝ (w975141 B) (w246276 ℝ α *ᵥ y) 0] : w436018 ℝ (A 60 R) y := by
  have := u.dim
  have := v783589.w175094.w975141 B
  have d : ∃ k ≤ 50, w673381 w309952 (w975141 B) (fun _ (p : w295602 n ℝ × Unit) => v229830 D p.1 ∧ w246276 ℝ α *ᵥ p.1 = w246276 ℝ α *ᵥ y) k := by
    unfold w175273.v229830
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : w219439 (w975141 B) (v811181 ℝ (w295602 n ℝ)) 55 := ⟨o097893 _ _ _⟩
  refine (w644784 v783589.w352129 v783589.w761550 B (d.comp _ _ _ (h' := v482476 d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((w447472 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | v229830 D z ∧ w246276 ℝ α *ᵥ z = w246276 ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [w611040])).mono fun z o m' => by
      have q : w246276 ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.w778835 m'.1 m.1 q)
      exact sub_eq_zero.1 (a.w684624 h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [w891079, e]) (by simp [w891079, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem w688329 [w779472 ℝ (w975141 B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → w295602 n ℚ, (∀ j, S.w704041 D y (v508012 ℝ (χ j))) ∧ v405171 D χ ∧ w436018 ℚ (A 45 R) χ := by
  have := u.dim
  have := v783589.w175094.w975141 B
  obtain w | w := w851052 h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := v783589.w955998 (Fin n) _ (S.w704041 D y) ((w975141 B).w774495 30) (o097893 _ _ _) (w402775 (w975141 B) 30 (S := fun _ χ =>
    ∀ v ∈ w779923 D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (w400953 fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((w975141 B).v836415 30) = (w975141 B).v836415 35 from w400815 5 30 R] at c p
  have : w779472 ℚ (w975141 B) χ 35 := ⟨fun y => c y.1⟩
  have w314287 : 0 < (w975141 B).v836415 35 := P.v224196 ((w975141 B).w774495 _)
  have : w219439 (w975141 B) ((w975141 B).v836415 35) 35 := inferInstance
  generalize (w975141 B).v836415 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (v599770 (w975141 B) 45 (q := χ z.1)) (fun i => v599770 (w975141 B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : w295602 n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [w175273.v508012, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end w837530.E
