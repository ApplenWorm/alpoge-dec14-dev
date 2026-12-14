module
public import P.M18663
public import P.M62836
public import P.M24649
public import P.M60663
public import P.M35967
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w073709 (a b : Fin g) (u : Fin g → ℝ) :
    w223043 {a, b} u = (u a : ℂ) * u b := by
  simp only [w223043, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem w682951 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → w396858 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
        C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w593078 M τ‖ := by
  classical
  obtain ⟨v, w573381, hA⟩ := w439130.w056416.w219939 g
  obtain ⟨A, w948971⟩ : ∃ A : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← w948971] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast w573381 s j
    cases t with
    | none => simp [w948971]
    | some p =>
      rw [w948971, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have w271926 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, w512847⟩ : ∃ Z : Matrix (Option (w574215 g)) (Option (w574215 g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have w142865 : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [w948971, w512847]
    have w019127 : Z.det ≠ 0 := fun h => hA (by rw [w142865, h, Int.cast_zero])
    rw [w142865, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs w019127
  set δ : ℝ := 1 / w586235 g with w930953
  have hδ : 0 < δ := by
    have := w899859 g
    positivity
  have w699849 : ∀ B : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine w439130.w056416.w575697 A B hA1 w271926 fun i j => ?_
    have h := hB i j
    rw [w930953, w586235, ← w509035] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, w092791⟩ := w085005 g hc
  refine ⟨Fintype.card (Option (w574215 g)) * K₀, by positivity, fun M w931902 hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have w891657 : 1 ≤ M := w931902
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast w891657
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast w931902.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (w574215 g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (w574215 g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have w579870 : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, w406952]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, w223043 (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, w948971, w223043]
    | some p =>
      simp only [hw, hd, w948971, Option.elim, w073709, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl w381090 using fun s : Option (w574215 g) =>
    w439130.w611278.w490293 w931902 (v s)
  have w921895 : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (w574215 g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (w574215 g) → ℂ,
      θ = fun s => w745677 τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ,
      P = Matrix.of fun s t => w844450 (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have w965683 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (w573381 s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [w965683 s, w579870 t]
    have w285423 : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (w965683 s)) (norm_pos_iff.mpr (w579870 t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right w285423 (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have w557112 : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [w965683 s, w579870 t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (w574215 g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (w574215 g)) * K₀) * w090844 τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (w574215 g)) * K₀) * w090844 τ / M ^ 2)
        = ∏ _s : Option (w574215 g), Real.exp (-K₀ * w090844 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact w092791 M τ hτ (v s) (w573381 s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (w667951 M τ c) fun p => w424508 M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, w381090 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (w639509 M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (w025538 M hτ.1 c p).symm
  have w974735 : ‖P.det‖ ≤ ‖w593078 M τ‖ := by
    rw [hPl]
    exact w439130.w056416.w820178 l hl fun c t => t.elim (w667951 M τ c) fun p =>
      w424508 M τ c p
  refine le_trans ?_ w974735
  rw [w557112, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (w574215 g) *
        Real.exp (-(Fintype.card (Option (w574215 g)) * K₀) * w090844 τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (w574215 g)) * K₀) * w090844 τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (w574215 g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (w574215 g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (w699849 B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem w528311 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
        C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w593078 M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := w682951 g hc
  obtain ⟨M₀, w140021⟩ := w624611 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (w140021 M (le_trans (le_max_left _ _) hM))⟩

end w439130.w611278
