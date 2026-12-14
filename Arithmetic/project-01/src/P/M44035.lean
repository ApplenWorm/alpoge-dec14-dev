module
public import P.M28587
public import P.M15273
public import P.M35967
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w906422 (i : Fin g) :
    (1 : ℝ) / w586235 g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ w975791 g + 1 := by
    unfold w975791
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ w586235 g := by
    unfold w586235
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem w665172 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → w396858 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
        C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w652013 M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, w092791⟩ := w085005 g hc
  refine ⟨g * K₀, by positivity, fun M w931902 hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / w586235 g := by positivity
  have w891657 : 1 ≤ M := w931902
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast w891657
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast w931902.ne'
  obtain ⟨v, w573381⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [w573381, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, w223043 {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [w573381]
    by_cases h : i = j
    · subst h
      simp [w223043]
    · simp [w223043, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl w381090 using fun i : Fin g => w490293 w931902 (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => w745677 τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => w844450 {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have w965683 : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have w579870 : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero w406952
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / w586235 g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [w965683 i, w579870]
    have w285423 : 1 / w586235 g / (M : ℝ) ^ 2 ≤ 1 / w586235 g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (w965683 i)) (norm_pos_iff.mpr w579870)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / w586235 g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / w586235 g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right w285423 (norm_nonneg _)
      _ = 1 / w586235 g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have w557112 : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [w965683 i, w579870]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * w090844 τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * w090844 τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * w090844 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact w092791 M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * w970752 {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, w381090 i {j} τ hτ.1 0]
  have w974735 : ‖P.det‖ ≤ ‖w652013 M τ‖ := by
    rw [hPl]
    exact w439130.w056416.w820178 l hl fun c j => w970752 {j} M τ 0 c
  have w826862 : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (w906422 i)
  have w259668 := w439130.w056416.w575697 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) w826862
  rw [Matrix.det_one, norm_one] at w259668
  refine le_trans ?_ w974735
  rw [w557112, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * w090844 τ / M ^ 2)
      = Real.exp (-(g * K₀) * w090844 τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left w259668 (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem w829815 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → w396858 g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ∀ s : w935068 g M,
        ∃ a, w319653 a s ∧ C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w667951 M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, w092791⟩ := w085005 g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : w327296 g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have w128625 : 0 < N := by omega
  have w595136 : (0 : ℝ) < N := by exact_mod_cast w128625
  obtain ⟨v, w573381⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have w291978 : ∀ j, v j ≤ 1 := fun j => by rw [w573381]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have w441559 : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → w935068 g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := w291978 j; omega⟩, fun j => ⟨e j + 2 * b j, by have := w441559 j; have := (b j).isLt; omega⟩)
  have w484628 : ∀ b, w319653 (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [w573381]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have w506213 : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast w291978 j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r w506213
  have w220495 : Real.exp (-K₀ * w090844 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖w745677 τ 0 u‖ := by
    have h := w092791 (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := w291978 j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have w511358 : ∀ b : Fin g → Fin N, w909634 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      w667951 (2 * N) τ (a b) := fun b => by
    rw [w667951, w639509, w970752]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have w130404 : ‖w844450 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖w667951 (2 * N) τ (a b)‖ := by
    rw [w014514 0 w128625 hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, w511358 b]
  have hsum : ∑ _b : Fin g → Fin N, ‖w844450 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖w667951 (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp w130404
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, w128625⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, w484628 b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * w090844 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖w745677 τ 0 u‖ :=
        mul_le_mul_of_nonneg_left w220495 (by norm_num)
    _ ≤ ‖w844450 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖w667951 (2 * N) τ (a b)‖ := hb


theorem w982723 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
        C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w652013 M τ‖ := by
  obtain ⟨K, hK, h⟩ := w665172 g hc
  obtain ⟨M₀, w140021⟩ := w624611 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (w140021 M (le_trans (le_max_left _ _) hM))⟩

theorem w035394 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ∀ s : w935068 g M,
        ∃ a, w319653 a s ∧ C * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w667951 M τ a‖ := by
  obtain ⟨K, hK, h⟩ := w829815 g hc
  obtain ⟨M₀, w140021⟩ := w624611 g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (w140021 _ (by omega)) h2⟩

end w439130.w611278
