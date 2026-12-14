module

public import P.M94884

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w046331
open w913560 w678855 w262676

variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ]

theorem w000884 {Z : σ → w453644} (h : w889322 R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    {b : ℝ} (ht : ∀ α, (t α : ℝ) ≤ b) :
    w225675 (W.K Z (w308083 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.w020316) := by
  classical
  rw [w593988.w803044, w152492 W h, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨z, hz⟩ := h.1 α
  have s : ∑ j : Fin R.n, ∑ j' : Fin R.n, (w308083 o t (α, j) : ℝ) * w308083 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = (t α : ℝ) ^ 2 * ((o α + 1) * W.κ) := by
    simp [w308083, w939442, Finset.sum_ite_eq', apply_ite, pow_two, mul_assoc]
  rw [s, ← w230254 W hz]
  refine (pow_le_pow_left₀ dist_nonneg (w655186 W hz _) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (w410449 W)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (t α).2 (ht α) 2) (w410449 W)

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → w453644}

theorem w153243 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P)
    (hz : ∀ α, v298554 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : R.v490046 A z) {α : σ}
    {X : w453644} (h' : R.v490046 (Function.update A α X) z)
    (hc : R.v341837 (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (w522544 : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.w020316 ≤ δ ^ 2)
    (hN : w225675 (W.K A (w308083 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (w308083 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (w308083 o fun α => k α))) ^ 2 ≤
      8 * δ * N + 4 * δ ^ 2 := by
  have hX := h'.w905906 α
  rw [Function.update_self] at hX
  have hd := (w883353 W (o α) hP hg (hz α) (h.w905906 α) hX (k α) hc).trans hδ
  have := w992132 W (w280348 hP) hg.1 (fun β => w030057 (hz β)) α h h'
    (w308083 o fun α => k α) (t := k α) (fun _ => rfl)
    ((pow_le_pow_iff_left₀ dist_nonneg w522544 two_ne_zero).1 hd)
  nlinarith

theorem w681194 {𝔭 : v921748} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have key (s : Finset σ) :
      dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ]
      linarith [dist_triangle (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a))
        (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)), step s α hα]
  simpa using key Finset.univ

theorem w852496 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P)
    (hz : ∀ α, v298554 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ)
    (h : ∀ s : Finset σ, R.v490046 (s.piecewise C A) z)
    (hc : ∀ α, R.v341837 (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b)
    (w522544 : 0 ≤ δ) (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.w020316 ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.w020316)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (w308083 o fun α => k α)))
      (W.ν (.fin P) (W.K C (w308083 o fun α => k α))) ≤ Fintype.card σ * e := by
  refine w681194 W _ fun s α hα => ?_
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  have hc' : R.v341837 (fun i => P i ^ k α) (s.piecewise C A α) (C α) := by
    rw [Finset.piecewise_eq_of_notMem _ _ _ hα]; exact hc α
  have hN := (le_abs_self _).trans (Real.abs_le_sqrt
    (w000884 W (w889322.w845256 (h s)) o (t := fun α => k α) hk))
  refine (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1
    ((w153243 W hP hg hz o k (h s) h' hc' w522544 ?_ hN).trans he)
  nlinarith [mul_le_mul_of_nonneg_right (hk α) (mul_nonneg R.n.cast_nonneg (w410449 W))]

theorem w122926 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧
      8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set A := |c| + |c'| + 1
  set T := (8 * M * √A + 4 * A) / η ^ 2 + 1
  refine eventually_atTop.2 ⟨⌈T ^ 2⌉₊, fun r hr => ?_⟩
  have hA : 0 ≤ A := by positivity
  have hr' : T ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (Nat.ceil_le.1 hr)
  have hu : 1 ≤ √(r : ℝ) := (le_add_of_nonneg_left (by positivity)).trans hr'
  have hs := Real.sq_sqrt r.cast_nonneg
  set u := √(r : ℝ)
  have h5 : √A ^ 2 * u ^ 2 = A * r := by rw [Real.sq_sqrt hA, hs]
  refine ⟨√A * u, by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) r.cast_nonneg, le_abs_self c',
      le_mul_of_one_le_right (abs_nonneg c') (show (1 : ℝ) ≤ r by nlinarith)]
  have : 8 * M * √A + 4 * A ≤ η ^ 2 * u := by
    have := mul_le_mul_of_nonneg_left hr' (sq_nonneg η)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this; nlinarith
  rw [← hs]
  nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (zero_le_one.trans hu) 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 2 ≤ 3 by norm_num)) hA]

end w357961.w075803.w046331
