module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Matrix

variable {g M : ℕ}

private def w745677 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * Complex.I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma w630433 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) : w304546 M τ z c = ∑' n, w745677 M τ z c n :=
  rfl

private lemma w152715 {α : Type*} (k : ℕ) :
    ∀ (f : Fin k → α → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → α => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → α => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hs _) (fun i => ha _)
    let F : α → ℂ := f 0
    let G : (Fin k → α) → ℂ := fun n => ∏ i, f i.succ (n i)
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv fun _ => α
    have w990265 : ((fun n : Fin (k + 1) → α => ∏ i, f i (n i)) ∘ e) = fun p => F p.1 * G p.2 := by
      funext p
      simp [e, F, G, Fin.prod_univ_succ]
    have hG : Summable fun n => ‖G n‖ := h1
    have w391614 : HasSum G (∏ i : Fin k, a i.succ) := h2
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have h3 : Summable fun p : α × (Fin k → α) => ‖F p.1 * G p.2‖ := (hs 0).mul_norm hG
      refine h3.congr fun p => ?_
      rw [Function.comp_apply]
      exact congrArg norm (congrFun w990265 p).symm
    · rw [← e.hasSum_iff, w990265, Fin.prod_univ_succ]
      exact (ha 0).mul w391614 (summable_mul_of_summable_norm (hs 0) hG)

private lemma w454821 {ι α : Type*} [Fintype ι] (f : ι → α → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖)
    (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → α => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → α => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨h1, h2⟩ := w152715 (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let E : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have key : ∀ n, ∏ i, f i (E n i) = ∏ j, f (e.symm j) (n j) := by
    intro n
    rw [← e.symm.prod_comp]
    simp [E]
  refine ⟨?_, ?_⟩
  · rw [← E.summable_iff]
    exact h1.congr fun n => by simp only [Function.comp_apply, key]
  · rw [← E.hasSum_iff, ← e.symm.prod_comp]
    convert h2 using 1
    funext n
    exact key n

private lemma w647250 {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-a * ((k : ℝ) + s) ^ 2 + C * |(k : ℝ) + s|) := by
  have hpi := Real.pi_pos
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * a * |s| + C) / (2 * Real.pi))
    (T := a / Real.pi) (by positivity) 0).mul_left (Real.exp (C * |s|))
  refine hb.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_
  rw [pow_zero, one_mul, ← Real.exp_add, Real.exp_le_exp]
  have e1 : -Real.pi * (a / Real.pi * (k : ℝ) ^ 2 -
      2 * ((2 * a * |s| + C) / (2 * Real.pi)) * |(k : ℝ)|) =
      -(a * (k : ℝ) ^ 2) + (2 * a * |s| + C) * |(k : ℝ)| := by
    field_simp
    ring
  have h1 : |(k : ℝ) + s| ≤ |(k : ℝ)| + |s| := abs_add_le _ _
  have h2 : -(|(k : ℝ)| * |s|) ≤ k * s := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [Int.cast_abs, e1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 ha.le,
    mul_nonneg ha.le (sq_nonneg s)]

private lemma w789431 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ∑ j, v j ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  have hQ : ∀ (t : ℝ) (v : Fin g → ℝ), (t • v) ⬝ᵥ Y *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
    intro t v
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hsq : ∀ v : Fin g → ℝ, ∑ j, v j ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    intro v
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin g, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hmem : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro v w573381
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr w573381).ne']
  by_cases hs : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty
  · obtain ⟨w, hw, w159613⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hs
      hcont.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hpos : 0 < w ⬝ᵥ Y *ᵥ w := hY.dotProduct_mulVec_pos hw0
    refine ⟨(w ⬝ᵥ Y *ᵥ w) / (g + 1), by positivity, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | w573381
    · simp
    have w867565 : 0 < ‖v‖ := norm_pos_iff.mpr w573381
    have hle := isMinOn_iff.mp w159613 _ (hmem v w573381)
    have hv' : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) := by
      rw [hQ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ w867565.ne', one_pow, one_mul]
    calc (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ∑ j, v j ^ 2
        ≤ (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq v) (by positivity)
      _ = ‖v‖ ^ 2 * (w ⬝ᵥ Y *ᵥ w) := by field_simp
      _ ≤ ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = v ⬝ᵥ Y *ᵥ v := hv'.symm
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | w573381
    · simp
    · exact absurd ⟨_, hmem v w573381⟩ hs

private lemma w658486 {τ : Matrix (Fin g) (Fin g) ℂ} {c₀ : ℝ}
    (hc₀ : ∀ v : Fin g → ℝ, c₀ * ∑ j, v j ^ 2 ≤ v ⬝ᵥ τ.map Complex.im *ᵥ v) (z : Fin g → ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w745677 M τ z c n‖ ≤ ∏ j, Real.exp (-(Real.pi * c₀) * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2
      + 2 * Real.pi * |(z j).im| * |(n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) := by
  set w036286 : Fin g → ℝ := fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = fun j => ((w036286 j : ℝ) : ℂ) := by
    funext j
    simp [w036286]
  have hQ : ((fun j => ((w036286 j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((w036286 j : ℝ) : ℂ)).im =
      w036286 ⬝ᵥ τ.map Complex.im *ᵥ w036286 := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hL : ((fun j => ((w036286 j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M).im =
      ∑ j, w036286 j * (z j).im := by
    simp [dotProduct, Complex.im_sum]
  rw [← Real.exp_sum]
  simp only [w745677]
  rw [hu, Complex.norm_exp, Real.exp_le_exp]
  have w795422 : ∀ Q L : ℂ, (Real.pi * Complex.I * Q + 2 * Real.pi * Complex.I * L).re =
      -(Real.pi * Q.im) - 2 * Real.pi * L.im := by
    intro Q L
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [w795422, hQ, hL]
  have h1 : -(∑ j, w036286 j * (z j).im) ≤ ∑ j, |(z j).im| * |w036286 j| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← abs_mul, mul_comm]
    exact neg_le_abs _
  have hR : ∑ j, (-(Real.pi * c₀) * w036286 j ^ 2 + 2 * Real.pi * |(z j).im| * |w036286 j|) =
      -(Real.pi * c₀) * ∑ j, w036286 j ^ 2 + 2 * Real.pi * ∑ j, |(z j).im| * |w036286 j| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR]
  nlinarith [mul_le_mul_of_nonneg_left (hc₀ w036286) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

private lemma w640123 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (z : Fin g → ℂ) (c : w935068 g M) : Summable fun n => ‖w745677 M τ z c n‖ := by
  obtain ⟨c₀, hc₀, hb⟩ := w789431 hτ.2
  let f : Fin g → ℤ → ℂ := fun j k => (Real.exp (-(Real.pi * c₀) *
    ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
      2 * Real.pi * |(z j).im| * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) : ℂ)
  have hf : ∀ j, Summable fun k => ‖f j k‖ := by
    intro j
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact w647250 (by positivity) (by positivity) _
  have w728137 := (w152715 g f (fun j => ∑' k, f j k) hf fun j => (hf j).of_norm.hasSum).1
  refine w728137.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  refine (w658486 hb z c n).trans (le_of_eq ?_)
  simp only [f, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma w056530 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s : w636089 m) :
    w644496 M τ z s.1 =
      ∑' n, w745677 M τ (if s.1.isRight then z else 0) (w617845 s) n := by
  obtain ⟨x, i⟩ := s
  cases x with
  | inl c => rfl
  | inr c => rfl

private lemma w899908 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (n : w636089 m → Fin g → ℤ) :
    ∏ s, w745677 M τ (if s.1.isRight then z else 0) (w617845 s) (n s) =
      w397868 n * w329949 (w616436 n) (w940007 n) τ z := by
  set U : w636089 m → Fin g → ℂ := fun s j => ((w870620 n s j : ℚ) : ℂ)
  have w494636 : ∀ s, (fun j => (n s j : ℂ) + (((w617845 s).1 j : ℕ) : ℂ) / M) = U s := by
    intro s
    funext j
    simp [U, w870620]
  have hA : ∀ j k, ((w616436 n j k : ℚ) : ℂ) = ∑ s, U s j * U s k := by
    intro j k
    simp [w616436, Matrix.sum_apply, U]
  have w573381 : ∀ j, ((w940007 n j : ℚ) : ℂ) = ∑ s, if s.1.isRight then U s j else 0 := by
    intro j
    simp only [w940007, Finset.sum_apply, U, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hP : ((∑ s, ∑ j, w870620 n s j * (((w617845 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ) =
      ∑ s, U s ⬝ᵥ fun j => (((w617845 s).2 j : ℕ) : ℂ) / M := by
    simp [U, dotProduct, mul_div_assoc]
  have hQ : ∑ s, U s ⬝ᵥ τ *ᵥ U s = ∑ j, ∑ k, ((w616436 n j k : ℚ) : ℂ) * τ j k := by
    simp only [hA, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
  have hL : ∑ s, U s ⬝ᵥ (if s.1.isRight then z else 0) =
      ∑ j, ((w940007 n j : ℚ) : ℂ) * z j := by
    simp only [w573381, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [dotProduct]
  have hsplit : ∀ s, (U s ⬝ᵥ fun j => (if s.1.isRight then z else 0) j +
      (((w617845 s).2 j : ℕ) : ℂ) / M) = U s ⬝ᵥ (if s.1.isRight then z else 0) +
        U s ⬝ᵥ fun j => (((w617845 s).2 j : ℕ) : ℂ) / M := by
    intro s
    rw [← dotProduct_add]
    rfl
  simp only [w745677, w494636]
  rw [← Complex.exp_sum, w397868, w329949, ← Complex.exp_add]
  congr 1
  simp only [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hQ, hL, hP]
  ring

private lemma w476892 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ)
    (p : w935068 g M ⊕ w935068 g M → ℂ) :
    eval p (monomial m 1) = ∏ s : w636089 m, p s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sigma]
  simp

theorem w179030 (g M : ℕ) : w308816 g M := by
  intro _ m τ z hτ
  have key := w454821
    (fun s : w636089 m => w745677 M τ (if s.1.isRight then z else 0) (w617845 s))
    (fun s => w644496 M τ z s.1) (fun s => w640123 hτ _ _)
    fun s => by
      rw [w056530]
      exact (w640123 hτ _ _).of_norm.hasSum
  rw [w476892]
  simpa only [w899908] using key

end w439130.w611278
