import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma v391426 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma v442264 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma v270690 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, v442264]

lemma w935911 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, v391426, v442264]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : w626514 K W N)

lemma w126749 (w512847 : Z.v602443) : 0 < Z.B Z.f Z.H := by
  rcases w512847.w455305.2.lt_or_eq with h | h
  · exact h
  · have := w512847.w431114 Z.H h.symm
    linarith [w512847.w455305.1]

lemma w011199 (w512847 : Z.v602443) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := w126749 Z w512847
  obtain ⟨t, ht⟩ := w512847.rat D
  obtain ⟨p, hp⟩ := w512847.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have w592256 : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [v270690, ht, hp, w592256]; push_cast; ring
  have ha := w512847.w431114 _ hf
  rw [w935911 Z.B w512847.symm] at ha
  have hb := v270690 Z.B (-r) Z.H D Z.H
  rw [w512847.symm D Z.H] at ha
  rw [ht, w592256, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [w512847.w455305.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma v439092 (w512847 : Z.v602443) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (w883164 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := w512847.rat D
  obtain ⟨p, hp⟩ := w512847.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [v270690, ht, hp]; linarith
    have hE := w512847.w431114 _ hf
    rw [w935911 Z.B w512847.symm, w512847.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le w883164]
  · have := w512847.w431114 D h
    linarith
  · exact h

lemma w974351 (w512847 : Z.v602443) (D : N) : 0 ≤ q Z D := by
  have := w011199 Z w512847 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def w455305 (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma w639026 (w512847 : Z.v602443) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * w455305 Z x y * r + q Z x := by
  unfold q w455305
  rw [w935911 Z.B w512847.symm, v270690]
  ring

lemma v015092 (w512847 : Z.v602443) (x y : N) : w455305 Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * w455305 Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← w639026 Z w512847]
      exact w974351 Z w512847 _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma w463551 (w512847 : Z.v602443) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (w573381 : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := w639026 Z w512847 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := v015092 Z w512847 x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (w974351 Z w512847 y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu w573381
  have hb : w455305 Z x y ≤ u * v := by
    rcases le_or_gt (w455305 Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma v078602 (w512847 : Z.v602443) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact w463551 Z w512847 _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : w140933 := by
  intro K W N _ _ _ _ _ Z w512847
  exact ⟨index.w126749 Z w512847, index.w011199 Z w512847, index.v439092 Z w512847, index.v078602 Z w512847⟩

end w439130.w893729.v037641
