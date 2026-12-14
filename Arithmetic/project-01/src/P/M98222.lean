import Mathlib
import P.M59757
set_option autoImplicit false

namespace w810138.w468798
open Matrix Complex Metric

variable {g : ℕ}

private lemma w154946 (v : w541248 g) (i j : Fin g) : sym v j i = sym v i j := by
  unfold sym
  simp only [of_apply]
  split_ifs with h₁ h₂ h₂
  · have := le_antisymm h₁ h₂
    subst this
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h₂) h₁

private lemma w764387 (v : w541248 g) (i j : Fin g) : ‖sym v i j‖ ≤ ‖v‖ := by
  unfold sym
  simp only [of_apply]
  split_ifs <;> exact norm_le_pi_norm v _

private lemma w611440 (v z : w541248 g) (t : ℂ) (i j : Fin g) :
    sym (v + t • z) i j = sym v i j + t * sym z i j := by
  unfold sym
  simp only [of_apply]
  split_ifs <;> simp

private lemma w997505 (B : Matrix (Fin g) (Fin g) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ i j, |B i j| ≤ ε) (m : Fin g → ℝ) : |m ⬝ᵥ (B *ᵥ m)| ≤ g * ε * (m ⬝ᵥ m) := by
  have key : ∀ i j, |m i * (B i j * m j)| ≤ ε * ((m i * m i + m j * m j) / 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : |m i| * |m j| ≤ (m i * m i + m j * m j) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), abs_mul_abs_self (m i), abs_mul_abs_self (m j)]
    calc |m i| * (|B i j| * |m j|) = |B i j| * (|m i| * |m j|) := by ring
      _ ≤ ε * ((m i * m i + m j * m j) / 2) :=
        mul_le_mul (hB i j) h2 (by positivity) hε
  calc |m ⬝ᵥ (B *ᵥ m)| = |∑ i, ∑ j, m i * (B i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (B i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin g, ∑ j : Fin g, ε * ((m i * m i + m j * m j) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = g * ε * (m ⬝ᵥ m) := by
        simp only [dotProduct, ← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
        ring

private lemma w932904 {v : w541248 g} {X : ℝ} (hX : 0 < X) (h : w117227 v X) : v ∈ w624951 g := by
  refine ⟨IsSymm.ext fun i j => w154946 v i j, posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩⟩
  · ext i j
    simp [conjTranspose_apply, w154946 v i j]
  · intro m hm
    have hpos : 0 < m ⬝ᵥ m := by
      have h0 : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
      exact lt_of_le_of_ne h0 (Ne.symm fun h0 => hm (dotProduct_self_eq_zero.mp h0))
    have := h.2 m
    rw [star_trivial]
    by_contra hq
    nlinarith [not_lt.mp hq]

private lemma w972974 {v z : w541248 g} {X : ℝ} {t : ℂ} (hX : 1 ≤ X) (w573381 : w117227 v X)
    (ht : ‖t‖ * (X * ((2 * g + 2) * ‖z‖ + 1)) ≤ 1) : w117227 (v + t • z) (2 * X) := by
  have w966046 : 0 ≤ X := zero_le_one.trans hX
  have htX : 0 ≤ ‖t‖ * X := by positivity
  have ha : 0 ≤ ‖t‖ * ‖z‖ := by positivity
  have hε : ‖t‖ * ‖z‖ * X * (2 * g + 2) ≤ 1 := by
    have : 0 ≤ ‖t‖ * X * ((2 * g + 2) * ‖z‖) := by positivity
    nlinarith
  refine ⟨fun p => ?_, fun m => ?_⟩
  · have hp : ‖t‖ * ‖z p‖ ≤ ‖t‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm z p) (norm_nonneg t)
    have ha' : ‖t‖ * ‖z‖ ≤ X := by
      have : 0 ≤ (g : ℝ) * (‖t‖ * ‖z‖ * X) := by positivity
      nlinarith
    calc ‖(v + t • z) p‖ = ‖v p + t * z p‖ := rfl
      _ ≤ ‖v p‖ + ‖t‖ * ‖z p‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ X + ‖t‖ * ‖z‖ := add_le_add (w573381.1 p) hp
      _ ≤ 2 * X := by linarith
  · set B : Matrix (Fin g) (Fin g) ℝ := of fun i j => im (t * sym z i j)
    have hQ : m ⬝ᵥ ((sym (v + t • z)).map im *ᵥ m) =
        m ⬝ᵥ ((sym v).map im *ᵥ m) + m ⬝ᵥ (B *ᵥ m) := by
      rw [← dotProduct_add, ← add_mulVec]
      congr 2
      ext i j
      simp [B, w611440]
    have hB : ∀ i j, |B i j| ≤ ‖t‖ * ‖z‖ := fun i j =>
      (abs_im_le_norm _).trans ((norm_mul t _).trans_le
        (mul_le_mul_of_nonneg_left (w764387 z i j) (norm_nonneg t)))
    have hE := w997505 B ha hB m
    have hmm : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have h3 : 2 * X * g * (‖t‖ * ‖z‖) ≤ 1 := by
      have : 0 ≤ 2 * (‖t‖ * ‖z‖ * X) := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hmm
    have h5 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * X)
    have w911673 := neg_abs_le (m ⬝ᵥ (B *ᵥ m))
    have h1 := w573381.2 m
    rw [hQ]
    nlinarith

private lemma w666512.v983619 {F : w541248 g → ℂ} (hF : w666512 F) : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
    ∀ v ∈ w624951 g, ∀ X : ℝ, 1 ≤ X → w117227 v X → ‖F v‖ ≤ C * X ^ n := by
  obtain ⟨C, n, h⟩ := hF.2
  exact ⟨|C|, n, abs_nonneg C, fun v w573381 X hX hs =>
    (h v w573381 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

private lemma w666512.const (c : ℂ) : w666512 fun _ : w541248 g => c :=
  ⟨analyticOnNhd_const, ‖c‖, 0, fun _ _ _ _ _ => by simp⟩

private lemma w666512.v724479 (p : w612121 g) : w666512 fun v : w541248 g => v p :=
  ⟨fun v _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) p).analyticAt v, 1, 1,
    fun _ _ X _ hs => by simpa using hs.1 p⟩

private lemma w666512.add {F G : w541248 g → ℂ} (hF : w666512 F) (hG : w666512 G) : w666512 (F + G) := by
  obtain ⟨C, n, hC, h⟩ := hF.v983619
  obtain ⟨D, k, hD, h'⟩ := hG.v983619
  refine ⟨hF.1.add hG.1, C + D, n + k, fun v w573381 X hX hs => ?_⟩
  have h1 : X ^ n ≤ X ^ (n + k) := pow_le_pow_right₀ hX (by omega)
  have h2 : X ^ k ≤ X ^ (n + k) := pow_le_pow_right₀ hX (by omega)
  calc ‖(F + G) v‖ ≤ ‖F v‖ + ‖G v‖ := norm_add_le _ _
    _ ≤ C * X ^ n + D * X ^ k := add_le_add (h v w573381 X hX hs) (h' v w573381 X hX hs)
    _ ≤ C * X ^ (n + k) + D * X ^ (n + k) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (C + D) * X ^ (n + k) := by ring

private lemma w666512.mul {F G : w541248 g → ℂ} (hF : w666512 F) (hG : w666512 G) : w666512 (F * G) := by
  obtain ⟨C, n, hC, h⟩ := hF.v983619
  obtain ⟨D, k, hD, h'⟩ := hG.v983619
  refine ⟨hF.1.mul hG.1, C * D, n + k, fun v w573381 X hX hs => ?_⟩
  calc ‖(F * G) v‖ = ‖F v‖ * ‖G v‖ := norm_mul _ _
    _ ≤ (C * X ^ n) * (D * X ^ k) :=
      mul_le_mul (h v w573381 X hX hs) (h' v w573381 X hX hs) (norm_nonneg _) (by positivity)
    _ = C * D * X ^ (n + k) := by ring

private lemma w666512.v220819 {F : w541248 g → ℂ} (hF : w666512 F) (z : w541248 g) :
    w666512 fun v => fderiv ℂ F v z := by
  obtain ⟨C, n, hC, h⟩ := hF.v983619
  set K : ℝ := (2 * g + 2) * ‖z‖ + 1
  have hK0 : 0 < K := by positivity
  refine ⟨fun v w573381 =>
    ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (hF.1.fderiv v w573381), C * 2 ^ n * K, n + 1,
    fun v w573381 X hX hs => ?_⟩
  have w966046 : 0 < X := zero_lt_one.trans_le hX
  set r : ℝ := 1 / (X * K) with w125413
  have hr : 0 < r := by positivity
  have hmem : ∀ t ∈ closedBall (0 : ℂ) r, w117227 (v + t • z) (2 * X) ∧ v + t • z ∈ w624951 g := by
    intro t ht
    rw [mem_closedBall_zero_iff, w125413, le_div_iff₀ (by positivity)] at ht
    have hs' := w972974 hX hs ht
    exact ⟨hs', w932904 (by linarith) hs'⟩
  set f : ℂ → ℂ := fun t => F (v + t • z)
  have hd : DifferentiableOn ℂ f (closedBall 0 r) := fun t ht =>
    ((hF.1 _ (hmem t ht).2).differentiableAt.comp t
      ((differentiableAt_const v).add (differentiableAt_id.smul_const z))).differentiableWithinAt
  have w005232 : DiffContOnCl ℂ f (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball (0 : ℂ) hr.ne']
  have hbound : ∀ t ∈ sphere (0 : ℂ) r, ‖f t‖ ≤ C * (2 * X) ^ n := fun t ht =>
    h _ (hmem t (sphere_subset_closedBall ht)).2 (2 * X) (by linarith)
      (hmem t (sphere_subset_closedBall ht)).1
  have w197245 : deriv f 0 = _root_.fderiv ℂ F v z := by
    have h1 : HasDerivAt (fun t : ℂ => v + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have h2 : HasFDerivAt F (_root_.fderiv ℂ F v) (v + (0 : ℂ) • z) := by
      rw [zero_smul, add_zero]
      exact (hF.1 v w573381).differentiableAt.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  calc ‖_root_.fderiv ℂ F v z‖ = ‖deriv f 0‖ := by rw [w197245]
    _ ≤ C * (2 * X) ^ n / r := norm_deriv_le_of_forall_mem_sphere_norm_le hr w005232 hbound
    _ = C * 2 ^ n * K * X ^ (n + 1) := by
      rw [w125413]
      field_simp
      ring

theorem w160890 : w995950 := fun _ _ =>
  ⟨{ carrier := {F | w666512 F}
     mul_mem' := fun hF hG => hF.mul hG
     add_mem' := fun hF hG => hF.add hG
     algebraMap_mem' := fun c => w666512.const c },
    fun _ => Iff.rfl, w666512.v724479, fun _ hF z => hF.v220819 z⟩

end w810138.w468798
