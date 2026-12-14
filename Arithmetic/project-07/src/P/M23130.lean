module
public import P.M66456

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

section w075803
variable {F : Type} [Field F] [NumberField F]

private lemma w051990 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w472959 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma w586136 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma w112910 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w731930 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [w731930] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma w718574 {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w472959]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := w112910 (f a) (∑ x ∈ s, f x)
    push_cast
    linarith

private lemma w979866 {n : ℕ} {h h' : ℝ} (p q : F[X]) (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hph : ∀ j, ht (p.coeff j) ≤ h) (w348626 : ∀ j, ht (q.coeff j) ≤ h')
    (j : ℕ) : ht ((p * q).coeff j) ≤ (2 * n + 1) * (h + h' + 1) := by
  have h0 : 0 ≤ h := (w051990 _).trans (hph 0)
  have w918091 : 0 ≤ h' := (w051990 _).trans (w348626 0)
  by_cases hj : j ≤ 2 * n
  · rw [coeff_mul]
    have hs := w718574 (Finset.HasAntidiagonal.antidiagonal j)
      (fun x => p.coeff x.1 * q.coeff x.2) (h + h')
      fun x _ => (w586136 _ _).trans (add_le_add (hph _) (w348626 _))
    rw [Finset.Nat.card_antidiagonal] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.succ_le_succ hj
  · have w795580 : (p * q).natDegree < j :=
      (natDegree_mul_le.trans (by omega)).trans_lt (by omega : 2 * n < j)
    rw [coeff_eq_zero_of_natDegree_lt w795580, w472959]
    positivity

end w075803

private lemma w005700 (g : ℕ) : 2 * g ≤ w627449 g := by
  unfold w627449
  have h1 : 1 ≤ 4 * (g + 1) := by omega
  calc 2 * g ≤ 4 * (g + 1) := by omega
    _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)

private lemma w790655 (g : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    2 * ((2 * g + 1 : ℝ) * ((2 * g + 1) * (H + H + 1) + 1)) ≤ w627449 g * (1 + H) := by
  unfold w627449
  push_cast
  have hk : (1 : ℝ) ≤ g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  set k : ℝ := g + 1 with w082246
  have e : (2 * g + 1 : ℝ) = 2 * k - 1 := by rw [w082246]; ring
  rw [e, show (4 * ((g : ℝ) + 1)) = 4 * k by rw [w082246]]
  have w053627 : k ≤ k ^ 2 := by nlinarith
  have w963490 : k ^ 2 ≤ k ^ 4 := by nlinarith
  have w119855 : 0 ≤ 1 + H := by linarith
  have step : 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := by
    nlinarith
  calc 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := step
    _ ≤ 256 * k ^ 4 * (1 + H) := by nlinarith
    _ = (4 * k) ^ 4 * (1 + H) := by ring

private lemma w694040 {F : Type} [Field F] {A : F[X][X]} {m n : ℕ} (h : w027929 A m)
    (hmn : m ≤ n) :
    w027929 A n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

theorem w537814 : w709765 := by
  intro F K _ _ _ _ t y g H a b ha hb
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, hab⟩ := ha
  obtain ⟨A', B', hB', hA', w922243, w237838, w888564, w917417⟩ := hb
  simp only [AlgHom.toRingHom_eq_coe] at hab w917417 ⊢
  have hH : 0 ≤ H := (w051990 _).trans (w081617 0)
  have h2g := w005700 g
  have hbound := w790655 g hH
  set E : ℝ := (2 * g + 1 : ℝ) * (H + H + 1) with w730890
  have w076856 : 0 ≤ E := by positivity
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hg1 : (1 : ℝ) ≤ 2 * g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  have w740289 : E + 1 ≤ (2 * g + 1 : ℝ) * (E + 1) := by nlinarith
  have hcoeff : ∀ (p q : F[X]), p.natDegree ≤ g → q.natDegree ≤ g → (∀ j, ht (p.coeff j) ≤ H) →
      (∀ j, ht (q.coeff j) ≤ H) → ∀ j, ht ((p * q).coeff j) ≤ E :=
    fun p q hp hq hph w348626 j => w979866 p q hp hq hph w348626 j
  have hden : ∀ j, ht ((B * B').coeff j) ≤ w627449 g * (1 + H) := fun j =>
    (hcoeff B B' w259668 w922243 w081617 w888564 j).trans (by linarith)
  have w391557 : (B * B').natDegree ≤ w627449 g := natDegree_mul_le.trans (by omega)
  constructor
  · refine ⟨A * C B' + A' * C B, B * B', mul_ne_zero hB hB', ?_, w391557, ?_, hden, ?_⟩
    · refine w694040 ⟨?_, fun i => ?_⟩ h2g
      · exact natDegree_add_le_of_degree_le
          ((natDegree_mul_C_le _ _).trans (by have := hA.1; omega))
          ((natDegree_mul_C_le _ _).trans (by have := hA'.1; omega))
      · rw [coeff_add, coeff_mul_C, coeff_mul_C]
        exact natDegree_add_le_of_degree_le
          (natDegree_mul_le.trans (by have := hA.2 i; omega))
          (natDegree_mul_le.trans (by have := hA'.2 i; omega))
    · intro i j
      rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
      have h1 := hcoeff _ _ (hA.2 i) w922243 (w318764 i) w888564 j
      have h2 := hcoeff _ _ (hA'.2 i) w259668 (w237838 i) w081617 j
      have := w112910 ((A.coeff i * B').coeff j) ((A'.coeff i * B).coeff j)
      nlinarith
    · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      linear_combination (aeval t B') * hab + (aeval t B) * w917417
  · refine ⟨A * A', B * B', mul_ne_zero hB hB', ?_, w391557, ?_, hden, ?_⟩
    · refine w694040 ⟨natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega),
        fun i => ?_⟩ h2g
      rw [coeff_mul]
      exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
        natDegree_mul_le.trans (by have := hA.2 x.1; have := hA'.2 x.2; omega)
    · intro i j
      by_cases hi : i ≤ 2 * g
      · rw [coeff_mul, finsetSum_coeff]
        have hs := w718574 (Finset.HasAntidiagonal.antidiagonal i)
          (fun x => (A.coeff x.1 * A'.coeff x.2).coeff j) E
          fun x _ => hcoeff _ _ (hA.2 x.1) (hA'.2 x.2) (w318764 x.1) (w237838 x.2) j
        rw [Finset.Nat.card_antidiagonal] at hs
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast Nat.succ_le_succ hi
        refine hs.trans ((mul_le_mul_of_nonneg_right hi' (by linarith)).trans ?_)
        linarith
      · have w795580 : (A * A').natDegree < i :=
          (natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega)).trans_lt
            (by omega : 2 * g < i)
        rw [coeff_eq_zero_of_natDegree_lt w795580, coeff_zero, w472959]
        positivity
    · rw [eval₂_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe]
      linear_combination (aeval t B' * b) * hab +
        (A.eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y) * w917417

end w387988.w897473
