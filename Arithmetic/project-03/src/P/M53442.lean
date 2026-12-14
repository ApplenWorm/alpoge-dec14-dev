module
public import P.M68946
public import P.M27579
public import P.M56538
public import P.M26443

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open scoped Polynomial.Bivariate

namespace w439130.w250134

open w314732 in
theorem w979426.w330443 (m d : ℕ) : ∃ c : ℕ,
    ∀ (Φ : Type) [Finite Φ] (n D B k : ℕ) (Ω : Type) (F K : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)]
      [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] (J : Ω → ℝ) (S : ∀ o, w979426 (F o) (K o) Φ)
      (E : ∀ o, Submodule (F o) (K o)) (b : ∀ o, Fin m → K o) (C₀ : ℝ), n * D ≤ B →
      (∀ o, finrank ℚ (F o) = d) → (∀ o, Real.log (discr (F o)).natAbs ≤ C₀ * max 1 (J o)) →
      (∀ o, (S o).w026892 (E o) k n D) → (∀ o, LinearIndependent (F o) (b o)) →
      (∀ o, Submodule.span (F o) (Set.range (b o)) = E o) →
      (∀ c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        (fun o => (((S o).frame c₀).w021049 (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ∈
          w314732 F J) →
      ∃ (f : ∀ o, Fin m → K o) (lam : Ω → Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (w314732 F J)) (C : ℝ),
        P' * P = 1 ∧ ∀ o,
          w707386 (E o) ((S o).v922057 (E o) k) ((S o).norm B k)
            (c * ((discr (F o)).natAbs : ℝ) ^ c) (f o) (lam o) ∧
          (∀ a, f o a = ∑ i, v080867 o (P a i) • b o i) ∧ ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * max 1 (J o) := by
  obtain ⟨cf, hcf⟩ := w417423
  obtain ⟨c, hc⟩ : ∃ c, c = cf m d := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro Φ _ n D B k Ω F K _ _ _ _ J S E b C₀ hB hd hdisc w604799 hli w477261 w592256
  classical
  have hL : ∀ o, 1 ≤ max 1 (J o) := fun o => le_max_left _ _
  obtain ⟨C₁, w215285, hC₁⟩ := v983619 (F := F) (H := J)
    (α := {t : Φ × (Fin m → Fin (n + 1)) × Fin (n * D + 1) // ∑ a, (t.2.1 a : ℕ) ≤ n})
    fun t => ⟨_, w592256 t.1.1 (fun a => t.1.2.1 a) t.2 t.1.2.2⟩
  have w639603 : ∀ o a, b o a ∈ E o := fun o a => w477261 o ▸ Submodule.subset_span ⟨a, rfl⟩
  have w046262 : ∀ o c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
      ht ((((S o).frame c₀).w021049 (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ≤
        C₁ * max 1 (J o) := by
    intro o c₀ γ hγ i
    by_cases hi : i ≤ n * D
    · have hγ' : ∀ a, γ a < n + 1 := fun a => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ)
      exact hC₁ ⟨(c₀, fun a => ⟨γ a, hγ' a⟩, ⟨i, Nat.lt_succ_of_le hi⟩), hγ⟩ o
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, w158926]
      · exact mul_nonneg w215285 (zero_le_one.trans (hL o))
      · have h1 := (Frame.w435129 (fun a => (w604799 o).isBounded c₀ _ (w639603 o a)) γ).w336522
        have h2 : (∑ a, γ a) * D ≤ n * D := Nat.mul_le_mul_right D hγ
        omega
  obtain ⟨C, w819175, hCs⟩ := w979426.w477614 Φ m n D B d hB
  have key : ∀ o, ∃ (f : Fin m → K o) (lam : Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (F o)),
      w707386 (E o) ((S o).v922057 (E o) k) ((S o).norm B k) (c * ((discr (F o)).natAbs : ℝ) ^ c) f lam ∧
      (∀ a, f a = ∑ i, P a i • b o i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      (∀ a i, ht (P' a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (2 * (C * (C₁ + 1)) + 2 * (Real.log c + c * C₀)) * max 1 (J o) := by
    intro o
    obtain ⟨M, hM, w221939⟩ := hCs (F o) (K o) (S o) (E o) k (b o) (C₁ * max 1 (J o)) (hd o)
      (mul_nonneg w215285 (zero_le_one.trans (hL o))) (w604799 o) (hli o) (w477261 o) (w046262 o)
    obtain ⟨f, lam, hf⟩ := hcf (F o) (K o) m M (E o) _ _ (b o) w221939 (fun v s t => w979426.v789241 s t)
      (fun v a s => w979426.v434243 a s)
    rw [hd o, ← hc] at hf
    obtain ⟨P, P', hP, hPP', w627885, w917158⟩ := w221939.w018588 hf
    obtain ⟨N₀, hN₀, w091945, -⟩ := hf.index
    have w146387 : (1 : ℝ) ≤ c * ((discr (F o)).natAbs : ℝ) ^ c := le_trans (by exact_mod_cast hN₀) w091945
    have hc0 : c ≠ 0 := by
      rintro h
      rw [h] at w146387
      norm_num at w146387
    have w014420 : ((discr (F o)).natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (F o))
    have w119461 : Real.log (c * ((discr (F o)).natAbs : ℝ) ^ c) ≤ (Real.log c + c * C₀) * max 1 (J o) := by
      rw [Real.log_mul (by exact_mod_cast hc0) (pow_ne_zero _ w014420), Real.log_pow]
      have h1 := le_mul_of_one_le_right (Real.log_natCast_nonneg c) (hL o)
      have h2 := mul_le_mul_of_nonneg_left (hdisc o) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast w221939.pos
    have w260099 : Real.log M ≤ C * (C₁ + 1) * max 1 (J o) :=
      hM.trans (by nlinarith [mul_le_mul_of_nonneg_left (hL o) w819175])
    have w307765 := Real.log_nonneg w146387
    have w646646 := Real.log_nonneg hM1
    refine ⟨f, lam, P, P', hf, hP, hPP', fun a i => (w627885 a i).trans (by linarith),
      fun a i => (w917158 a i).trans (by linarith), fun a => ?_⟩
    have hlo := w221939.w278393 hf a
    have hhi := w221939.v485862 hf a
    have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log hpos hhi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
  choose f lam P P' hf hfP hPP' w627885 w917158 w605702 using key
  refine ⟨f, lam, Matrix.of fun a i => ⟨fun o => P o a i, v674953.mpr ⟨_, fun o => w627885 o a i⟩⟩,
    Matrix.of fun a i => ⟨fun o => P' o a i, v674953.mpr ⟨_, fun o => w917158 o a i⟩⟩, _, ?_,
    fun o => ⟨hf o, hfP o, w605702 o⟩⟩
  ext a i o
  have h := congrFun (congrFun (hPP' o) a) i
  rw [Matrix.mul_apply] at h
  change v080867 o _ = v080867 o _
  rw [Matrix.mul_apply, map_sum]
  simpa [Matrix.one_apply, apply_ite (v080867 o)] using h

open w314732 in
theorem Frame.w296235 {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ}
    (η : ∀ o, Frame (F o) (K o)) {n : ℕ} (hn : ∀ o, (η o).v838020 = n) {u : ∀ o, K o}
    (hu : ∀ o, (η o).v024771 (u o))
    (h : ∀ j, j < n → ∀ i, (fun o => ((η o).w021049 (u o ^ (j + 1))).coeff i) ∈ w314732 F J) (i j : ℕ) :
    (fun o => (((η o).v167555 (u o)).coeff j).coeff i) ∈ w314732 F J := by
  classical
  set S := w314732 F J
  have hr : ∀ r : ℕ, 0 < r → (fun o => -((r : F o))⁻¹) ∈ S := fun r _ =>
    neg_mem (v400669 (v481994 (fun _ => r) (Real.log r) fun o =>
      le_mul_of_one_le_right (Real.log_natCast_nonneg r) (le_max_left _ _)))
  have key : ∀ r, r ≤ n → ∀ i, (fun o => (((η o).v167555 (u o)).coeff (n - r)).coeff i) ∈ S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn i
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : ∀ o, ((η o).v167555 (u o)).coeff (n - 0) = 1 := fun o => by
        rw [Nat.sub_zero, ← hn o, ← (η o).w943751 (u o)]
        exact ((η o).w802296 (u o)).leadingCoeff
      simp only [h1, Polynomial.coeff_one]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact S.one_mem
      · simp only [hi, ↓reduceIte]
        exact S.zero_mem
    have hc : ∀ o, ((η o).v167555 (u o)).coeff (n - r) = Polynomial.C (-((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ((η o).v167555 (u o)).coeff (n - k) * (η o).w021049 (u o ^ (r - k)) := fun o => by
      have e := (hu o).w983022 (j := r) (by rw [hn o]; exact hrn)
      rw [hn o] at e
      rw [e, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul]
      have : (r : F o) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
      field_simp
      simp
    have : (fun o => (((η o).v167555 (u o)).coeff (n - r)).coeff i) = (fun o => -((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (fun o => (((η o).v167555 (u o)).coeff (n - k)).coeff x.1) *
            (fun o => ((η o).w021049 (u o ^ (r - k - 1 + 1))).coeff x.2) := by
      funext o
      rw [hc o, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Pi.mul_apply, Finset.sum_apply, Polynomial.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
    rw [this]
    refine mul_mem (hr r hr0) (sum_mem fun k hk => sum_mem fun x _ => mul_mem ?_ ?_)
    · exact ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega) x.1
    · exact h _ (by have := Finset.mem_range.mp hk; omega) x.2
  by_cases hj : j ≤ n
  · simpa [Nat.sub_sub_self hj] using key (n - j) (Nat.sub_le n j) i
  · have h0 : ∀ o, ((η o).v167555 (u o)).coeff j = 0 := fun o =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(η o).w943751, hn o]; omega)
    simp only [h0, Polynomial.coeff_zero]
    exact S.zero_mem

end w439130.w250134
