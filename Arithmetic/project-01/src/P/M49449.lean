module
public import P.M87805
import P.M37244
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial NumberField Module

private lemma w312533 {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mahlerMeasure_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, ih]

private lemma w479340 {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    {D : ℝ} (hD : 0 ≤ D) {d : ℕ} (hs : s.card ≤ d) (hsize : ∀ i ∈ s, ‖v i‖ ≤ Real.exp D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Real.exp (-D) ≤ ‖v i - v j‖) {i : ι} (hi : i ∈ s) (k : ℕ) :
    ‖(Lagrange.basis s v i).coeff k‖ ≤ 2 ^ d * Real.exp (2 * D * d) := by
  have hinj : Set.InjOn v s := by
    intro a ha b hb hab
    by_contra w713276
    have := hsep a ha b hb w713276
    rw [hab, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have hmeas : (Lagrange.basis s v i).mahlerMeasure ≤ Real.exp (2 * D * d) := by
    rw [Lagrange.basis, w312533]
    have hfac : ∀ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure ≤
        Real.exp (2 * D) := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      have hjs := Finset.mem_of_mem_erase hj
      rw [Lagrange.basisDivisor, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C,
        norm_inv, show 2 * D = D + D by ring, Real.exp_add]
      have h1 : ‖v i - v j‖⁻¹ ≤ Real.exp D := by
        have hpos : 0 < ‖v i - v j‖ := lt_of_lt_of_le (Real.exp_pos _) (hsep i hi j hjs hji.symm)
        rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
        exact hsep i hi j hjs hji.symm
      have h2 : max 1 ‖v j‖ ≤ Real.exp D := max_le (Real.one_le_exp hD) (hsize j hjs)
      exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    calc ∏ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure
        ≤ ∏ _j ∈ s.erase i, Real.exp (2 * D) :=
          Finset.prod_le_prod₀ (fun _ _ => mahlerMeasure_nonneg _) hfac
      _ = Real.exp (2 * D) ^ (s.erase i).card := Finset.prod_const _
      _ ≤ Real.exp (2 * D) ^ d :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity))
            ((Finset.card_erase_le).trans hs)
      _ = Real.exp (2 * D * d) := by rw [← Real.exp_nat_mul]; ring_nf
  have w795580 : (Lagrange.basis s v i).natDegree ≤ d := by
    rw [Lagrange.natDegree_basis hinj hi]
    omega
  calc ‖(Lagrange.basis s v i).coeff k‖
      ≤ ((Lagrange.basis s v i).natDegree.choose k : ℝ) * (Lagrange.basis s v i).mahlerMeasure :=
        norm_coeff_le_choose_mul_mahlerMeasure k _
    _ ≤ 2 ^ d * Real.exp (2 * D * d) := by
        gcongr
        · exact (mahlerMeasure_nonneg _)
        · calc ((Lagrange.basis s v i).natDegree.choose k : ℝ)
              ≤ 2 ^ (Lagrange.basis s v i).natDegree := by exact_mod_cast Nat.choose_le_two_pow _ _
            _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) w795580

private lemma w975270 {L : Type*} [Field L] [NumberField L] {d : ℕ}
    (hd : finrank ℚ L ≤ d) {θ : L} {D : ℝ} (hD : 0 ≤ D)
    (hsize : ∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp D)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-D) ≤ ‖φ θ - ψ θ‖) {α : L} {B : ℝ}
    (hα : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) (c : Fin (finrank ℚ L) → ℚ)
    (hc : α = ∑ k, (c k : L) * θ ^ (k : ℕ)) (k : Fin (finrank ℚ L)) :
    |(c k : ℝ)| ≤ (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by
  classical
  set s : Finset (L →+* ℂ) := Finset.univ with hs
  set v : (L →+* ℂ) → ℂ := fun φ => φ θ with w573381
  set P : ℂ[X] := ∑ j : Fin (finrank ℚ L), C ((c j : ℚ) : ℂ) * X ^ (j : ℕ) with hP
  have hcard : s.card = finrank ℚ L := by
    rw [hs, Finset.card_univ, NumberField.Embeddings.card]
  have hinj : Set.InjOn v s := by
    intro φ _ ψ _ h
    by_contra w713276
    have := hsep φ ψ w713276
    simp only [w573381] at h
    rw [h, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have heval : ∀ φ : L →+* ℂ, P.eval (v φ) = φ α := by
    intro φ
    simp [hP, w573381, hc, eval_finsetSum, map_sum]
  have w534171 := Lagrange.eq_interpolate hinj (f := P)
    (by rw [hcard]; exact degree_sum_fin_lt _)
  have hcoeff : ((c k : ℚ) : ℂ) = ∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k := by
    have h1 : P.coeff k = (c k : ℂ) := by
      simp [hP, Fin.val_inj]
    rw [← h1, w534171]
    simp [Lagrange.interpolate_apply, coeff_C_mul, heval]
  have w220495 : ∀ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ ≤
      Real.exp B * (2 ^ d * Real.exp (2 * D * d)) := by
    intro φ hφ
    rw [norm_mul]
    exact mul_le_mul (hα φ)
      (w479340 s v hD (by rw [hcard]; exact hd) (fun ψ _ => hsize ψ)
        (fun φ _ ψ _ h => hsep φ ψ h) hφ k) (norm_nonneg _) (Real.exp_pos _).le
  rw [← Complex.norm_ratCast, hcoeff]
  calc ‖∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k‖
      ≤ ∑ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ := norm_sum_le _ _
    _ ≤ s.card • (Real.exp B * (2 ^ d * Real.exp (2 * D * d))) :=
        Finset.sum_le_card_nsmul _ _ _ w220495
    _ = (s.card : ℝ) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        rw [nsmul_eq_mul]; ring
    _ ≤ (d + 1) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        gcongr
        have : s.card ≤ d := by rw [hcard]; exact hd
        exact_mod_cast this.trans (Nat.le_succ d)
    _ = (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by ring

private lemma w278905 {N d C₁ : ℕ} (hd : d ≤ N) (hC₁ : C₁ ≤ N) (B : ℝ) :
    (d + 1) * 2 ^ d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B ≤
      Real.exp (B + ((2 * N * (N + 1) : ℕ) : ℝ)) := by
  have h1 : ((d : ℝ) + 1) ≤ Real.exp d := by
    have := Real.add_one_le_exp (d : ℝ)
    linarith
  have h2 : (2 : ℝ) ^ d ≤ Real.exp d := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ d ≤ Real.exp 1 ^ d := pow_le_pow_left₀ (by norm_num) he d
      _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have w784561 : (C₁ : ℝ) ≤ N := by exact_mod_cast hC₁
  have w742565 : (C₁ : ℝ) * d ≤ N * N :=
    mul_le_mul w784561 hdR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc (d + 1) * 2 ^ d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B
      ≤ Real.exp d * Real.exp d * Real.exp (2 * (C₁ : ℝ) * d) * Real.exp B := by
        gcongr
    _ = Real.exp (d + d + 2 * (C₁ : ℝ) * d + B) := by simp only [Real.exp_add]
    _ ≤ Real.exp (B + ((2 * N * (N + 1) : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith

private lemma w931091 : Computable fun N : ℕ => 2 * N * (N + 1) :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    Primrec.succ).to_comp

theorem w613825 : w561002 := by
  refine ⟨fun N => 2 * N * (N + 1), w931091, ?_⟩
  intro N d C₁ w490760 w306209 L _ _ hd
  obtain ⟨C₂, hC₂⟩ := w376103 d (C₁ : ℝ)
  obtain ⟨w075085, w925849⟩ := hC₂ L hd
  refine ⟨fun θ hθ hsize hsep α B hα => ?_, w925849⟩
  obtain ⟨c, hc, -⟩ := w075085 θ hθ hsize hsep α B hα
  exact ⟨c, hc, fun k => (w975270 hd (Nat.cast_nonneg C₁) hsize hsep hα c hc k).trans
    (w278905 w490760 w306209 B)⟩

end w439130.w611278
