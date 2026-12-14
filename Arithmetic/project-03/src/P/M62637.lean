module
public import P.M87805
public import P.M88079
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace w439130.w611278

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open w439130.v447140.v804606 (w426207 w737791)

variable {L : Type} [Field L] [NumberField L]

private def w180521 (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def w843710 (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((w180521 w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def w444471 (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then w843710 R (mk φ) else conj (w843710 R (mk φ))

private lemma w704414 (w : InfinitePlace L) :
    (w180521 w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : w180521 w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma w198170 (R : ℝ) (w : InfinitePlace L) :
    (w843710 R w).re = R * w180521 w := by
  unfold w843710
  split_ifs <;> simp

private lemma w008525 (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (w843710 R w).im = 0 := by
  unfold w843710
  simp [hw]

private lemma w335133 (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (w843710 R w).im = R := by
  unfold w843710
  simp [hw]

open Classical in
private lemma w255914 {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖w843710 R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(w180521 w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (w180521 w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold w843710
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (w704414 w)) hR

private lemma w731406 (R : ℝ) (φ : L →+* ℂ) :
    (w444471 R φ).re = R * w180521 (mk φ) := by
  unfold w444471
  split_ifs <;> simp [w198170]

private lemma w496308 {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖w444471 R φ‖ ≤ R * finrank ℚ L := by
  unfold w444471
  split_ifs
  · exact w255914 hR _
  · rw [Complex.norm_conj]
    exact w255914 hR _

private lemma w497775 {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖w843710 R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖w444471 R φ - φ a‖ ≤ ρ := by
  unfold w444471
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have w681963 : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [w681963, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma w806619 {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma w207441 {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma w302210 {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖w444471 R φ - w444471 R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have w588651 := w335133 R hnr
    unfold w444471
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have w713276 : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact w806619 hR w588651
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have w713276 : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact w806619 hR w588651
  · have hk : w180521 (mk φ) ≠ w180521 (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have w795422 : (w444471 R φ - w444471 R ψ).re =
        R * ((w180521 (mk φ) : ℝ) - w180521 (mk ψ)) := by
      rw [Complex.sub_re, w731406, w731406]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(w180521 (mk φ) : ℝ) - w180521 (mk ψ)| :=
        mul_le_mul_of_nonneg_left (w207441 hk) hR
      _ = |(w444471 R φ - w444471 R ψ).re| := by
        rw [w795422, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem w484204 : w234915 := by
  refine ⟨fun N => w426207 N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ w490760 L _ _ w706792 H hH
  have hL : finrank ℚ L ≤ N := w706792.trans w490760
  have hF : (((w426207 N + N + 3 : ℕ)) : ℝ) = (w426207 N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (w426207 N : ℝ) + N + 3 with w517777
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (w426207 n : ℝ) ≤ w426207 N := by
    unfold w426207
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have w120882 : (0 : ℝ) ≤ w426207 N := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have w819175 : 3 ≤ C := by rw [w517777]; linarith
  have hsplit : C * (x + 1) = (w426207 N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [w517777]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (w426207 n : ℝ) * (1 + x) ≤
      (w426207 N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have w050718 : 3 ≤ H := by
    have := mul_nonneg w120882 (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have w221876 : 0 ≤ R := (Real.exp_pos H).le
  have w157310 : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := w737791 n L rfl
    (w843710 R) (fun w hw => w008525 R hw)
  set ρ := Real.exp ((w426207 n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have w455866 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have w354342 : 4 * ρ = Real.exp (Real.log 4 + (w426207 n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [w354342]
    exact Real.exp_le_exp.mpr (by linarith)
  have w337904 := w497775 hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := w302210 w221876 h
    have h2 := w337904 φ
    have h3 := w337904 ψ
    have e : w444471 R φ - w444471 R ψ =
        (w444471 R φ - φ a) - (w444471 R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((w444471 R φ - φ a) - (w444471 R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (w444471 R φ - φ a) (w444471 R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := w496308 w221876 φ
    have h2 := w337904 φ
    have h3 : ‖φ a‖ ≤ ‖w444471 R φ‖ + ‖w444471 R φ - φ a‖ := by
      have := norm_sub_le (w444471 R φ) (w444471 R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd w221876
    have w911673 : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 w221876
    rw [Real.exp_add]
    linarith
  have w928366 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have w173801 : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have w961853 : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg w961853]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact w928366 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra w713276
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => w713276 (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => w928366 φ, fun φ ψ h => ?_, w173801⟩
  have h := hsep φ ψ h
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log w157310 h

end w439130.w611278
