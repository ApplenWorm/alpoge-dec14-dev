module
public import P.M87805

noncomputable section

namespace w439130.w611278

open NumberField Height Module

private lemma w757622 {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  by_contra w713276
  rw [abs_lt] at h
  rcases Nat.lt_or_gt_of_ne w713276 with hl | hl
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hl
    linarith [h.1]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hl
    linarith [h.2]

private lemma w788641 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) (δ : ℝ)
    (f₀ : ι) (hf₀ : δ ≤ ‖z f₀‖) (hδ : 0 < δ) :
    (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2).card ≤
      (d + 1) ^ (Fintype.card ι - 1) := by
  have hinj : Set.InjOn (fun (c : ι → Fin (d + 1)) (f : {f // f ≠ f₀}) => c f)
      (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2) := by
    intro c hc c' hc' hcc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hoff : ∀ f, f ≠ f₀ → c f = c' f := fun f hf => congrFun hcc ⟨f, hf⟩
    have hdiff : ∑ f, ((c f : ℕ) : ℂ) * z f - ∑ f, ((c' f : ℕ) : ℂ) * z f =
        (((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)) * z f₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f₀]
      · ring
      · intro f _ hf
        rw [hoff f hf]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hlt : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ * ‖z f₀‖ < ‖z f₀‖ := by
      rw [← norm_mul, ← hdiff]
      calc _ ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ + ‖∑ f, ((c' f : ℕ) : ℂ) * z f‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hc hc'
        _ = δ := by ring
        _ ≤ _ := hf₀
    have hpos : 0 < ‖z f₀‖ := lt_of_lt_of_le hδ hf₀
    have h1 : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ < 1 := by
      by_contra h
      push Not at h
      nlinarith
    have w795422 : ((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ) =
        ((((c f₀ : ℕ) : ℝ) - ((c' f₀ : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [w795422, Complex.norm_real, Real.norm_eq_abs] at h1
    have h0 : c f₀ = c' f₀ := Fin.ext (w757622 h1)
    funext f
    by_cases hf : f = f₀
    · subst hf
      exact h0
    · exact hoff f hf
  calc _ ≤ (Finset.univ : Finset ({f // f ≠ f₀} → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => by simp) hinj
    _ = (d + 1) ^ (Fintype.card ι - 1) := by
        simp [Finset.card_univ, Fintype.card_subtype_compl]

private lemma w245360 {E ι : Type} [Fintype E] [Fintype ι] (d : ℕ)
    (hE : Fintype.card E ≤ d) (z : E → ι → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ e, ∃ f, δ ≤ ‖z e f‖) :
    ∃ c : ι → Fin (d + 1), ∀ e, δ / 2 ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ := by
  classical
  rcases isEmpty_or_nonempty E with w076856 | ⟨⟨e₀⟩⟩
  · exact ⟨fun _ => 0, fun e => isEmptyElim e⟩
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨(hz e₀).choose⟩
  let w757149 : E → Finset (ι → Fin (d + 1)) := fun e =>
    Finset.univ.filter fun c => ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ < δ / 2
  have hcard : ∀ e, (w757149 e).card ≤ (d + 1) ^ (Fintype.card ι - 1) := fun e =>
    w788641 d (z e) δ (hz e).choose (hz e).choose_spec hδ
  have hlt : (Finset.univ.biUnion w757149).card < (Finset.univ : Finset (ι → Fin (d + 1))).card := by
    calc _ ≤ ∑ e, (w757149 e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e : E, (d + 1) ^ (Fintype.card ι - 1) := Finset.sum_le_sum fun e _ => hcard e
      _ = Fintype.card E * (d + 1) ^ (Fintype.card ι - 1) := by simp
      _ ≤ d * (d + 1) ^ (Fintype.card ι - 1) := Nat.mul_le_mul_right _ hE
      _ < (d + 1) * (d + 1) ^ (Fintype.card ι - 1) :=
          Nat.mul_lt_mul_of_pos_right (lt_add_one d) (by positivity)
      _ = (d + 1) ^ Fintype.card ι := by
          rw [← pow_succ']
          congr 1
          omega
      _ = _ := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun e => ?_⟩
  by_contra h
  push Not at h
  exact hc (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)

private lemma w556068 {L : Type} [Field L] [NumberField L] (k : ℕ) :
    logHeight₁ (k : L) ≤ finrank ℚ L * Real.log k := by
  have h := logHeight₁_sum_le (K := L) (Finset.range k) (fun _ => (1 : L))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero] at h
  rwa [totalWeight_eq_finrank L] at h

private lemma w943694 {L : Type} [Field L] [NumberField L] (x : L) :
    logHeight ![(1 : L), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma w591363 (d g : ℕ) (ι : Type) [Fintype ι] (L : Type) [Field L]
    [NumberField L] (hd : finrank ℚ L ≤ d) (ω : ι → L) (B : ℝ)
    (w800715 : ∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖)
    (w324326 : ∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) :
    ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
      (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp ((g + d + Real.log (Fintype.card ι) +
        Fintype.card ι * d + Real.log (2 * d + 1)) * (B + 1))) ∧
      ∀ f, logHeight ![(1 : L), A f] ≤ (g + d + Real.log (Fintype.card ι) +
        Fintype.card ι * d + Real.log (2 * d + 1)) * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1)) := by
  classical
  set n := Fintype.card ι
  set C : ℝ := g + d + Real.log n + n * d + Real.log (2 * d + 1) with hC
  have w555781 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have w336199 : 0 ≤ Real.log (2 * d + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have w889731 : Fintype.card (L →+* ℂ) = finrank ℚ L := NumberField.Embeddings.card L ℂ
  have hEpos : 0 < Fintype.card (L →+* ℂ) := by rw [w889731]; exact Module.finrank_pos
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hEpos
  have hB : 0 ≤ B := by
    obtain ⟨f, hf⟩ := w800715 φ₀
    have := (hf.trans (w324326 φ₀ f))
    rw [Real.exp_le_exp] at this
    linarith
  set δ : ℝ := Real.exp (-B) ^ g with w930953
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hc⟩ := w245360 (E := L →+* ℂ) d (w889731.le.trans hd)
    (fun φ f => φ (ω f) ^ g) δ hδ (fun φ => by
      obtain ⟨f, hf⟩ := w800715 φ
      exact ⟨f, by rw [norm_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le hf g⟩)
  set Q : L := ∑ f, ((c f : ℕ) : L) * ω f ^ g with hQ
  have w985744 : ∀ φ : L →+* ℂ, φ Q = ∑ f, ((c f : ℕ) : ℂ) * φ (ω f) ^ g := by
    intro φ
    simp [hQ, map_sum, map_mul, map_pow, map_natCast]
  have w965036 : ∀ φ : L →+* ℂ, δ / 2 ≤ ‖φ Q‖ := fun φ => by rw [w985744]; exact hc φ
  have w307765 : Q ≠ 0 := by
    intro h
    have := w965036 φ₀
    rw [h, map_zero, norm_zero] at this
    linarith
  have w376090 : (g : ℝ) ≤ C := by
    rw [hC]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ⟨fun f => ((c f : ℕ) : L) * Q⁻¹, ?_, ?_, ?_⟩
  · calc ∑ f, ((c f : ℕ) : L) * Q⁻¹ * ω f ^ g = (∑ f, ((c f : ℕ) : L) * ω f ^ g) * Q⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by ring
      _ = 1 := by rw [← hQ]; exact mul_inv_cancel₀ w307765
  · intro φ f
    have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
    have hpos : 0 < ‖φ Q‖ := lt_of_lt_of_le (by positivity) (w965036 φ)
    simp only
    rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ((c f : ℕ) : ℝ) * ‖φ Q‖⁻¹ ≤ d * (δ / 2)⁻¹ := by
      gcongr
      exact w965036 φ
    have h2 : (d : ℝ) * (δ / 2)⁻¹ ≤ (2 * d + 1) * Real.exp (g * B) := by
      have w849748 : δ * Real.exp (g * B) = 1 := by
        rw [w930953, ← Real.exp_nat_mul, ← Real.exp_add]
        simp
      have : (δ / 2)⁻¹ = 2 * Real.exp (g * B) := by
        field_simp
        linarith [w849748]
      rw [this]
      nlinarith [Real.exp_pos (g * B)]
    have h3 : (2 * d + 1) * Real.exp (g * B) ≤ Real.exp (C * (B + 1)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * d + 1 by positivity), ← Real.exp_add,
        Real.exp_le_exp]
      have : Real.log (2 * d + 1) ≤ C := by
        rw [hC]
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg g : (0 : ℝ) ≤ g),
          mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      nlinarith
    linarith
  · intro f
    set W : ℝ := (finrank ℚ L : ℝ) with hW
    have w547309 : 0 ≤ W := Nat.cast_nonneg _
    have w083233 : ∀ f, logHeight₁ ((c f : ℕ) : L) ≤ W * d := by
      intro f
      have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
      calc _ ≤ W * Real.log (c f : ℕ) := w556068 _
        _ ≤ W * d := by
          gcongr
          exact (Real.log_le_self (Nat.cast_nonneg _)).trans hcf
    have w261472 : logHeight₁ Q ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
      calc logHeight₁ Q ≤ totalWeight L * Real.log (Finset.univ : Finset ι).card +
            ∑ f, logHeight₁ (((c f : ℕ) : L) * ω f ^ g) := logHeight₁_sum_le _ _
        _ ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
          rw [totalWeight_eq_finrank L, Finset.card_univ]
          gcongr with f
          calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ (ω f ^ g) := logHeight₁_mul_le _ _
            _ ≤ _ := by rw [logHeight₁_pow]; linarith [w083233 f]
    have hS : ∑ f, (W * d + g * logHeight₁ (ω f)) =
        n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
      simp only [w943694]
      rfl
    have w453131 : 0 ≤ ∑ f', logHeight ![(1 : L), ω f'] :=
      Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hD : 0 ≤ Real.log |(discr L : ℝ)| := by
      apply Real.log_nonneg
      have h := NumberField.discr_ne_zero L
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    rw [w943694]
    have hA : logHeight₁ (((c f : ℕ) : L) * Q⁻¹) ≤
        W * d + W * Real.log n + n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ Q⁻¹ := logHeight₁_mul_le _ _
        _ ≤ _ := by rw [logHeight₁_inv]; linarith [w083233 f, w261472, hS]
    refine hA.trans ?_
    set S := ∑ f', logHeight ![(1 : L), ω f']
    have w734784 : (d : ℝ) + Real.log n + n * d ≤ C := by
      rw [hC]
      nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    have w819175 : 0 ≤ C := le_trans (Nat.cast_nonneg g) w376090
    have e1 : (g : ℝ) * S ≤ C * S := mul_le_mul_of_nonneg_right w376090 w453131
    have e2 : W * (d + Real.log n + n * d) ≤ W * C := mul_le_mul_of_nonneg_left w734784 w547309
    have w694113 : W * C ≤ C * (W * (B + 1)) := by nlinarith [mul_nonneg w819175 w547309]
    have w033666 : 0 ≤ C * Real.log |(discr L : ℝ)| := mul_nonneg w819175 hD
    nlinarith

private lemma w466562 (N d g n : ℕ) (hd : d ≤ N) (hg : g ≤ N) (hn : n ≤ N) :
    (g + d + Real.log n + n * d + Real.log (2 * d + 1) : ℝ) ≤ ((N * N + 5 * N : ℕ) : ℝ) := by
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hg' : (g : ℝ) ≤ N := by exact_mod_cast hg
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h1 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : Real.log (2 * d + 1) ≤ 2 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d + 1 by positivity)
    linarith
  have h3 : (n : ℝ) * d ≤ N * N := mul_le_mul hn' hd' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push_cast
  linarith

public theorem w852919 : w259028 := by
  refine ⟨fun N => N * N + 5 * N, ?_, ?_⟩
  · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)
      (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)).to_comp
  intro N d g ι _ w490760 w469849 hnN L _ _ hd ω B w800715 w324326
  obtain ⟨A, hsum, w075085, w774704⟩ := w591363 d g ι L hd ω B w800715 w324326
  have hCF := w466562 N d g (Fintype.card ι) w490760 w469849 hnN
  have hEpos : 0 < Fintype.card (L →+* ℂ) := by
    rw [NumberField.Embeddings.card L ℂ]
    exact Module.finrank_pos
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hEpos
  have hB : 0 ≤ B := by
    obtain ⟨f, hf⟩ := w800715 φ₀
    have := hf.trans (w324326 φ₀ f)
    rw [Real.exp_le_exp] at this
    linarith
  have w453131 : 0 ≤ ∑ f', logHeight ![(1 : L), ω f'] :=
    Finset.sum_nonneg fun _ _ => logHeight_nonneg _
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero L
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have hW : 0 ≤ (finrank ℚ L : ℝ) * (B + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨A, hsum, fun φ f => (w075085 φ f).trans ?_, fun f => (w774704 f).trans ?_⟩
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCF (by linarith))
  · exact mul_le_mul_of_nonneg_right hCF (by linarith)

end w439130.w611278
