import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem w330657 : w260135 → w645496 → w441309 → w803503 → w050044 → w090717 → w544509 := by
  intro p2 w042049 w862646 w023185 w605979 w439113 K L _ _ _ s s' p₀ D n k j Λ U A A' Z Z' α β α' β' hU ⟨g, hg, w510753⟩ ⟨g', hg', w308122⟩ hn hj w512847
    w441061 hp
  have mem : ∀ p q φ, φ ∈ w225583 L p q ↔ ∃ G ∈ box p q, ev G = φ := fun p q => (w605979 L p q 0 0 0 0).2.2.2.2.2.2.2.2.2.2.2
  have mono : ∀ {p q p' q' φ}, p ≤ p' → q ≤ q' → φ ∈ w225583 L p q → φ ∈ w225583 L p' q' := fun hp hq h => by
    obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
    exact (mem _ _ _).2 ⟨G, ⟨hG.1.trans hp, hG.2.trans hq⟩, rfl⟩
  have mul : ∀ {p q p' q' φ ψ}, φ ∈ w225583 L p q → ψ ∈ w225583 L p' q' → φ * ψ ∈ w225583 L (p + p') (q + q') :=
    fun h h' => by
      obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
      obtain ⟨H, hH, rfl⟩ := (mem _ _ _).1 h'
      exact (mem _ _ _).2 ⟨G * H, (w605979 L _ _ _ _ G H).1 hG hH, funext fun z => evalEval_mul _ _ _ _⟩
  have w932599 : ∀ (f : L[X]) (p : ℕ), f.natDegree ≤ p → (C f : L[X][X]) ∈ box p 0 := fun f p hf =>
    (w605979 L p 0 0 0 _ 0).2.2.2.2.2.1.2 ⟨(natDegree_C _).le, fun l => by rw [coeff_C]; split_ifs <;> simp [hf]⟩
  have pow : ∀ {p φ} (e : ℕ), φ ∈ w225583 L p p → φ ^ e ∈ w225583 L (e * p) (e * p) := fun e h => by
    induction e with
    | zero => exact (mem _ _ _).2 ⟨C 1, by simpa using w932599 1 0 (by simp), funext fun z => by simp [ev]⟩
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact mul ih h
  have fx : ∀ a b : L, (fun z : L × L => a * z.1 + b) ∈ w225583 L 1 0 := fun a b =>
    (mem _ _ _).2 ⟨C (C a * X + C b), w932599 _ _ natDegree_linear_le, funext fun z => by
      simp only [ev, evalEval_C, eval_add, eval_mul, eval_C, eval_X]⟩
  have w971534 : ∀ a b : L, (fun z : L × L => a * z.2 + b) ∈ w225583 L 0 1 := fun a b =>
    (mem _ _ _).2 ⟨swap (C (C a * X + C b)), (w605979 L 1 0 0 0 _ 0).2.2.2.1.1 (w932599 _ _ natDegree_linear_le),
      funext fun z => by
        have := (w605979 L 0 0 0 0 (C (C a * X + C b)) 0).2.2.2.2.2.2.1 z.swap
        rw [Prod.swap_swap] at this
        rw [this]
        simp only [ev, evalEval_C, eval_add, eval_mul, eval_C, eval_X, Prod.fst_swap]⟩
  obtain ⟨z, z', c, hz, hz', d, d', ex⟩ := w023185 L (L × L) (Fin (n ^ 2) × Fin (n ^ 2)) (w225583 L k k)
    (w225583 L (k - j * D) (k - j * D)) _ Z Z' (fun φ h => mono (Nat.sub_le _ _) (Nat.sub_le _ _) h)
    (w439113 L _ k g g' (by rw [← hn]; exact hg) (by rw [← hn]; exact hg')) fun φ h => by
      obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
      exact w441061 G hG
  generalize v857391 (w225583 L (k - j * D) (k - j * D)) Z = r' at ex ⊢
  refine ⟨univ.map z, fun t ht => ?_, univ.map z', fun t ht => ?_, by simp, by simp, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 ht; exact hz i
  · obtain ⟨i, -, rfl⟩ := mem_map.1 ht; exact hz' i
  generalize v857391 (w225583 L k k) Z = r at *
  set M : Matrix (Fin r) (Fin r) L := Matrix.of fun i l => (g (c l).1).eval (z i).1 * (g' (c l).2).eval (z i).2 with hM
  set M' : Matrix (Fin r) (Fin r) L := Matrix.of fun i l => (g (c l).1).eval (z' i).1 * (g' (c l).2).eval (z' i).2
    with hM'
  let b : FinitePlace L → L × L → ℝ := fun w t => w202979 D w (Λ.p w) ![α w * t.1 + β w, 1] ![α' w * t.2 + β' w, 1]
  have loc : ∀ w ∈ Λ.S, j * (∑ i, b w (z i) - ∑ i, b w (z' i) - ((r : ℝ) - r') * Λ.v153197 w) ≤
      w316019 w.1 M + w316019 w.1 M' := by
    intro w hw
    have wp : 0 < w (Λ.p w : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Λ.prime w hw).ne_zero)
    let pt : Fin r ⊕ Fin r → L × L := Sum.elim z z'
    have gen := fun a b : Fin r ⊕ Fin r → L => p2 L w _ (Λ.prime w hw) (Λ.small w hw) _ a b (by
      have := Λ.w641148 w hw
      simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    obtain ⟨c₁, h₁⟩ := gen (fun i => α w * (pt i).1 + β w) fun _ => 1
    obtain ⟨c₂, h₂⟩ := gen (fun i => α' w * (pt i).2 + β' w) fun _ => 1
    simp only [mul_one, map_one, add_assoc] at h₁ h₂
    let t₀ : L × L → L := (fun t => α w * t.1 + (β w + c₁)) * fun t => α' w * t.2 + (β' w + c₂)
    let s₀ : L × L → L := (fun t => α w * t.1 + β w) - fun t => α' w * t.2 + β' w
    obtain ⟨c₃, h₃⟩ := gen (fun i => s₀ (pt i) ^ D) fun i => Λ.p w * t₀ (pt i) ^ D
    have m₀' := mul (fx (α w) (β w + c₁)) (w971534 (α' w) (β' w + c₂))
    have m₀ : t₀ ∈ w225583 L 1 1 := m₀'
    have m₁ : s₀ ∈ w225583 L 1 1 :=
      sub_mem (mono le_rfl zero_le_one (fx (α w) (β w))) (mono zero_le_one le_rfl (w971534 (α' w) (β' w)))
    have m₂ := pow j (add_mem (pow D m₁) (Submodule.smul_mem _ (c₃ * Λ.p w) (pow D m₀)))
    have m₃ := pow j (pow D m₀)
    rw [mul_one] at m₂ m₃
    have wt : ∀ i, w (t₀ (pt i)) = max (w (α w * (pt i).1 + β w)) 1 * max (w (α' w * (pt i).2 + β' w)) 1 := fun i => by
      simp only [t₀, Pi.mul_apply, map_mul, h₁ i, h₂ i]
    have w369883 : ∀ i, 0 < w (t₀ (pt i)) := fun i => by rw [wt]; positivity
    have val : ∀ i, w.1 (((s₀ ^ D + (c₃ * Λ.p w) • t₀ ^ D) ^ j) (pt i) / ((t₀ ^ D) ^ j) (pt i)) =
        Real.exp (j * (b w (pt i) - Λ.v153197 w)) ∧ 0 ≤ b w (pt i) ∧ b w (pt i) ≤ Λ.v153197 w := by
      intro i
      have e := w042049 L w (α w * (pt i).1 + β w) (α' w * (pt i).2 + β' w) 0
      have e₁ := e.1
      rw [← wt] at e₁
      set x := v157470 w ![α w * (pt i).1 + β w, 1] ![α' w * (pt i).2 + β' w, 1] with hx
      have x0 : 0 ≤ x := by rw [e₁]; exact div_nonneg (apply_nonneg w _) (w369883 i).le
      have pos : 0 < max 1 (x ^ D / w (Λ.p w : L)) := by positivity
      have q : max 1 (x ^ D / w (Λ.p w : L)) * w (Λ.p w : L) = max (x ^ D) (w (Λ.p w : L)) := by
        rw [max_mul_of_nonneg _ _ wp.le, one_mul, div_mul_cancel₀ _ wp.ne', max_comm]
      have w553964 : b w (pt i) - Λ.v153197 w = Real.log (max (x ^ D) (w (Λ.p w : L))) := by
        rw [← q, Real.log_mul pos.ne' wp.ne', w502244.v153197, sub_neg_eq_add]; rfl
      refine ⟨?_, Real.log_nonneg (le_max_left _ _), ?_⟩
      · rw [w553964, Real.exp_nat_mul, Real.exp_log (by positivity), ← FinitePlace.coe_apply]
        simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← div_pow, map_pow, map_div₀, h₃ i, map_mul, map_pow, map_pow, ← max_div_div_right (pow_pos (w369883 i) D).le,
          mul_div_cancel_right₀ _ (pow_pos (w369883 i) D).ne', ← div_pow, e₁]
        rfl
      · have := Real.log_nonpos (by positivity) (max_le (pow_le_one₀ (n := D) x0 e.2.1) (Λ.small w hw).le)
        linarith
    have J : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have := ex w.1 _ _ (Real.exp (j * ∑ i, (b w (z i) - Λ.v153197 w)))
      (Real.exp (j * (∑ i, (b w (z' i) - Λ.v153197 w) + ((r : ℝ) - r') * Λ.v153197 w)))
      (fun φ h => ⟨mono (by omega) (by omega) (mul m₂ h), mono (by omega) (by omega) (mul m₃ h)⟩)
      (fun i => ⟨pow_ne_zero _ (pow_ne_zero _ (FinitePlace.pos_iff.1 (w369883 (.inl i)))),
        pow_ne_zero _ (pow_ne_zero _ (FinitePlace.pos_iff.1 (w369883 (.inr i))))⟩) (Real.exp_pos _)
      (fun I _ => by
        refine le_trans ?_ (prod_congr rfl fun i _ => (val (.inl i)).1).ge
        rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, ← sum_add_sum_compl I]
        refine mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (sum_nonpos fun i _ => ?_)) J
        exact sub_nonpos.2 (val (.inl i)).2.2)
      (fun I hI => by
        refine (prod_congr rfl fun i _ => (val (.inr i)).1).le.trans ?_
        rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, ← sum_add_sum_compl I, add_assoc]
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) J
        have cc : ((Iᶜ).card : ℝ) = r - r' := by
          have := card_add_card_compl I
          rw [hI, Fintype.card_fin] at this
          rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cc, sub_add_cancel]
        exact sum_nonneg fun i _ => (val (.inr i)).2.1)
    rw [Real.log_exp, Real.log_exp, w630835, if_pos (show IsNonarchimedean w.1 from w.add_le), sum_sub_distrib,
      sum_sub_distrib] at this
    linarith
  have row : ∀ t : L × L, t ∈ Z ∨ t ∈ Z' →
      logHeight (fun l => (g (c l).1).eval t.1 * (g' (c l).2).eval t.2) ≤ 4 * n * U := fun t ht => by
    have a := logHeight_mul_le (fun l => (g (c l).1).eval t.1) fun l => (g' (c l).2).eval t.2
    have a₁ := (logHeight_comp_le (fun l => (c l).1) fun a => (g a).eval t.1).trans (w510753 _ (w512847 t ht).1)
    have a₂ := (logHeight_comp_le (fun l => (c l).2) fun a => (g' a).eval t.2).trans (w308122 _ (w512847 t ht).2)
    exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring)))
  have hr : r ≤ n ^ 4 := by
    have := Fintype.card_le_of_injective c fun l l' h => by
      by_contra w713276
      exact d (Matrix.det_zero_of_column_eq w713276 fun i => by simp only [hM, Matrix.of_apply, h])
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    exact this.trans (le_of_eq (by ring))
  have w797567 : Real.log r ≤ 4 * n := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · refine (Real.log_le_log (by exact_mod_cast h) (show (r : ℝ) ≤ n ^ 4 by exact_mod_cast hr)).trans ?_
      rw [Real.log_pow]
      exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (by norm_num : (0 : ℝ) ≤ 4)
  have w612951 : (finrank ℚ L : ℝ) * (r * Real.log r) ≤ U * (r * (4 * n)) :=
    mul_le_mul hU (by gcongr) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      ((Nat.cast_nonneg _).trans hU)
  have g₁ := (w862646 L r M d).1 Λ.S
  have g₂ := (w862646 L r M' d').1 Λ.S
  have s₁ : ∑ i, logHeight (M i) ≤ ∑ _i : Fin r, 4 * n * U := sum_le_sum fun i _ => row _ (.inl (hz i))
  have s₂ : ∑ i, logHeight (M' i) ≤ ∑ _i : Fin r, 4 * n * U := sum_le_sum fun i _ => row _ (.inr (hz' i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s₁ s₂
  have tot := sum_le_sum loc
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_comm,
    sum_comm (s := Λ.S) (f := fun w i => b w (z' i))] at tot
  rw [sum_map, sum_map]
  refine le_trans tot ?_
  linarith

end w018216.v568754
