import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593.w885176

open w439130.w705092.Order w439130.w705092.v256363 w439130.w705092.w823593 Complex

open Classical in
private def w541234 {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma w508111 {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    w541234 c a ≤ w541234 c b := by
  classical
  unfold w541234
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma w118490 {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    w541234 c (c k) < w541234 c b := by
  classical
  unfold w541234
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c k, Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩, ?_⟩
    intro hk
    obtain ⟨k', hk', he⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [he] at hk'
    exact lt_irrefl _ hk'
  · apply Finset.image_subset_image
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' h

private lemma w435006 (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma w461855 {d : ℕ} (R : v352400 d) (b : v114827 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem w505760 (hB : w594537) {d : ℕ} (R : v352400 d) (x : ℝ → v114827 d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.v895175 d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (w272242 : ∀ θ : ℝ, v730958 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : w750543 R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ w670651 col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : v730958 (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [w272242 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have w000881 : (v730958 (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at w000881
    obtain ⟨i, -, hi⟩ := w000881
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have w460497 : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have w541309 : Function.Bijective σ := Finite.injective_iff_bijective.mp w460497
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have w434559 : ∀ p q, w541234 c (c (σ p)) = w541234 c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra w713276
    rcases hstrict _ _ w713276 with hl | hl
    · exact (w118490 c _ hl).ne h
    · exact (w118490 c _ hl).ne' h
  have hmono : Monotone fun p => w541234 c (c (σ p)) := by
    intro p q hpq
    apply w508111
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have w713276 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have w593853 := w461855 R (x 0) hpq
    rw [← hσ p, ← hσ q] at w593853
    have bp := w435006 (z (σ p)) (c (σ p))
    have w810407 := w435006 (z (σ q)) (c (σ q))
    rcases hsep _ _ w713276 with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have w296441 : ∀ p q, w541234 c (c (σ p)) < w541234 c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have w713276 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ w713276 with h | h
    · exact h
    · exfalso
      have w795422 : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (w118490 c _ w795422) (not_lt.mpr hpq.le)
  have w728137 : ∀ θ : ℝ, v730958 (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [w272242 θ]
    exact (Fintype.prod_bijective σ w541309 _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => w541234 c (c (σ p)), hmono,
    hB d R x (fun p => w541234 c (c (σ p))) (fun p => c (σ p)) m g hx hmono w434559 w296441 w728137 hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨w434559 p q, fun h => by simp only [h]⟩

end w439130.w705092.w823593.w885176
