module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428
namespace w679758
open MvPolynomial
open scoped Polynomial

theorem w125073 (p : ℚ[X]) : ∃ L : ℤ, 0 < L ∧ ∀ x y : ℤ, ∃ k : ℤ,
    (L : ℚ) * (p.eval (x : ℚ) - p.eval (y : ℚ)) = ((x : ℚ) - y) * k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L₁, h₁, hp⟩ := hp
    obtain ⟨L₂, h₂, hq⟩ := hq
    refine ⟨L₁ * L₂, mul_pos h₁ h₂, fun x y => ?_⟩
    obtain ⟨k₁, hk₁⟩ := hp x y
    obtain ⟨k₂, hk₂⟩ := hq x y
    refine ⟨L₂ * k₁ + L₁ * k₂, ?_⟩
    simp only [Polynomial.eval_add]
    push_cast
    linear_combination (L₂ : ℚ) * hk₁ + (L₁ : ℚ) * hk₂
  | monomial n r =>
    refine ⟨r.den, by exact_mod_cast r.den_pos, fun x y => ?_⟩
    obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow x y n
    refine ⟨r.num * j, ?_⟩
    have hj' : (x : ℚ) ^ n - (y : ℚ) ^ n = ((x : ℚ) - y) * j := by exact_mod_cast hj
    have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
    simp only [Polynomial.eval_monomial]
    push_cast
    linear_combination (r.num : ℚ) * hj' + ((x : ℚ) ^ n - (y : ℚ) ^ n) * hr

theorem w906129 {a : ℚ[X]} (ha : a ≠ 0) :
    ∃ R : ℚ, ∀ x y : ℚ, R ≤ x → R ≤ y → 0 < a.eval x * a.eval y := by
  rcases le_or_gt a.degree 0 with hd | hd
  · have hC := Polynomial.eq_C_of_degree_le_zero hd
    have hr : a.coeff 0 ≠ 0 := by
      intro h
      exact ha (by rw [hC, h, map_zero])
    refine ⟨0, fun x y _ _ => ?_⟩
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
    exact mul_self_pos.2 hr
  · rcases le_or_gt 0 a.leadingCoeff with hl | hl
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atTop_of_leadingCoeff_nonneg hd hl).eventually_gt_atTop 0)
      exact ⟨R, fun x y hx hy => mul_pos (hR x hx) (hR y hy)⟩
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atBot_of_leadingCoeff_nonpos hd hl.le).eventually_lt_atBot 0)
      exact ⟨R, fun x y hx hy => mul_pos_of_neg_of_neg (hR x hx) (hR y hy)⟩

theorem w453811 {r : ℚ} (hr : r ≠ 0) : ∃ D m : ℤ, 0 < D ∧ (D : ℚ) = r * m := by
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hq : r * r.den = r.num := Rat.mul_den_eq_num r
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-r.num, -(r.den : ℤ), by omega, ?_⟩
    push_cast
    linear_combination hq
  · exact ⟨r.num, r.den, h, by push_cast; linear_combination -hq⟩

theorem w328826 {κ : ℚ} (hκ : κ ≠ 0) (e b : ℚ) : ∃ T : ℤ, κ * T + e < b := by
  obtain ⟨n, hn⟩ := exists_int_gt ((|e| + |b|) / |κ|)
  have hk : 0 < |κ| := abs_pos.2 hκ
  have hn' : |e| + |b| < n * |κ| := (div_lt_iff₀ hk).1 hn
  have he := le_abs_self e
  have hb := neg_abs_le b
  rcases lt_or_gt_of_ne hκ with h | h
  · rw [abs_of_neg h] at hn'
    exact ⟨n, by linarith⟩
  · rw [abs_of_pos h] at hn'
    exact ⟨-n, by push_cast; linarith⟩

theorem w390231 {M : ℤ} (hM : 0 < M) (q : ℚ) : ∃ n : ℤ, 0 < n ∧ q < (M : ℚ) * n := by
  obtain ⟨n, hn⟩ := exists_int_gt |q|
  have h0 : (0 : ℚ) < n := lt_of_le_of_lt (abs_nonneg q) hn
  have h1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  refine ⟨n, by exact_mod_cast h0, ?_⟩
  nlinarith [le_abs_self q]


theorem w653117 (a g : ℚ[X]) {M : ℤ} (hM : 0 < M) (c₀ : ℚ) (P : ℚ → ℚ → Prop)
    (hP : ∀ c, c₀ < c → ∃ t₀, ∀ t, t₀ < t → P t c) :
    ∃ T X T' X' : ℤ, (T, X) ≠ (T', X') ∧ P ((M : ℚ) * T) ((M : ℚ) * X) ∧
      P ((M : ℚ) * T') ((M : ℚ) * X') ∧
      (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) =
        (M : ℚ) * T' * a.eval ((M : ℚ) * X') + g.eval ((M : ℚ) * X') := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases ha : a = 0
  · obtain ⟨X, -, hX⟩ := w390231 hM c₀
    obtain ⟨t₀, ht⟩ := hP _ hX
    obtain ⟨T, -, hT⟩ := w390231 hM t₀
    refine ⟨T, X, T + 1, X, by simp, ht _ hT, ht _ (by push_cast; nlinarith), by simp [ha]⟩
  obtain ⟨R, hR⟩ := w906129 ha
  obtain ⟨w829584, w364312, hda⟩ := w125073 a
  obtain ⟨w435135, w859586, w375690⟩ := w125073 g
  obtain ⟨X, -, hX⟩ := w390231 hM (max c₀ R)
  have w327966 : c₀ < (M : ℚ) * X := lt_of_le_of_lt (le_max_left _ _) hX
  have hXR : R ≤ (M : ℚ) * X := (le_max_right _ _).trans hX.le
  have hac : a.eval ((M : ℚ) * X) ≠ 0 := (mul_self_pos.1 (hR _ _ hXR hXR))
  obtain ⟨D₀, m, w341762, w866059⟩ := w453811 hac
  set X' : ℤ := X + w829584 * w435135 * D₀ with hX'
  have hpos : 0 < w829584 * w435135 * D₀ := by positivity
  have w131332 : (0 : ℚ) < (w829584 : ℚ) * w435135 * D₀ := by exact_mod_cast hpos
  have w477127 : (M : ℚ) * X ≤ (M : ℚ) * X' := by
    rw [hX']; push_cast; nlinarith
  obtain ⟨k, hk⟩ := hda (M * X') (M * X)
  obtain ⟨k', hk'⟩ := w375690 (M * X') (M * X)
  push_cast [hX'] at hk hk'
  have w607605 : (w829584 : ℚ) ≠ 0 := by exact_mod_cast w364312.ne'
  have w823045 : (w435135 : ℚ) ≠ 0 := by exact_mod_cast w859586.ne'
  set ρ : ℤ := 1 + M * w435135 * m * k with hρ
  have ha' : a.eval ((M : ℚ) * X') = a.eval ((M : ℚ) * X) * ρ := by
    apply mul_left_cancel₀ w607605
    rw [hρ, hX']; push_cast
    linear_combination hk + ((M : ℚ) * w829584 * w435135 * k) * w866059
  have hg' : g.eval ((M : ℚ) * X') =
      g.eval ((M : ℚ) * X) + M * w829584 * a.eval ((M : ℚ) * X) * m * k' := by
    apply mul_left_cancel₀ w823045
    rw [hX']; push_cast
    linear_combination hk' + ((M : ℚ) * w829584 * w435135 * k') * w866059
  have w083854 : 0 < ρ := by
    have h := hR _ _ hXR (hXR.trans w477127)
    rw [ha'] at h
    have h2 : (0 : ℚ) < (ρ : ℚ) := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [mul_self_pos.2 hac]
    exact_mod_cast h2
  obtain ⟨t₀, ht⟩ := hP _ w327966
  obtain ⟨t₀', ht'⟩ := hP _ (lt_of_lt_of_le w327966 w477127)
  obtain ⟨n₁, hn₁, h₁⟩ := w390231 hM t₀'
  obtain ⟨n₂, hn₂, h₂⟩ := w390231 hM t₀
  set s : ℤ := w829584 * m * k' with hs
  set T' : ℤ := n₁ + n₂ + |s| with hT'
  have w825809 : n₁ ≤ T' := by have := abs_nonneg s; omega
  have w536135 : n₂ ≤ T' * ρ + s := by
    have h1 : T' ≤ T' * ρ := by nlinarith [abs_nonneg s]
    have h2 := neg_abs_le s
    omega
  refine ⟨T' * ρ + s, X, T', X', ?_, ht _ ?_, ht' _ ?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · have : (n₂ : ℚ) ≤ ((T' * ρ + s : ℤ) : ℚ) := by exact_mod_cast w536135
    nlinarith
  · have : (n₁ : ℚ) ≤ (T' : ℚ) := by exact_mod_cast w825809
    nlinarith
  · rw [ha', hg', hs]
    push_cast
    ring

theorem w792426 (x : Fin 2 → ℚ) (i : Fin 2) (p : ℚ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (X i : w260135) p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp [Polynomial.aeval_monomial]

theorem w411419 {F : w260135} (hF : F.degreeOf 0 ≤ 1) :
    ∃ a g : ℚ[X], ∀ t c : ℚ, ev F (t, c) = t * a.eval c + g.eval c := by
  classical
  refine ⟨∑ m ∈ F.support.filter (fun m => m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    ∑ m ∈ F.support.filter (fun m => ¬ m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    fun t c => ?_⟩
  simp only [ev, MvPolynomial.eval_eq', Fin.prod_univ_two, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 0 = 1)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.1 hm).2]
    simp
    ring
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := MvPolynomial.monomial_le_degreeOf 0 (Finset.mem_filter.1 hm).1
    have h2 := (Finset.mem_filter.1 hm).2
    have h3 : m 0 = 0 := by omega
    rw [h3]
    simp

theorem v922057 (hT : v652689) {σ : w260135 ≃ₐ[ℚ] w260135} (h0 : w284285 σ 0 = 0) (f : w260135) :
    ∃ M : ℤ, 0 < M ∧ ∃ W : ℤ → ℤ → ℤ × ℤ,
      (∀ T X T' X', W T X = W T' X' → T = T' ∧ X = X') ∧ ∀ T X : ℤ,
      w284285 σ ((M : ℚ) * T, (M : ℚ) * X) = (((W T X).1 : ℚ), ((W T X).2 : ℚ)) ∧
      val f (W T X) = ev (σ f) ((M : ℚ) * T, (M : ℚ) * X) := by
  obtain ⟨w000881, hbij, w119982, -⟩ := hT σ f ∅ h0
  obtain ⟨M, hM, hM'⟩ := w119982 1 one_pos
  have hw : ∀ T X : ℤ, ∃ w : ℤ × ℤ,
      w284285 σ ((M : ℚ) * T, (M : ℚ) * X) = ((w.1 : ℚ), (w.2 : ℚ)) := by
    intro T X
    obtain ⟨w, -, -, hw⟩ := hM' (M * T, M * X) (dvd_mul_right _ _) (dvd_mul_right _ _)
    push_cast at hw
    exact ⟨w, hw⟩
  choose W hW using hw
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨M, hM, W, fun T X T' X' h => ?_, fun T X => ⟨hW T X, ?_⟩⟩
  · have h2 := hbij.1 ((hW T X).trans
      ((congrArg (fun w : ℤ × ℤ => ((w.1 : ℚ), (w.2 : ℚ))) h).trans (hW T' X').symm))
    simp only [Prod.mk.injEq, mul_right_inj' hMq, Int.cast_inj] at h2
    exact h2
  · rw [w000881, hW]
    rfl

theorem w794192 (hT : v652689) : w869498 := by
  rintro f S ⟨σ, c₀, h0, w795580, hS⟩ hinj
  obtain ⟨M, hM, W, w603770, hW⟩ := v922057 hT h0 f
  obtain ⟨a, g, w535100⟩ := w411419 w795580
  obtain ⟨T, X, T', X', w713276, h1, h2, heq⟩ :=
    w653117 a g hM c₀ (fun t c => w284285 σ (t, c) ∈ S) hS
  apply w713276
  have h := w603770 _ _ _ _ (hinj (x₁ := W T X) (x₂ := W T' X') (by
      change _ ∈ S
      rw [← (hW T X).1]
      exact h1) (by
      change _ ∈ S
      rw [← (hW T' X').1]
      exact h2) (by
      rw [(hW T X).2, (hW T' X').2, w535100, w535100]
      exact heq))
  rw [h.1, h.2]

theorem w295814 (hT : v652689) : w448136 := by
  rintro f S ⟨σ, c₀, h0, w795580, -⟩ ⟨b, hb⟩
  obtain ⟨M, hM, W, -, hW⟩ := v922057 hT h0 f
  obtain ⟨a, g, w535100⟩ := w411419 w795580
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have w162088 : ∀ T X : ℤ, b ≤ (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) := by
    intro T X
    rw [← w535100, ← (hW T X).2]
    exact hb ⟨_, rfl⟩
  have ha : a = 0 := by
    by_contra ha
    have hX : ∃ X : ℤ, a.eval ((M : ℚ) * X) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply ha
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun X : ℤ => (M : ℚ) * X) ?_ h
      intro X Y hXY
      simpa [hMq.ne'] using hXY
    obtain ⟨X, hX⟩ := hX
    obtain ⟨T, hT'⟩ := w328826 (mul_ne_zero hMq.ne' hX) (g.eval ((M : ℚ) * X)) b
    have := w162088 T X
    linarith
  have w936621 : σ f = Polynomial.aeval (X 1 : w260135) g := by
    apply MvPolynomial.funext
    intro x
    have hx : (![x 0, x 1] : Fin 2 → ℚ) = x := by
      ext i
      fin_cases i <;> rfl
    rw [w792426]
    have := w535100 (x 0) (x 1)
    simp only [ev, hx, ha, Polynomial.eval_zero, mul_zero, zero_add] at this
    exact this
  have hf : f = Polynomial.aeval (σ.symm (X 1)) g := by
    rw [Polynomial.aeval_algHom_apply, ← w936621, AlgEquiv.symm_apply_apply]
  rcases le_or_gt 2 g.natDegree with hd | hd
  · exact Or.inl ⟨g, σ.symm (X 1), hd, hf⟩
  have hg := Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hd)
  have h1 : g.coeff 1 = 0 := by
    by_contra h1
    obtain ⟨X, hX⟩ := w328826 (mul_ne_zero h1 hMq.ne') (g.coeff 0) b
    have := w162088 0 X
    rw [hg] at this
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this
    linarith
  rw [h1, map_zero, zero_mul, zero_add] at hg
  refine Or.inr ⟨0, 0, -1, 0, g.coeff 0, fun h => ?_, ?_⟩
  · have := h.nonneg
    norm_num at this
  · rw [hf, hg, Polynomial.aeval_C]
    simp [MvPolynomial.algebraMap_eq]

theorem w672384 (hT : v652689) : w896656 := by
  rintro f ⟨σ, c, b, g, h0, hσ⟩ hinj
  obtain ⟨M, hM, W, w603770, hW⟩ := v922057 hT h0 f
  have w107972 : ∀ T X : ℤ, val f (W T X) =
      c * ((M : ℚ) * X) ^ 2 + b * ((M : ℚ) * X) + g.eval ((M : ℚ) * T) := by
    intro T X
    rw [(hW T X).2, hσ]
    simp [ev, w792426]
  by_cases hb : b = 0
  · have h := (w603770 0 1 0 (-1) (hinj (by rw [w107972, w107972, hb]; ring))).2
    norm_num at h
  obtain ⟨L, hL, hd⟩ := w125073 g
  obtain ⟨D₀, m, w341762, w866059⟩ := w453811 (mul_ne_zero two_ne_zero hb)
  obtain ⟨k, hk⟩ := hd (M * (L * D₀)) 0
  have w549564 : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast at hk
  have hg : g.eval ((M : ℚ) * (L * D₀)) = g.eval 0 + 2 * b * M * m * k := by
    apply mul_left_cancel₀ w549564
    linear_combination hk + ((M : ℚ) * L * k) * w866059
  have h := (w603770 (L * D₀) (-(m * k)) 0 (m * k) (hinj (by
    rw [w107972, w107972]
    push_cast
    rw [hg, mul_zero]
    ring))).1
  have : 0 < L * D₀ := by positivity
  omega

end w679758

theorem w919885 : w517788 := fun hT =>
  ⟨w679758.w794192 hT, w679758.w295814 hT, w679758.w672384 hT⟩
end w439130.v648205.w626428
