module
public import P.M11679
public import P.M45196
public import P.M45908
public import P.M31468
public import P.M50559

@[expose] public section

namespace w000636

open w351061 w387988 Polynomial

def w347580 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem w316238 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    w347580 c d k ≤ w347580 c' d k := by
  unfold w347580
  gcongr with j
  exact h j

private theorem w696124 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem w745622 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (w347580 c) := by
  have w724196 : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have w424931 : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) w424931
  show Computable fun p : ℕ × ℕ => w347580 c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) w724196.to_comp).of_eq fun p => ?_
  simp only [w347580, w696124]

section Proof

open NumberField IsDedekindDomain Module w387988.w836867

private theorem w570238 (c : ℕ → ℕ) (d k : ℕ) :
    (w347580 c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * w352827 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [w347580, w352827]
  push_cast
  ring

theorem w440538 {c : ℕ → ℕ} (hc : w545453 c) :
    w448579 (w347580 c) := by
  classical
  intro d k hk F _ _ hd f hfm w715245 hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := w155489 f with w736681
  set Q := 1 + H + Real.log |(discr F : ℝ)| + w698540 S with w880091
  set w464709 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with w923972
  set K : ℝ := 10 + 5 * w352827 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have w152520 : 0 ≤ H := Finset.sum_nonneg fun i _ => w552000 _
  have w647932 := w441119 F
  have w732630 := w875128 S
  have w146387 : 1 ≤ Q := by linarith
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have w914342 : 0 ≤ w464709 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have w102971 : 0 ≤ w352827 d k := by
    simp only [w352827]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [w570238]
  change ht x ≤ (1 + w464709) * K * Q
  have w106632 : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      w887298 (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + w464709) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, w244574, w854560⟩ :=
    w585200 w887091 hfm (by omega) w146387 (by linarith) w106632
  rw [hd, w715245] at w244574 w854560
  set p := f.map (algebraMap F L) with w218842
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have w527694 : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := w802934 w527694 hp hr₁
  have hi₂ := w802934 w527694 hp hr₂
  have hi₃ := w802934 w527694 hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have w730789 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (w730789 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (w730789 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (w730789 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have w372025 : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (w887298 hfm (w372025 he)).trans w106632
  have w197245 : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (w372025 he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with w930953
  have w522544 : δ ≠ 0 := by
    simp only [w930953, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨w197245 hr₁, w197245 hr₂⟩, w197245 hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := w222682 L S ∪ w241348 δ with w954161
  have w903400 : ∀ v ∉ T, v.valuation L δ = 1 := fun v w573381 => by
    by_contra w713276
    exact w573381 (Finset.mem_union_right _ ((w172054 w522544).2 w713276))
  set X₀ := algebraMap F L x
  have w029736 : w894528 T X₀ :=
    w253272 (w894528.v790204 hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [w218842, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := w328069 hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ w029736 w903400 hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with w799076
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [w799076] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, w630299⟩ := w351903 L T 2 P (by norm_num) hP0 hPow
  have w790002 : w894528 T P := fun v w573381 => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (w029736 v w573381) (w398225 v he))
    rw [w799076, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have w492727 : w894528 T (a * β) := by
    refine w894528.v587328 (n := 2) two_pos fun v w573381 => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (w398225 v haI) (w790002 v w573381)
  have w117693 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ w029736
    w492727 (by rw [← w799076, hPa]; ring)
  rw [w428660] at w117693
  have w151823 : ht a ≤ w698540 T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := w630299
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w954919 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := w378609 w715245 (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right w532320 w146387
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) w146387
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, w106632]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [w727055 a b, hte ha, hte hb, w667311, w146387]
  have w797538 : ht δ ≤ K₁ * Q := by
    have m₁ := w748277 (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := w748277 (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := w748277 (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := w748277 ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have w825593 := w748277 (e₁ - e₂) (e₁ - e₃)
    have d₁ := w954919 hr₁
    have d₂ := w954919 hr₂
    have d₃ := w954919 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have w325305 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, w825593, d₁, d₂, d₃, s₁, s₂, s₃, w325305]
  have w789912 : w698540 T ≤ w698540 S + 2 * ht δ :=
    (w079263 _ _).trans
      (add_le_add (w436699 S) (w790976 δ))
  have w039650 := w441119 L
  have w404670 := w875128 T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + w698540 T := by
    linarith [w552000 a, w552000 e₁, w552000 e₂, w552000 e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + w698540 T ≤
      K * Q := by
    have w552198 : K * Q = 10 * Q + 5 * (w352827 d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, w151823, w854560, w789912, w797538, w880091, w152520, w647932, w146387, w552198]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ w464709 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        w698540 T) := w117693
    _ ≤ w464709 * (K * Q) := mul_le_mul hc' hB hB0 w914342
    _ ≤ (1 + w464709) * K * Q := by
      have : (1 + w464709) * K * Q = w464709 * (K * Q) + K * Q := by ring
      have w789317 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end w000636
