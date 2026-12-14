module
public import P.M43053
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

namespace w439130.w966260.w249689

open MvPolynomial

namespace w630761

def w182324 {σ : Type} {κ : ℕ} (a : w331980 σ κ) (s : σ) : Fin (κ + 1) :=
  ⟨a.1 s, Nat.lt_succ_of_le (by have h := Finsupp.le_degree s a.1; rw [a.2] at h; exact h)⟩

theorem w491194 (σ : Type) (κ : ℕ) :
    Function.Injective (w182324 : w331980 σ κ → σ → Fin (κ + 1)) := by
  intro a b h
  apply Subtype.ext
  ext s
  exact congrArg Fin.val (congrFun h s)

theorem w405081 (σ : Type) [Fintype σ] (κ : ℕ) : Finite (w331980 σ κ) :=
  Finite.of_injective _ (w491194 σ κ)

theorem w309020 (σ : Type) [Fintype σ] (κ : ℕ) [Fintype (w331980 σ κ)] :
    Fintype.card (w331980 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective _ (w491194 σ κ)
  simpa [Fintype.card_fun, Fintype.card_fin] using h

noncomputable def w581235 {σ : Type} {κ : ℕ} [Fintype (w331980 σ κ)] (μ : w331980 σ κ → ℤ) : MvPolynomial σ ℤ :=
  ∑ i, monomial i.1 (μ i)

theorem w729627 {σ : Type} {κ : ℕ} [Fintype (w331980 σ κ)] (μ : w331980 σ κ → ℤ)
    (i : w331980 σ κ) : (w581235 μ).coeff i.1 = μ i := by
  classical
  unfold w581235
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro e
    exact absurd (Subtype.ext e) hj
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem w395725 {σ : Type} {κ : ℕ} [Fintype (w331980 σ κ)] (μ : w331980 σ κ → ℤ)
    (a : σ →₀ ℕ) : (w581235 μ).coeff a = 0 ∨ ∃ i, (w581235 μ).coeff a = μ i := by
  classical
  by_cases h : ∃ i : w331980 σ κ, i.1 = a
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, w729627 μ i⟩
  · left
    unfold w581235
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right_iff]
    intro e
    exact absurd ⟨j, e⟩ h

theorem w023957 {σ : Type} {κ : ℕ} [Fintype (w331980 σ κ)] (μ : w331980 σ κ → ℤ) :
    (w581235 μ).IsHomogeneous κ :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial _ i.2)

theorem w035146 {σ : Type} {κ : ℕ} [Fintype (w331980 σ κ)] (μ : w331980 σ κ → ℤ) (x : σ → ℤ) :
    eval x (w581235 μ) = ∑ i, μ i * eval x (monomial i.1 1) := by
  unfold w581235
  rw [map_sum]
  simp [eval_monomial]

theorem w061710 {v : ℤ} (w573381 : 1 ≤ v) : v023688 v = Real.log v := by
  have h : (1 : ℝ) ≤ v := by exact_mod_cast w573381
  show Real.log (max 1 |(v : ℝ)|) = _
  rw [abs_of_nonneg (by linarith), max_eq_right h]

theorem w091138 {x : ℤ} {A : ℝ} (hA : 0 ≤ A) (h : |(x : ℝ)| ≤ Real.exp A) : v023688 x ≤ A := by
  show Real.log (max 1 |(x : ℝ)|) ≤ A
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hA) h

theorem w340388 {σ : Type} (x : σ → ℤ) (a : σ →₀ ℕ) (T : ℝ)
    (hx : ∀ s, v023688 (x s) ≤ T) : |((eval x (monomial a 1) : ℤ) : ℝ)| ≤ Real.exp (a.degree * T) := by
  rw [eval_monomial, one_mul, Finsupp.prod, Int.cast_prod, Finset.abs_prod]
  have hs : ∀ s, |(x s : ℝ)| ≤ Real.exp T := fun s =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x s : ℝ)|))).1 (hx s))
  calc ∏ s ∈ a.support, |((x s ^ a s : ℤ) : ℝ)| ≤ ∏ s ∈ a.support, Real.exp T ^ a s := by
        apply Finset.prod_le_prod₀ (fun s _ => abs_nonneg _)
        intro s _
        rw [Int.cast_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs s) _
    _ = Real.exp (a.degree * T) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
        rfl

def v088870 (M m : ℕ) : ℕ := (2 * m * M + 1) * (M + 1) ^ 2 + 1

def w248361 (M : ℕ) : ℕ := M.factorial + M

end w630761

open w630761 in
theorem w876487 : w630761 := by
  intro hSM σ _ κ m k hm
  have : Finite (w331980 σ κ) := w405081 σ κ
  let : Fintype (w331980 σ κ) := Fintype.ofFinite _
  let : DecidableEq (w331980 σ κ) := Classical.decEq _
  have w151861 : Fintype.card (w331980 σ κ) ≤ (κ + 1) ^ Fintype.card σ := w309020 σ κ
  generalize (κ + 1) ^ Fintype.card σ = M at w151861
  refine ⟨v088870 M m, w248361 M, ‹_›, ‹_›, ?_⟩
  intro J x v w513829 hx w573381 w087302 hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (w331980 σ κ) = N := ⟨_, rfl⟩
  rw [hN] at w151861
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast w151861
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w285666 : ((v088870 M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold v088870; push_cast; ring
  rw [w285666] at w513829
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have w646646 : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have w632629 : 0 ≤ J := by linarith
  have w368594 : (N : ℝ) < J := by linarith
  have w380577 : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have w388293 : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have w238992 : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have w400209 : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have w327966 : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact w380577
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have w896707 : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have w562137 : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact w120725
    linarith
  have w569510 : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact w120725
    linarith
  have w633376 : 0 < B := by exact_mod_cast w569510
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from w573381)
  rw [w061710 (show (1 : ℤ) ≤ v from w573381)] at w087302 ⊢
  have w019417 : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 w087302
  have w532320 : (0 : ℝ) ≤ κ * k := by positivity
  have w005861 : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg w532320 w632629
    linarith
  have w353089 : J ≤ Real.log v := by linarith
  have w823810 : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg w573381.le
  have w126757 : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, w705032⟩ : ∃ ξ : w331980 σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := w340388 x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [w705032]
    exact h
  have hind : ∀ μ : w331980 σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra w713276
    apply hH
    refine ⟨w581235 μ, ?_, w023957 μ,
      ⟨(w023957 μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact w713276 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← w729627 μ i, h0]
      simp
    · intro a
      have w639332 : |((w581235 μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases w395725 μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := w091138 (by positivity) w639332
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [w035146]
      simpa [w705032] using hsum
  have w591984 : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : w331980 σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have w354342 : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self w632629 hm1)
    have w425738 : (N : ℝ) < Real.exp J := lt_of_lt_of_le w368594 (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul w896707 hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right w354342 (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right w425738 (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := w019417
  have w986170 : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast w591984
  obtain ⟨t, w, ht, w557112, hy, hw⟩ := hSM (w331980 σ κ) ξ v.toNat B w633376 w986170 hind
  rw [hN] at hy hw
  have w036682 : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, w238992, div_le_div_iff₀ w569510 (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := w562137
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have w716559 : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', w126757] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left w036682 (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := w716559 b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 w400209).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [w705032]
  · rw [hU'] at w557112
    exact w557112
  ·
    have w874786 := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at w874786
    have w296507 : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast w874786
    apply w091138 (mul_nonneg (Nat.cast_nonneg _) w823810)
    rw [show ((w248361 M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold w248361; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have w502370 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le w151861
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this w502370
      linarith
    have w462571 : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 w151861
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := w296507
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) w462571 (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self w632629 (by linarith)
        linarith
      apply w091138 hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact w716559 b i
    ·
      apply w091138 w823810
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← w126757]
      exact_mod_cast (ht b).le
    ·
      apply w091138 w823810
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have w347995 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := w019417
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) w632629
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end w439130.w966260.w249689
