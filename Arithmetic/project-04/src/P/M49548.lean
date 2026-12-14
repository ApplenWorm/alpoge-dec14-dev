module
public import P.M84017
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065
open NumberField Module Matrix

namespace w452515

variable {F : Type} [Field F] [NumberField F]

theorem v931075 (w : FinitePlace F) {ι : Type} (s : Finset ι) (x : ι → F) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ s, w (x i) ≤ R) : w (∑ i ∈ s, x i) ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (FinitePlace.add_le w _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem w111065 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have w573381 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have w728137 := NumberField.prod_abs_eq_one hψ
  rw [hfin] at w728137
  have h := congrArg Real.log w728137
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (w573381 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (w573381 v) _).ne'

omit [NumberField F] in
theorem w266534 {Φ : Type} [Fintype Φ] (n N M : ℕ) (hΦ : Fintype.card Φ ≤ M) (v : InfinitePlace F)
    (ℓ : Matrix (Fin n) (Fin n) F) (m : Φ → Fin n → ℚ) (Λ : ℝ) (hm : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (h : ∀ k, w439130.V.w564828.v879065.w937825 (fun a => ℓ a k) (fun φ a => (m φ a : F)) fun _ γ => v γ ≤ N) :
    v ℓ.det ≤ (n.factorial : ℝ) * (((M + 1) * N : ℕ) * Real.exp Λ) ^ n := by
  have hentry : ∀ a k, v.1 (ℓ a k) ≤ ((M + 1) * N : ℕ) * Real.exp Λ := by
    intro a k
    obtain ⟨γ, hγ, hQ⟩ := h k
    have h1 : v.1 (ℓ a k) ≤ ∑ φ, v.1 (γ φ * (m φ a : F)) := by
      rw [show ℓ a k = ∑ φ, γ φ * (m φ a : F) from hγ a]
      exact v.1.sum_le _ _
    have h2 : ∀ φ, v.1 (γ φ * (m φ a : F)) ≤ N * Real.exp Λ := by
      intro φ
      rw [map_mul]
      have hr : v.1 ((m φ a : ℚ) : F) = |(m φ a : ℝ)| := by
        have := InfinitePlace.map_ratCast v (m φ a)
        rw [← Rat.norm_cast_real, Real.norm_eq_abs] at this
        exact this
      rw [hr]
      exact mul_le_mul (hQ φ) (hm φ a) (abs_nonneg _) (Nat.cast_nonneg _)
    have h3 : ∑ φ, v.1 (γ φ * (m φ a : F)) ≤ Fintype.card Φ * (N * Real.exp Λ) := by
      calc ∑ φ, v.1 (γ φ * (m φ a : F)) ≤ ∑ _φ : Φ, N * Real.exp Λ := Finset.sum_le_sum fun φ _ => h2 φ
        _ = Fintype.card Φ * (N * Real.exp Λ) := by simp
    have h4 : (Fintype.card Φ : ℝ) ≤ M + 1 := by
      have : (Fintype.card Φ : ℝ) ≤ M := by exact_mod_cast hΦ
      linarith
    have h5 : (0 : ℝ) ≤ N * Real.exp Λ := by positivity
    calc v.1 (ℓ a k) ≤ Fintype.card Φ * (N * Real.exp Λ) := h1.trans h3
      _ ≤ (M + 1) * (N * Real.exp Λ) := mul_le_mul_of_nonneg_right h4 h5
      _ = ((M + 1) * N : ℕ) * Real.exp Λ := by push_cast; ring
  calc v ℓ.det ≤ (Fintype.card (Fin n)).factorial • (((M + 1) * N : ℕ) * Real.exp Λ) ^ Fintype.card (Fin n) :=
        Matrix.det_le (abv := v.1) hentry
    _ = (n.factorial : ℝ) * (((M + 1) * N : ℕ) * Real.exp Λ) ^ n := by rw [Fintype.card_fin, nsmul_eq_mul]

theorem w564267 (rankOne : w623690) (w : FinitePlace F) (n N : ℕ) (hN : 0 < N)
    (ℓ A : Matrix (Fin n) (Fin n) F) (ρ g : Fin n → F) (R : ℝ) (hR : 1 ≤ R) (hA : ∀ a k, w (A a k) ≤ 1)
    (w566525 : ∀ a k, w (ρ a * g k) ≤ R) (w036682 : (N : F) • ℓ = A + vecMulVec ρ g) (w557112 : ℓ.det ≠ 0) :
    Real.log (w ℓ.det) ≤ Real.log R - n * Real.log (w (N : F)) := by
  have h := rankOne F w.1 n A ρ g R (fun x y => FinitePlace.add_le w x y) hR hA w566525
  rw [← w036682, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow] at h
  change w (N : F) ^ n * w ℓ.det ≤ R at h
  have w595136 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have w627839 : 0 < w (N : F) := FinitePlace.pos_iff.mpr w595136
  have w721472 : 0 < w ℓ.det := FinitePlace.pos_iff.mpr w557112
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) w721472.ne', Real.log_pow] at h2
  linarith

theorem w835115 {Φ : Type} [Fintype Φ] (rankOne : w623690) (n N : ℕ) (hN : 0 < N) (w : FinitePlace F)
    (q : Nat.Primes) (e : ℕ) (he : 0 < e) (w107972 : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ e)
    (hnorm : Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q : ℕ) ^ e)
    (hlt : ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)
    (E : Finset Nat.Primes) (w986768 : (q : ℕ) ∣ N → q ∈ E) (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0)
    (m : Φ → Fin n → ℚ) (ρ : Fin n → ℚ) (w499485 : q ∈ E → ρ = 0) (hρ : ∀ a, padicNorm q (ρ a) ≤ (q : ℕ))
    (hm : ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1)
    (ℓ : Matrix (Fin n) (Fin n) F) (u : Fin n → F) (w557112 : ℓ.det ≠ 0)
    (h : ∀ k, w937825 (fun a => ℓ a k) (fun φ a => (m φ a : F)) fun φ γ =>
      w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w (u k) = 1 → w (f φ : F) = 1 ∨ w γ < 1))
    (w236196 : ℝ) (w431385 : 0 ≤ w236196)
    (w934459 : (∃ i, w (u i) ≠ 1) → w236196 = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    (q ∈ E → Real.log (w ℓ.det) - w236196 ≤ -(n * Real.log (w (N : F)))) ∧
    (q ∉ E → Real.log (w ℓ.det) - w236196 ≤ -(n * Real.log (w (N : F))) +
      (e * Real.log (q : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))) := by
  have := Fact.mk q.2
  have w111039 : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact w.maximalIdeal.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have w762366 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((q : ℕ) : ℝ) ^ e := by exact_mod_cast hnorm
  have w094685 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hnn : ∀ x : ℚ, (0 : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) := fun x => by exact_mod_cast padicNorm.nonneg x
  have hint : ∀ z : ℤ, w ((z : ℚ) : F) ≤ 1 := fun z => by
    rw [w107972]
    exact pow_le_one₀ (hnn _) (by exact_mod_cast padicNorm.of_int z)
  have hm' : ∀ φ a, w ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F) ≤ 1 := fun φ a => by
    rw [w107972]
    exact pow_le_one₀ (hnn _) (by exact_mod_cast hm φ a)
  have w013895 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((q : ℕ) : ℝ) ^ e := fun a => by
    rw [w107972]
    exact pow_le_pow_left₀ (hnn _) (by exact_mod_cast hρ a) e
  have hunit : ∀ φ, w ((f φ : ℚ) : F) = 1 → padicValRat q (f φ) = 0 := by
    intro φ h1
    rw [w107972] at h1
    have h2 : ((padicNorm q (f φ) : ℚ) : ℝ) = 1 := (pow_eq_one_iff_of_nonneg (hnn _) he.ne').mp h1
    have h3 : padicNorm q (f φ) = 1 := by exact_mod_cast h2
    rw [padicNorm.eq_zpow_of_nonzero (hf φ)] at h3
    have h4 := (zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast q.2.one_lt.ne')).mp h3
    omega
  simp only [w937825] at h
  choose γ hγ hQ using h
  have w036682 : (N : F) • ℓ = Matrix.of (fun a k => ∑ φ, (N : F) * γ k φ *
      ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F)) + vecMulVec (fun a => ((ρ a : ℚ) : F))
      (fun k => ∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) := by
    ext a k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, smul_eq_mul, hγ k a,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    push_cast
    ring
  have hA : ∀ a k, w (Matrix.of (fun a k => ∑ φ, (N : F) * γ k φ *
      ((m φ a - padicValRat q (f φ) * ρ a : ℚ) : F)) a k) ≤ 1 := by
    intro a k
    rw [Matrix.of_apply]
    refine v931075 w _ _ zero_le_one fun φ _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (hQ k φ).1 (hm' φ a) (apply_nonneg w _) zero_le_one
      _ = 1 := one_mul 1
  have w316513 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_nonneg w111039
  constructor
  · intro w880555
    have w401770 := w499485 w880555
    have h1 := w564267 rankOne w n N hN ℓ _ _ _ 1 le_rfl hA (fun a k => by simp [w401770]) w036682 w557112
    rw [Real.log_one] at h1
    linarith
  · intro w880555
    by_cases hu : ∃ i, w (u i) ≠ 1
    · rw [w934459 hu]
      have hg : ∀ k, w (∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) ≤ 1 := fun k =>
        v931075 w _ _ zero_le_one fun φ _ => by
          rw [map_mul]
          calc _ ≤ 1 * 1 := mul_le_mul (hQ k φ).1 (hint _) (apply_nonneg w _) zero_le_one
            _ = 1 := one_mul 1
      have h1 := w564267 rankOne w n N hN ℓ _ _ _ (((q : ℕ) : ℝ) ^ e) (one_le_pow₀ w094685) hA
        (fun a k => by
          rw [map_mul]
          calc _ ≤ ((q : ℕ) : ℝ) ^ e * 1 := mul_le_mul (w013895 a) (hg k) (apply_nonneg w _) (by positivity)
            _ = _ := mul_one _) w036682 w557112
      rw [Real.log_pow] at h1
      linarith
    · push Not at hu
      have w419551 : ¬ (q : ℕ) ∣ N := fun hd => w880555 (w986768 hd)
      have w627839 : w (N : F) = 1 := by
        have h1 := w107972 (N : ℚ)
        rw [Rat.cast_natCast] at h1
        rw [h1, (padicNorm.nat_eq_one_iff N).mpr w419551]
        simp
      have hg : ∀ k, w (∑ φ, (N : F) * γ k φ * ((padicValRat q (f φ) : ℚ) : F)) ≤
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := fun k =>
        v931075 w _ _ (by positivity) fun φ _ => by
          rcases (hQ k φ).2 w627839 (hu k) with h1 | h1
          · rw [hunit φ h1]
            simp
          · rw [map_mul, map_mul, w627839, one_mul]
            calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ * 1 :=
                  mul_le_mul (hlt _ h1) (hint _) (apply_nonneg w _) (by positivity)
              _ = _ := mul_one _
      have hR : 1 ≤ ((q : ℕ) : ℝ) ^ e / (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have h1 := w564267 rankOne w n N hN ℓ _ _ _ _ hR hA
        (fun a k => by
          rw [map_mul, div_eq_mul_inv]
          exact mul_le_mul (w013895 a) (hg k) (apply_nonneg w _) (by positivity)) w036682 w557112
      rw [Real.log_div (by positivity) (by linarith), Real.log_pow] at h1
      linarith

end w452515

open w452515 Classical in
theorem w486943 : w452515 := by
  intro w683356 rankOne n N M hN
  refine ⟨Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N, ?_⟩
  intro F B Φ _ _ _ _ j u ℓ c f m E Λ hΦ hc w177479 hf w530810 w937357 w354342 a b
  obtain ⟨w558785, w784294, hw, hD⟩ := w683356 F
  obtain ⟨w107818, w216390⟩ := w937357
  simp only [w011663] at w354342
  have w557112 : ∀ β, (ℓ β).det = c * j β := fun β => ((w177479 β).2.2).symm
  have w090100 : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [w557112]
    exact mul_ne_zero hc (w177479 β).1
  have w595136 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport w595136)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (w177479 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((w177479 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold w439130.V.w449595
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra w945463
    obtain ⟨_, _, hj⟩ := hout w w945463
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := w266534 n N M hΦ v (ℓ (a v)) m Λ w107818 fun k => (w354342 (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (w090100 _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have w573381 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [w557112, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (w177479 _).1).ne']
      ring
    rw [w573381]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨w022898, w107972, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, w499485, hρ, hm⟩ := w216390 (w558785 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [w557112, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (w177479 _).1).ne']
      ring
    have w226332 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu w880555 w880555
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) _ w226332 fun _ => rfl
      linarith [key.1 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) _ w226332 fun _ => rfl
      linarith [key.2 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 w880555]
    · have key := w835115 rankOne n N hN w (w558785 w) (w784294 w) w022898 w107972 hnorm hlt E (w530810 _) f hf m ρ w499485 hρ hm
        (ℓ (b w)) (u (b w)) (w090100 _) (fun k => (w354342 (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 w880555]
  · set S := hfin.toFinset
    have hpc := w111065 c hc S fun w hw => (hout w hw).1
    have w237598 := w111065 (N : F) w595136 S fun w hw => (hout w hw).2.1
    have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at w237598
    rw [← Finset.sum_mul, w098827] at w237598
    have hD' := hD (S.filter fun w => w558785 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if w558785 w ∉ E then w784294 w * Real.log (w558785 w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end w439130.V.w564828.v879065
