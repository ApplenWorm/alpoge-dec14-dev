import P.M30141
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem w439727 (v : FinitePlace K) : 1 < w131120 v := by
  unfold w131120
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem w856427 (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = w131120 v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [w131120]

private theorem w479527 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem w557189 (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * w131120 v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := w439727 v
  have w595136 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := w856427 v w595136
  rw [hk] at hlt ⊢
  have w532320 : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc w131120 v ^ k * w131120 v = w131120 v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem w182298 {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem w059262 (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ w369295 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem w064764 (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ w467041 w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem w366339 (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ w369295 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem w333024 (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, w369295 v (Fin.cons 1 l : Fin (n + 1) → K) = w131120 v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : w369295 v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := w059262 v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := w856427 v hyi
  have hN := w439727 v
  have w532320 : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg w532320]

private theorem w397743 (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v w573381 => ?_
    simp [hx] at w573381
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v w573381 => ne_of_gt w573381

private theorem w778337 (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, w369295 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => w333024 v l
  have w704948 : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => w397743 (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ w131120 v ^ e v := by
    intro v j
    rw [← he v]
    have h := w366339 v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => w369295 v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ w704948.toFinset := by
    intro v w573381
    rw [Function.mem_mulSupport] at w573381
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < w369295 v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (w059262 v l) (Ne.symm w573381)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ w704948.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply w182298
    intro v
    rw [map_mul]
    by_cases w573381 : v ∈ w704948.toFinset
    · rw [← Finset.mul_prod_erase _ _ w573381, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := w557189 v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have w220781 := w479527 v
        (∏ u ∈ w704948.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := w439727 v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ w704948.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * w131120 v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left w220781 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * w131120 v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact w573381 ((Set.Finite.mem_toFinset w704948).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (w479527 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, w131120]

private theorem w726645 (w : InfinitePlace K) (l : Fin n → K) :
    w467041 w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, w467041 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, w467041 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (w064764 u l)
  have h0 := w064764 w l
  calc w467041 w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ w467041 w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem w557611 (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, w467041 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (w064764 u l)

private theorem w217816 (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, w467041 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (w726645 (InfinitePlace.mk φ) l)

theorem w182257 : w159629 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 w264033 w780938 using fun r => w778337 (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        w467041 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + w224273 L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + w224273 L)) := by
    intro r
    have hQ := w557611 (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : w126728 (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        w467041 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [w780938 r, w126728, mul_comm]
    have hpos : 0 < w126728 (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have w579870 : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have w463900 : Real.log (w126728 (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * w819823 (L r) := by
      rw [w819823, v818239, hd]; field_simp
    have hh : w819823 (L r) ≤ w224273 L := le_ciSup (f := fun r => w819823 (L r))
      (Set.finite_range _).bddAbove r
    have hle : w126728 (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + w224273 L)) := by
      rw [← Real.exp_log hpos, w463900]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨w264033 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + w224273 L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (w217816 (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + w224273 L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end w403962.w560503
