module
public import P.M00268
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module IsDedekindDomain

section w075803

variable {K : Type} [Field K] [NumberField K]

private lemma w832920 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma w160270 (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using w832920 (K := K) c.natAbs

private lemma w668554 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma w191579 (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := w160270 (K := K) c.num
  have h2 := w160270 (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact w668554 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact w668554 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma w240756 (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact w191579 _

private lemma w185764 {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact w160270 _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma w296531 {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end w075803

section Primes

private lemma w819092 {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        w668554 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma w311135 {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma w434228 {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [w311135 (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def w826438 (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma w376131 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma w912608 (β : K) :
    ∑ q ∈ w826438 β, Real.log q ≤ logHeight₁ β := by
  have h0 := w376131 β
  refine (w819092 h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma w805638 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma w773914 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (w805638 w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma w907232 (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (w569101 : q ∉ w826438 β) :
    w.valuation K β ≤ 1 := by
  refine w773914 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => w569101 (Nat.mem_primeFactors.2 ⟨hq, h, w376131 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma w110987 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (w569101 : q ∉ w826438 β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine w773914 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => w569101 (Nat.mem_primeFactors.2 ⟨hq, h, w376131 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma w815082 (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma w266037 {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B w708367 : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ w708367) (hB : 0 ≤ B) (hBc : 0 ≤ w708367) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (w708367 + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w463900 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (w240756 p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have w220495 : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (w708367 + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ w708367 + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := w832920 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have w425588 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) w579870
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum w220495
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (w708367 + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (w708367 + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (w708367 + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma w447173 {w d T P C' w553964 : ℝ} (hw : 0 ≤ w) (w721472 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ w553964) :
    w * w553964 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + w553964) + d * (w * (P * T))) ≤
      w * ((w553964 + (d + 1) * (2 * (C' * (d * P + 1) + w553964) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans w721472
  have w790002 : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * w553964 ≤ w * (w553964 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right w721472 w790002
    linarith
  have w694113 : 2 * w * (C' * (w * (P * T) + 1) + w553964) ≤ 2 * w * (C' * ((d * P + 1) * T) + w553964 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have w033666 := mul_le_mul_of_nonneg_left (add_le_add_left w694113 (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have w574061 : w * (w553964 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      w553964 * T)) = w * ((w553964 + (d + 1) * (2 * (C' * (d * P + 1) + w553964) + d * P)) * T) := by ring
  have w727708 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + w553964) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + w553964)) := by ring
  linarith

private lemma w132333 {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma w473512 {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (w074880 : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' w074880) hN
  have t2 := mul_le_mul_of_nonneg_right hw w074880
  linarith

end Bounds

private def w281943 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def w428821 (N : ℕ) : ℕ := w281943 N * (1 + N + N * N)

private def w283322 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def w484380 (c N : ℕ) : ℕ := N + w428821 N + w283322 c N

private def w145120 (c N : ℕ) : ℕ := N + N * w484380 c N * (3 * N + 6)

private lemma w116791 : Primrec fun x : ℕ × ℕ => w145120 x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => w281943 x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => w283322 x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => w484380 x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma w743441 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => w145120 (G N) N :=
  w116791.to_comp.comp (Computable.pair hG Computable.id)

private lemma w828408 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (h : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ N := fun m hm i =>
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (N + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun m i => (⟨min (m i) N, by omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_
        intro m hm m' hm' heq
        ext i
        have h1 := hle m (Finset.mem_coe.1 hm) i
        have h2 := hle m' (Finset.mem_coe.1 hm') i
        have h3 := congrArg Fin.val (congrFun heq i)
        simp only at h3
        omega
    _ = (N + 1) ^ Fintype.card σ := by simp

private lemma w003402 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (w795580 : P.totalDegree ≤ N) (w734129 : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (w428821 N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ w281943 N := by
    exact_mod_cast (w828408 P w795580).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact w734129 m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans w795580
  have w977972 := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ w281943 N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ w281943 N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (w428821 N : ℝ) = w281943 N * (1 + N + N * N) := by
    simp only [w428821]; push_cast; ring
  rw [hF]
  nlinarith

theorem w450176 : w025252 := by
  rintro ⟨G, w568790, w618489⟩
  refine ⟨fun N => w145120 (G N) N, w743441 w568790, ?_⟩
  intro 𝒞 N g d w227138 C₀ a₀ α hsize w469849 w490760 hKN w170541
  obtain ⟨-, -, -, -, -, -, w467238, w101105, w287564, -, -, -, w556780, -, -⟩ := hsize
  have w742565 := w618489 N d w490760
  set P : ℝ := (N : ℝ) with w799076
  set C' : ℝ := (G N : ℝ) with w886672
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have w334987 : (C₀ : ℝ) ≤ P := by rw [w799076]; exact_mod_cast w170541
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w161618 : (d : ℝ) ≤ N := by exact_mod_cast w490760
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [w579870])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set w667938 : ℝ := (w428821 N : ℝ) with w604542
  have w279624 : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ w667938 := fun f =>
    w003402 (𝒞.W f) (by rw [Fintype.card_sum]; omega) (w556780 f).1 (w556780 f).2
  set w751243 : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with w335524
  have w259402 : w751243 ≤ w283322 (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [w579870])).trans (by linarith only [w161618])
    simp only [w335524, w799076, w886672, w283322]
    push_cast
    gcongr
  set A : ℝ := (w484380 (G N) N : ℝ) with w948971
  have w153650 : A = P + w667938 + (w283322 (G N) N : ℝ) := by
    simp only [w948971, w484380, w799076, w604542]; push_cast; ring
  have w456188 : 0 ≤ w667938 := Nat.cast_nonneg _
  have w985211 : (0 : ℝ) ≤ w283322 (G N) N := Nat.cast_nonneg _
  have w239323 : P ≤ A := by rw [w153650]; linarith only [w456188, w985211]
  have w318965 : w667938 ≤ A := by rw [w153650]; linarith only [hP, w985211]
  have w971949 : w751243 ≤ A := by rw [w153650]; linarith only [hP, w456188, w259402]
  have hA : 0 ≤ A := hP.trans w239323
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (w145120 (G N) N : ℝ) := by
    have e : (w145120 (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [w145120, w799076, w948971]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right w161618 hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n w926297 hvalid hbdd w266023 w125360 hx hG hn w555781
  beta_reduce
  classical
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize w954161 : w256841 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [w513829, w954161]
  have w404670 : 0 ≤ T := by linarith only [hT]
  have w074880 : 0 ≤ A * T := mul_nonneg hA w404670
  have w790002 : 0 ≤ P * T := mul_nonneg hP w404670
  have w185534 : finrank ℚ L' ≤ d := w926297.1
  have w188908 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have w721472 : finrank ℚ L ≤ d := w188908.trans w185534
  have w108284 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast w185534
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast w721472
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have w095606 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right w334987 w404670
  have w384012 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w239323 w404670) hw'
  have hxH : ∀ v, logHeight₁ (D.v779970 t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    w296531 ((hx v).trans w095606)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := w296531 (hG.trans w095606)
  have w960040 : logHeight₁ D.w456816 ≤ finrank ℚ L * (P * T) :=
    w296531 (w125360.trans w095606)
  have w676292 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.v779970 t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (w185764 (𝒞.W f) (D.v779970 t y) _ hxH).trans
      (w132333 hw' (hK1 f) hT ((w279624 f).trans w318965))
  have w639332 : ∀ k, logHeight₁ ((minpoly ℚ D.w456816).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (w742565 L w721472 D.w456816 hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [w960040]) hC')
  have w450624 : logHeight₁ (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816))) ≤
      finrank ℚ L * (A * T) := by
    have h := (w266037 w721472 w960040 w639332 (mul_nonneg hw w790002)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw w790002) zero_le_one))).trans
      (w447173 hw hwr hT hP hC' hlg)
    rw [← w335524] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w971949 w404670) hw)
  have w911698 : Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.w456816).aeval_derivative_ne_zero (minpoly.aeval ℚ D.w456816)
  have w736210 : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.v779970 t y (Sum.inl a₀) ≠ 0 := by
    have h : D.v779970 t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 w926297.2.2.2.2.1)
  obtain ⟨f₀, w547309⟩ : ∃ f₀, MvPolynomial.aeval (D.v779970 t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.v779970 t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.v779970 t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.v779970 t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.v779970 t y) fun f => MvPolynomial.aeval (D.v779970 t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)),
    (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans w384012
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans w384012)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans w384012)
      · exact (logHeight₁_inv _).le.trans (w676292 f₀)
    · exact (hxH v).trans w384012
    · exact w676292 f
  have w337319 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact w450624
    · exact (logHeight₁_inv _).le.trans w450624
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => w826438 (e i)) ∪
    Finset.univ.biUnion fun i => w826438 (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold w950109.w392824 w950109.w391889 w950109.w371564
    refine ⟨fun q hq w516914 => ?_, fun q hq w569101 => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 w516914, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ w826438 (e i) := fun i h => w569101 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have w463963 : ∀ i, q ∉ w826438 (e₂ i) := fun i h => w569101 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have w573381 : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => w907232 w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      w110987 w hq hw (w463963 i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => w573381 w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => w573381 w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => w573381 w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine w815082 w ((map_ne_zero _).2 w911698) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact w815082 w w736210 (w573381 w hw (Sum.inl 0)) (w573381 w hw (Sum.inl 1))
    · exact w815082 w hx0 (w573381 w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (w573381 w hw (Sum.inl 2))
    · exact w815082 w w547309 (w573381 w hw (Sum.inr (Sum.inr f₀))) (w573381 w hw (Sum.inl 3))
  · have w142431 : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := w311135
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => w826438 (e i))
      (t := Finset.univ.biUnion fun i => w826438 (e₂ i)) w142431
    have s2 := w311135 (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => w826438 (e i)) w142431
    have w624511 := w434228 Finset.univ (fun i => w826438 (e i)) w142431
    have w886459 := w434228 Finset.univ (fun i => w826438 (e₂ i)) w142431
    have w407511 : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := w819092 (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have w215507 : ∑ i, ∑ q ∈ w826438 (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (w912608 (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have w550863 : ∑ i, ∑ q ∈ w826438 (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (w912608 (e₂ i)).trans (w337319 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have w228407 := w473512 (w555781.trans w095606) w074880 w108284 hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have w092168 := mul_le_mul_of_nonneg_right hconst w404670
    linarith only [s1, s2, w624511, w886459, w407511, w215507, w550863, w228407, w092168]

end w439130.w611278
