import P.M20525
import P.M54790

set_option autoImplicit false
noncomputable section
namespace w581521.w851932.w057085
open Polynomial
variable {n : ℕ}

section
variable {G : Type} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G) {p : ℕ}
theorem w846178 {ι : Type} {x : G} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) : x ^ ∑ i ∈ s, f i = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ h, ih]
theorem w213143 {x : ℂ} (h : IsIntegral ℤ x) : v x ≤ 1 := (Valuation.integer.integers v).isIntegral_iff_v_le_one.1 h.tower_top
theorem w336481 (hp : p.Prime) (l : v p < 1) {t : ℕ} (t0 : t ≠ 0) : ∃ k : ℤ, v t = v p ^ k := by
  obtain ⟨k, u, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd t0 p hp.ne_one
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)
  have i : ∀ z : ℤ, v z ≤ 1 := fun z => w213143 v isIntegral_algebraMap
  have : v u = 1 := (by simpa using i u : v u ≤ 1).eq_of_not_lt fun q => by
    have := v.map_add_lt (x := a * p) (y := b * u) (by rw [map_mul]; exact (mul_le_of_le_one_left' (i a)).trans_lt l)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (i b)).trans_lt q)
    rw [show (a * p + b * u : ℂ) = 1 by exact_mod_cast e, map_one] at this
    exact this.false
  exact ⟨k, by rw [Nat.cast_mul, map_mul, this, mul_one, Nat.cast_pow, map_pow, zpow_natCast]⟩
theorem w908477 (hp : p.Prime) (l : v p < 1) {q : ℚ} (q0 : q ≠ 0) : ∃ k : ℤ, v q = v p ^ k := by
  obtain ⟨a, x⟩ := w336481 v hp l (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 q0))
  obtain ⟨b, y⟩ := w336481 v hp l q.den_nz
  refine ⟨a - b, ?_⟩
  rw [zpow_sub₀ (v.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)), ← x, ← y, Rat.cast_def, map_div₀, Nat.cast_natAbs]
  rcases abs_choice q.num with e | e <;> rw [e]
  rw [Int.cast_neg, v.map_neg]
theorem w715030 (hp : p.Prime) (l : v p < 1) {f : ℚ[X]} (d : f.natDegree ≤ n) {b : ℂ} (m : b ∈ f.rootSet ℂ) (w277002 : b ≠ 0) :
    ∃ k : ℤ, v b ^ n.factorial = v p ^ k := by
  obtain ⟨w085608, z⟩ := mem_rootSet.1 m
  obtain ⟨i, hi, w382937⟩ := f.support.exists_max_image (fun i => v (f.coeff i * b ^ i)) (support_nonempty.2 w085608)
  have nz : ∀ i ∈ f.support, (f.coeff i : ℂ) ≠ 0 := fun i h => Rat.cast_ne_zero.2 (mem_support_iff.1 h)
  obtain ⟨j, hj, q⟩ : ∃ j ∈ f.support.erase i, v (f.coeff j * b ^ j) = v (f.coeff i * b ^ i) := by_contra fun q => by
    have := v.map_sum_lt (v.ne_zero_iff.2 (mul_ne_zero (nz i hi) (pow_ne_zero i w277002))) fun j h =>
      (w382937 j (Finset.mem_of_mem_erase h)).lt_of_ne fun e => q ⟨j, h, e⟩
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum, ← Finset.add_sum_erase _ _ hi] at z
    exact this.ne ((congrArg v (eq_neg_of_add_eq_zero_right z)).trans (v.map_neg _))
  have w : ∀ i ∈ f.support, ∀ j ∈ f.support, i < j → v (f.coeff j * b ^ j) = v (f.coeff i * b ^ i) →
      ∃ k : ℤ, v b ^ n.factorial = v p ^ k := fun i hi j hj lt q => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt lt
    obtain ⟨s, hs⟩ := Nat.dvd_factorial t.succ_pos (show t + 1 ≤ n by have := le_natDegree_of_mem_supp _ hj; omega)
    obtain ⟨k, hk⟩ := w908477 v hp l (div_ne_zero (mem_support_iff.1 hi) (mem_support_iff.1 hj))
    refine ⟨k * s, ?_⟩
    rw [hs, pow_mul, zpow_mul, zpow_natCast, ← hk, Rat.cast_div, map_div₀]
    refine congrArg (· ^ s) (eq_div_of_mul_eq (v.ne_zero_iff.2 (nz _ hj)) (mul_right_cancel₀ (pow_ne_zero i (v.ne_zero_iff.2 w277002)) ?_))
    simp only [map_mul, map_pow] at q
    rw [← q, mul_comm (_ ^ _), mul_assoc, ← pow_add, add_assoc, add_comm i]
  rcases (Finset.ne_of_mem_erase hj).lt_or_gt with lt | lt
  · exact w j (Finset.mem_of_mem_erase hj) i hi lt q.symm
  · exact w i hi j (Finset.mem_of_mem_erase hj) lt q
end
theorem types : w896733 := fun n c => by
  refine ((Set.finite_Icc (fun _ : Fin n => -(c * n.factorial : ℤ)) fun _ => c * n.factorial).finite_subsets.image
    fun T => {m : Fin n → ℤ | ∀ k ∈ T, ∑ i, k i * m i = 0}).subset ?_
  rintro _ ⟨p, f, a, hp, d, h, ha, rfl⟩
  have a0 : ∀ i, a i ≠ 0 := fun i => norm_ne_zero_iff.1 ((h _ (ha i)).1.trans_ne one_ne_zero)
  have w236842 : ∀ (V : ValuationSubring ℂ) i, V.valuation p ^ c * V.valuation (a i) ≤ 1 ∧ V.valuation p ^ c * (V.valuation (a i))⁻¹ ≤ 1 :=
    fun V i => by
      rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul, Complex.inv_eq_conj (h _ (ha i)).1]
      exact ⟨w213143 _ (h _ (ha i)).2, w213143 _ (h _ (v482624 Complex.conjAe.toRingEquiv (ha i))).2⟩
  have p0 : ∀ V : ValuationSubring ℂ, 0 < V.valuation p := fun V => V.valuation.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have pr : ∀ (V : ValuationSubring ℂ) (k m : Fin n → ℤ), V.valuation p < 1 →
      (∀ i, V.valuation (a i) ^ n.factorial = V.valuation p ^ k i) → (V.valuation (∏ i, a i ^ m i) = 1 ↔ ∑ i, k i * m i = 0) :=
    fun V k m l q => by
      rw [← pow_eq_one_iff_of_nonneg zero_le n.factorial_ne_zero, ← zpow_eq_one_iff_right₀ zero_le l.ne, map_prod,
        ← Finset.prod_pow]
      refine Eq.congr_left ?_
      rw [w846178 (p0 V).ne']
      exact Finset.prod_congr rfl fun i _ => by
        rw [map_zpow₀, zpow_mul, ← q, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  refine ⟨{k | ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ ∀ i, V.valuation (a i) ^ n.factorial = V.valuation p ^ k i}, ?_,
    Set.ext fun m => ⟨fun z => ?_, fun z k ⟨V, l, q⟩ => (pr V k m l q).1 ?_⟩⟩
  · rintro k ⟨V, l, q⟩
    have t := fun i => And.intro (pow_le_one₀ (n := n.factorial) zero_le (w236842 V i).1) (pow_le_one₀ (n := n.factorial) zero_le (w236842 V i).2)
    simp only [mul_pow, inv_pow, q, ← pow_mul, ← _root_.zpow_neg] at t
    simp only [← zpow_natCast, ← zpow_add₀ (p0 V).ne', zpow_le_one_iff_right_of_lt_one₀ (p0 V) l, Nat.cast_mul] at t
    exact ⟨fun i => by linarith [(t i).1], fun i => by linarith [(t i).2]⟩
  · have i : IsIntegral ℤ (∏ i, a i ^ m i) := by
      have : ∏ i, a i ^ m i ∈ (integralClosure (Subring.closure (∅ : Set ℂ)) ℂ).toSubring := by
        rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
        refine fun ⟨V, _⟩ => (V.valuation_le_one_iff _).1 (le_of_eq ?_)
        rcases (V.valuation_le_one_iff p).2 (natCast_mem V p) |>.lt_or_eq with l | l
        · choose k q using fun i => w715030 V.valuation hp l d (ha i) (a0 i)
          exact (pr V k m l q).2 (z k ⟨V, l, q⟩)
        · rw [map_prod]
          refine Finset.prod_eq_one fun i _ => ?_
          have := w236842 V i
          rw [l, one_pow, one_mul, one_mul, inv_le_one₀ (V.valuation.pos_iff.2 (a0 i))] at this
          rw [map_zpow₀, this.1.antisymm this.2, _root_.one_zpow]
      haveI z' : Algebra.IsIntegral ℤ (Subring.closure (∅ : Set ℂ)) := Algebra.isIntegral_of_surjective fun ⟨x, y⟩ => by
        rw [Subring.closure_empty, Subring.mem_bot] at y
        exact y.imp fun t e => Subtype.ext e
      exact isIntegral_trans (A := Subring.closure (∅ : Set ℂ)) _ this
    haveI := IntermediateField.adjoin.finiteDimensional (K := ℚ) i.tower_top
    haveI : NumberField (IntermediateField.adjoin ℚ {∏ i, a i ^ m i}) := {}
    obtain ⟨t, t0, q⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one _ ℂ (x := IntermediateField.AdjoinSimple.gen ℚ (∏ i, a i ^ m i))
      ((isIntegral_algebraMap_iff (B := ℂ)).1 i) fun φ => by
        obtain ⟨σ, e⟩ := ext (algebraMap _ ℂ) φ
        rw [← e, IntermediateField.AdjoinSimple.algebraMap_gen, map_prod, norm_prod]
        exact Finset.prod_eq_one fun i _ => by rw [map_zpow₀, norm_zpow, (h _ (v482624 σ (ha i))).1, _root_.one_zpow]
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨t, t0, congrArg Subtype.val q⟩
  · obtain ⟨t, t0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 z
    exact (pow_eq_one_iff_of_nonneg zero_le t0.ne').1 (by rw [← map_pow, e, map_one])

end w581521.w851932.w057085
