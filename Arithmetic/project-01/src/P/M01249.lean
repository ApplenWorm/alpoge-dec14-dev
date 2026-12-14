import P.M10022

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

variable {K L Γ : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]

structure v930162 (v : Valuation L Γ) (q : K) : Prop where
  ne : q ≠ 0
  lt : v (algebraMap K L q) < 1
  nat : ∀ n : ℕ, n ≠ 0 → v n = 1
  zp : ∀ b : K, b ≠ 0 → ∃ k : ℤ, v (algebraMap K L b) = v (algebraMap K L q) ^ k

theorem v207764 {ι : Type} [Finite ι] (P : ι → ℕ → Prop) (h : ∀ i m m', P i m → P i m' → m = m') :
    ∃ m, ∀ i, ¬ P i m := by
  by_contra hn
  simp only [not_exists, not_forall, not_not] at hn
  choose f hf using hn
  exact not_injective_infinite_finite f fun m m' e => h (f m) m m' (hf m) (e ▸ hf m')

variable {v : Valuation L Γ}

theorem w491578 (h : ∀ n : ℕ, n ≠ 0 → v n = 1) {n : ℤ} (hn : n ≠ 0) : v n = 1 := by
  have := h n.natAbs (Int.natAbs_ne_zero.2 hn)
  rcases Int.natAbs_eq n with e | e <;> rw [e]
  · rw [Int.cast_natCast]; exact this
  · rw [Int.cast_neg, v.map_neg, Int.cast_natCast]; exact this

theorem w557157 (v : Valuation L Γ) (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n
theorem w868482 (v : Valuation L Γ) (n : ℕ) : v n ≤ 1 := natCast_mem v.integer n

theorem w453170 (h : ∀ n : ℕ, n ≠ 0 → v n = 1) {x y : L} (hy : v y = 1) {m m' : ℕ} (h1 : v (x - m * y) < 1)
    (h2 : v (x - m' * y) < 1) : m = m' := by
  by_contra hn
  have h3 := v.map_sub_lt h1 h2
  have e : x - m * y - (x - m' * y) = ((m' - m : ℤ) : L) * y := by push_cast; ring
  rw [e, v.map_mul, w491578 h (by omega), hy, mul_one] at h3
  exact lt_irrefl _ h3

theorem v930162.v585129 {q : K} (h : v930162 v q) : 0 < v (algebraMap K L q) :=
  zero_lt_iff.2 (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 h.ne))

theorem v930162.v121985 {q : K} (h : v930162 v q) {a : L} (ha : IsIntegral K a) (h0 : a ≠ 0) :
    ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ (minpoly K a).natDegree ∧ v a ^ e = v (algebraMap K L q) ^ k := by
  classical
  set p := minpoly K a
  let f : ℕ → L := fun i => algebraMap K L (p.coeff i) * a ^ i
  have hs : ∑ i ∈ p.support, f i = 0 := by
    have := minpoly.aeval K a
    rwa [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at this
  have hva : v a ≠ 0 := v.ne_zero_iff.2 h0
  have key : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j → v (f i) = v (f j) →
      ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ p.natDegree ∧ v a ^ e = v (algebraMap K L q) ^ k := by
    intro i hi j hj hij e
    obtain ⟨w456038, h1⟩ := h.zp _ (mem_support_iff.1 hi)
    obtain ⟨w475049, h2⟩ := h.zp _ (mem_support_iff.1 hj)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    have hd := le_natDegree_of_mem_supp _ hj
    refine ⟨d, w456038 - w475049, by omega, by omega, ?_⟩
    simp only [f, v.map_mul, v.map_pow, h1, h2, pow_add] at e
    rw [zpow_sub₀ h.v585129.ne', eq_div_iff (zpow_ne_zero _ h.v585129.ne')]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [e]; ac_rfl
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image p.support (fun i => v (f i))
    (support_nonempty.2 (minpoly.ne_zero ha))
  by_contra hn
  have := v.map_sum_eq_of_lt (f := f) hj fun i hi => by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hm i hi.1) fun e => hn ?_
    rcases lt_or_gt_of_ne hi.2 with l | l
    exacts [key i hi.1 j hj l e, key j hj i hi.1 l e.symm]
  rw [hs, v.map_zero] at this
  exact mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 hj)) (pow_ne_zero j h0) (v.zero_iff.1 this.symm)

theorem v930162.v049081 {q : K} (h : v930162 v q) {a : L} (ha : IsIntegral K a) (h1 : v a < 1) {N : ℕ}
    (hN : (minpoly K a).natDegree ≤ N) : v a ^ N ≤ v (algebraMap K L q) := by
  by_cases h0 : a = 0
  · have := minpoly.natDegree_pos ha
    rw [h0, v.map_zero, zero_pow (by omega)]; exact h.v585129.le
  obtain ⟨e, k, he, w681963, hk⟩ := h.v121985 ha h0
  have h2 : v a ^ e < 1 := pow_lt_one₀ zero_le h1 (by omega)
  have h3 : 0 < k := (zpow_lt_one_iff_right_of_lt_one₀ h.v585129 h.lt).1 (hk ▸ h2)
  calc v a ^ N ≤ v a ^ e := pow_le_pow_of_le_one zero_le h1.le (by omega)
    _ ≤ v (algebraMap K L q) ^ (1 : ℤ) := hk ▸ zpow_le_zpow_right_of_le_one₀ h.v585129 h.lt.le h3
    _ = _ := zpow_one _

theorem v930162.v447657 {q : K} (h : v930162 v q) [Algebra.IsAlgebraic K L] (a : L) :
    ∀ᶠ k : ℕ in Filter.atTop, v (a * algebraMap K L q ^ k) ≤ 1 := by
  have : ∃ k : ℕ, v a * v (algebraMap K L q) ^ k ≤ 1 := by
    by_cases h1 : v a ≤ 1
    · exact ⟨0, by simpa using h1⟩
    have h0 : a ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨e, k, he, -, hk⟩ := h.v121985 (Algebra.IsIntegral.isIntegral a) h0
    refine ⟨k.natAbs, ?_⟩
    calc _ ≤ v a ^ e * v (algebraMap K L q) ^ k.natAbs :=
          mul_le_mul' (le_self_pow₀ (not_le.1 h1).le (by omega)) le_rfl
      _ = v (algebraMap K L q) ^ (k + k.natAbs) := by rw [hk, zpow_add₀ h.v585129.ne', zpow_natCast]
      _ ≤ 1 := zpow_le_one₀ h.v585129 h.lt.le (by omega)
  obtain ⟨k, hk⟩ := this
  refine Filter.eventually_atTop.2 ⟨k, fun m hm => ?_⟩
  rw [v.map_mul, v.map_pow]
  exact (mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le h.lt.le hm)).trans hk

theorem w232817 (P : K[X]) (f : K → L) {a : L} (ha : v a ≤ 1) (h : ∀ i, v (f (P.coeff i)) ≤ 1) :
    v (P.sum fun i c => f c * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [v.map_mul, v.map_pow]; exact mul_le_one' (h i) (pow_le_one₀ zero_le ha)

theorem w113286 (P : K[X]) (f : K → L) {a : L} (ha : v a ≤ 1) (h : ∀ i, v (f (P.coeff i)) < 1) :
    v (P.sum fun i c => f c * a ^ i) < 1 :=
  v.map_sum_lt one_ne_zero fun i _ => by
    rw [v.map_mul, v.map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le ha)) (h i)

theorem v765269 (P : K[X]) (a : L) : aeval a P = P.sum fun i c => algebraMap K L c * a ^ i := by
  rw [aeval_def, eval₂_eq_sum]

theorem w750468 (h : ∀ n : ℕ, n ≠ 0 → v n = 1) {a : L} (ha : IsIntegral K a) (h1 : v a ≤ 1) :
    ∃ P : K[X], (∀ i, v (algebraMap K L (P.coeff i)) ≤ 1) ∧ v (aeval a P) < 1 ∧ v (aeval a (derivative P)) = 1 := by
  have key : ∀ (n : ℕ) (P : K[X]), P.natDegree = n → (∀ i, v (algebraMap K L (P.coeff i)) ≤ 1) →
      (∃ i, v (algebraMap K L (P.coeff i)) = 1) → v (aeval a P) < 1 → ∃ P : K[X],
      (∀ i, v (algebraMap K L (P.coeff i)) ≤ 1) ∧ v (aeval a P) < 1 ∧ v (aeval a (derivative P)) = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hc hu hl
      have hd : ∀ i, v (algebraMap K L ((derivative P).coeff i)) = v (algebraMap K L (P.coeff (i + 1))) := fun i => by
        rw [coeff_derivative, map_mul, v.map_mul, ← Nat.cast_succ, map_natCast, h _ (Nat.succ_ne_zero i), mul_one]
      have hc' : ∀ i, v (algebraMap K L ((derivative P).coeff i)) ≤ 1 := fun i => (hd i).trans_le (hc _)
      have hle : v (aeval a (derivative P)) ≤ 1 := by rw [v765269]; exact w232817 _ _ h1 hc'
      rcases hle.eq_or_lt with e | l
      · exact ⟨P, hc, hl, e⟩
      have hu' : ∃ i, v (algebraMap K L (P.coeff (i + 1))) = 1 := by
        by_contra hn'
        have hlt : ∀ i, v (algebraMap K L (P.coeff (i + 1))) < 1 := fun i =>
          lt_of_le_of_ne (hc _) fun e => hn' ⟨i, e⟩
        obtain ⟨i, hi⟩ := hu
        cases i with
        | succ i => exact hn' ⟨i, hi⟩
        | zero =>
          have h2 : v (aeval a P.divX * a) < 1 := by
            rw [v.map_mul, v765269]
            exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) (w113286 _ _ h1 fun i => by rw [coeff_divX]; exact hlt i)
          rw [← divX_mul_X_add P, map_add, map_mul, aeval_X, aeval_C, v.map_add_eq_of_lt_right (hi ▸ h2), hi] at hl
          exact lt_irrefl _ hl
      obtain ⟨i, hi⟩ := hu'
      have w713276 : P.coeff (i + 1) ≠ 0 := fun e => by simp [e] at hi
      have := le_natDegree_of_ne_zero w713276
      exact ih _ (hn ▸ natDegree_derivative_lt (by omega)) _ rfl hc' ⟨i, (hd i).trans hi⟩ l
  set p := minpoly K a
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image p.support (fun i => v (algebraMap K L (p.coeff i)))
    (support_nonempty.2 (minpoly.ne_zero ha))
  have hj0 : v (algebraMap K L (p.coeff j)) ≠ 0 := v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 (mem_support_iff.1 hj))
  refine key _ (C (p.coeff j)⁻¹ * p) rfl (fun i => ?_) ⟨j, ?_⟩ ?_
  · rw [coeff_C_mul, map_mul, v.map_mul, map_inv₀, v.map_inv]
    by_cases hi : i ∈ p.support
    · exact (mul_le_mul' le_rfl (hm i hi)).trans_eq (inv_mul_cancel₀ hj0)
    · simp [notMem_support_iff.1 hi]
  · rw [coeff_C_mul, map_mul, v.map_mul, map_inv₀, v.map_inv, inv_mul_cancel₀ hj0]
  · rw [map_mul, minpoly.aeval, mul_zero, v.map_zero]; exact zero_lt_one

variable (δ : Derivation ℤ L L)

theorem w544988 (P : K[X]) (a : L) : δ (aeval a P) =
    (P.sum fun i c => δ (algebraMap K L c) * a ^ i) + aeval a (derivative P) * δ a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, sum_add_index _ _ _ (by simp) (by intros; simp [add_mul]), map_add, map_add]; ring
  | monomial n c =>
    rw [sum_monomial_index _ _ (by simp), derivative_monomial, aeval_monomial, aeval_monomial, δ.leibniz,
      δ.leibniz_pow, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

theorem w511927 {a z : L} (ha : a ≠ 0) (hz : z ≠ 0) (e : ℕ) (k : ℤ) :
    δ (a ^ e * z ^ (-k)) * a = a ^ e * z ^ (-k) * (e * δ a - k * (δ z / z) * a) := by
  rw [δ.leibniz, ← zpow_natCast, δ.leibniz_zpow, δ.leibniz_zpow, zpow_sub_one₀ ha, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul]; push_cast
  field_simp; ring

theorem w613763 {a z : L} (hz : z ≠ 0) {e : ℕ} {k : ℤ} (h : v a ^ e = v z ^ k) : v (a ^ e * z ^ (-k)) = 1 := by
  rw [v.map_mul, v.map_pow, map_zpow₀, h, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (v.ne_zero_iff.2 hz))]

variable [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem v930162.v341924 {q : K} (h : v930162 v q) (hK : ∀ b : K, v (δ (algebraMap K L b)) ≤ v (algebraMap K L b)) (a₀ : L) :
    v (δ a₀) ≤ v a₀ := by
  classical
  have hint : ∀ a : L, IsIntegral K a := Algebra.IsIntegral.isIntegral
  let E := IntermediateField.adjoin K {a₀}
  haveI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (hint a₀)
  set z := algebraMap K L q with w904699
  have hz : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  set N := Module.finrank K E
  have hN : ∀ a ∈ E, (minpoly K a).natDegree ≤ N := fun a ha => by
    have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
    rwa [IntermediateField.minpoly_eq] at this
  have gen : ∀ a ∈ E, ∃ ε ∈ E, v ε = 1 ∧ v (δ a) ≤ v a * max 1 (v (δ ε)) := by
    intro a ha
    by_cases h0 : a = 0
    · exact ⟨1, one_mem _, v.map_one, by simp [h0]⟩
    obtain ⟨e, k, he, -, hk⟩ := h.v121985 (hint a) h0
    have hu := w613763 hz hk
    refine ⟨_, mul_mem (pow_mem ha e) (zpow_mem (E.algebraMap_mem q) _), hu, ?_⟩
    have h1 := congrArg v (w511927 δ h0 hz e k)
    rw [v.map_mul, v.map_mul _ (_ - _), hu, one_mul] at h1
    have h2 : v (k * (δ z / z) * a) ≤ v a := by
      rw [v.map_mul, v.map_mul, v.map_div]
      exact mul_le_of_le_one_left' (mul_le_one' (w557157 v k) (div_le_one_of_le₀ (hK q) zero_le))
    calc v (δ a) = v (e * δ a - k * (δ z / z) * a + k * (δ z / z) * a) := by
          rw [sub_add_cancel, v.map_mul, h.nat e (by omega), one_mul]
      _ ≤ _ := v.map_add_le (by rw [← h1, mul_comm]; exact mul_le_mul' le_rfl (le_max_right _ _))
          (h2.trans (le_mul_of_one_le_right' (le_max_left _ _)))
  have w004728 : ∀ k : ℕ, (1 : Γ) ^ N * v z ^ k ≤ 1 := fun k => by
    rw [one_pow, one_mul]; exact pow_le_one₀ zero_le h.lt.le
  have down : ∀ k : ℕ, (∀ ε ∈ E, v ε = 1 → v (δ ε) ^ N * v z ^ (k + 1) ≤ 1) →
      ∀ ε ∈ E, v ε = 1 → v (δ ε) ^ N * v z ^ k ≤ 1 := by
    intro k ih ε hε hu
    obtain ⟨P, hc, hl, hd⟩ := w750468 h.nat (hint ε) hu.le
    have hy : aeval ε P ∈ E := by
      rw [v765269]; exact sum_mem fun i _ => mul_mem (E.algebraMap_mem _) (pow_mem hε i)
    obtain ⟨ε', hε', hu', hb⟩ := gen _ hy
    have h1 : v (δ ε) ≤ max (v (δ (aeval ε P))) 1 := by
      have e := congrArg v (sub_eq_of_eq_add' (w544988 δ P ε))
      rw [v.map_mul, hd, one_mul] at e
      rw [← e]
      exact v.map_sub_le (le_max_left _ _)
        ((w232817 P (fun c => δ (algebraMap K L c)) hu.le fun i => (hK _).trans (hc i)).trans (le_max_right _ _))
    have h2 : max 1 (v (δ ε')) ^ N * v z ^ (k + 1) ≤ 1 := by
      rcases max_choice 1 (v (δ ε')) with e | e <;> rw [e]
      exacts [w004728 _, ih _ hε' hu']
    rcases le_max_iff.1 h1 with l | l
    · calc _ ≤ (v (aeval ε P) * max 1 (v (δ ε'))) ^ N * v z ^ k :=
            mul_le_mul' (pow_le_pow_left' (l.trans hb) N) le_rfl
        _ ≤ v z * max 1 (v (δ ε')) ^ N * v z ^ k := by
            rw [mul_pow]; exact mul_le_mul' (mul_le_mul' (h.v049081 (hint _) hl (hN _ hy)) le_rfl) le_rfl
        _ = max 1 (v (δ ε')) ^ N * v z ^ (k + 1) := by rw [pow_succ]; ac_rfl
        _ ≤ 1 := h2
    · exact (mul_le_mul' (pow_le_pow_left' l N) le_rfl).trans (w004728 k)
  have bdd : ∃ k : ℕ, ∀ ε ∈ E, v ε = 1 → v (δ ε) ^ N * v z ^ k ≤ 1 := by
    let b := Module.finBasis K E
    obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun i => (Filter.eventually_all.2 fun σ : E →ₐ[K] L =>
      h.v447657 (σ (b i))).and ((h.v447657 (b.traceDual i : L)).and (h.v447657 (δ (b.traceDual i : L))))).exists
    refine ⟨2 * k * N, fun ε hε hu => ?_⟩
    obtain ⟨m, hm⟩ := v207764 (fun (σ : E →ₐ[K] L) m => v (σ ⟨ε, hε⟩ - m * 1) < 1)
      fun σ m m' => w453170 h.nat v.map_one
    let s : E := (⟨ε, hε⟩ - m)⁻¹
    have hs : ∀ σ : E →ₐ[K] L, v (σ s) ≤ 1 := fun σ => by
      have := not_lt.1 (hm σ)
      rw [mul_one] at this
      simp only [s, map_inv₀, map_sub, map_natCast]
      exact inv_le_one_of_one_le₀ this
    have hc : ∀ i, v (algebraMap K L (b.traceDual.repr s i)) * v z ^ k ≤ 1 := fun i => by
      rw [← v.map_pow, ← v.map_mul, b.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_embeddings L,
        Finset.sum_mul]
      refine v.map_sum_le fun σ _ => ?_
      rw [map_mul σ, mul_assoc, v.map_mul]
      exact mul_le_one' (hs σ) ((hk i).1 σ)
    have e1 : (s : L) = ∑ i, algebraMap K L (b.traceDual.repr s i) * (b.traceDual i : L) := by
      conv_lhs => rw [← b.traceDual.sum_repr s]
      rw [IntermediateField.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [IntermediateField.coe_smul, Algebra.smul_def]
    have h1 : v (δ s * (z ^ k * z ^ k)) ≤ 1 := by
      rw [e1, map_sum, Finset.sum_mul]
      refine v.map_sum_le fun i _ => ?_
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
      refine v.map_add_le ?_ ?_
      · rw [mul_mul_mul_comm, v.map_mul, v.map_mul, v.map_pow]; exact mul_le_one' (hc i) (hk i).2.2
      · rw [mul_mul_mul_comm, v.map_mul, v.map_mul (δ _), v.map_pow]
        exact mul_le_one' (hk i).2.1 ((mul_le_mul' (hK _) le_rfl).trans (hc i))
    have h2 : v (ε - m) = 1 := le_antisymm (v.map_sub_le hu.le (w868482 v m))
      (by simpa using not_lt.1 (hm E.val))
    have e2 : (s : L) = (ε - m)⁻¹ := by simp [s]
    rw [e2, δ.leibniz_inv, map_sub, δ.map_natCast, sub_zero, smul_eq_mul, v.map_mul, v.map_mul, v.map_neg, v.map_pow,
      v.map_inv, h2, inv_one, one_pow, one_mul, ← pow_add, v.map_pow, ← two_mul] at h1
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ zero_le h1
  obtain ⟨k, hk⟩ := bdd
  have h0 : ∀ ε ∈ E, v ε = 1 → v (δ ε) ^ N * v z ^ 0 ≤ 1 := by
    induction k with
    | zero => exact hk
    | succ k ih => exact ih (down k hk)
  obtain ⟨ε, hε, hu, hb⟩ := gen a₀ (IntermediateField.mem_adjoin_simple_self K a₀)
  have h1 := h0 ε hε hu
  rw [pow_zero, mul_one, pow_le_one_iff_of_nonneg zero_le Module.finrank_pos.ne'] at h1
  rwa [max_eq_left h1, mul_one] at hb

omit [CharZero K] [IsAlgClosed L] in
theorem w806223 (h : ∀ n : ℕ, n ≠ 0 → v n = 1) (hL : ∀ a, v (δ a) ≤ v a)
    (hK : ∀ b : K, v (algebraMap K L b) ≤ 1 → v (δ (algebraMap K L b)) < 1) {a : L} (ha : v a ≤ 1) : v (δ a) < 1 := by
  obtain ⟨P, hc, hl, hd⟩ := w750468 h (Algebra.IsIntegral.isIntegral (R := K) a) ha
  have e := congrArg v (sub_eq_of_eq_add' (w544988 δ P a))
  rw [v.map_mul, hd, one_mul] at e
  rw [← e]
  exact v.map_sub_lt ((hL _).trans_lt hl) (w113286 P (fun c => δ (algebraMap K L c)) ha fun i => hK _ (hc i))

omit [IsAlgClosed L] in
theorem w472616 (a : L) : aeval a (derivative (minpoly K a)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable K a).aeval_derivative_ne_zero (minpoly.aeval K a)

omit [IsAlgClosed L] in
theorem w678131 (a : L) : δ a = -((minpoly K a).sum fun i c => δ (algebraMap K L c) * a ^ i) /
    aeval a (derivative (minpoly K a)) := by
  have := w544988 δ (minpoly K a) a
  rw [minpoly.aeval, map_zero] at this
  rw [eq_div_iff (w472616 a)]; linear_combination -this

omit [IsAlgClosed L] in
theorem w088531 (hK : ∀ b : K, ∃ c, δ (algebraMap K L b) = algebraMap K L c) (E : IntermediateField K L) {a : L}
    (ha : a ∈ E) : δ a ∈ E := by
  rw [w678131 (K := K) δ a, v765269]
  refine div_mem (neg_mem (sum_mem fun i _ => mul_mem ?_ (pow_mem ha i)))
    (sum_mem fun i _ => mul_mem (E.algebraMap_mem _) (pow_mem ha i))
  obtain ⟨c, hc⟩ := hK ((minpoly K a).coeff i)
  rw [hc]; exact E.algebraMap_mem c

omit [IsAlgClosed L] in
theorem w778900 (hK : ∀ b : K, ∃ c, δ (algebraMap K L b) = algebraMap K L c) (g : L ≃ₐ[K] L) (a : L) :
    δ (g a) = g (δ a) := by
  choose d hd using hK
  rw [w678131 (K := K) δ a, w678131 (K := K) δ (g a), minpoly.algEquiv_eq, map_div₀, map_neg, aeval_algHom_apply]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, hd, AlgEquiv.commutes]

end w810138.w250134
