import P.M09009
import P.M72766
import P.M12682

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w117659

open w439130.w705092.w151119 w439130.w705092.w151119.w438592.v100749.w148073
  w439130.w705092.w151119.w438592.v100749.w896256

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : w042895 K} {X : Fin 3 → K⸨X⸩} {E : ℕ → w042895 K}

private lemma w187695 (hP : w747219 δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : w042895 K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (w974980 X) ⊔ Submodule.span K (Set.range (w923696 δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (w140197 δ).symm ⟨_, hmem⟩
    have hι : (w140197 δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * w923696 δ X ι := by
      rw [w923696, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma w424682 (hP : w747219 δ G X) :
    Subalgebra.toSubmodule (w536758 X) ≤ Subalgebra.toSubmodule (aeval X : w042895 K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (w974980 X) ⊔
      Submodule.span K (Set.range (w923696 δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := w992890.w665194 hP
  obtain ⟨w042989, w795580, hF0⟩ := w992890.w453894 hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X w042989 := by
    rw [hF0, hF', mul_left_comm, w116183 hP, mul_one]
  have hsum : aeval X w042989 = ∑ m ∈ w042989.support, algebraMap K K⸨X⸩ (w042989.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [w042989.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact w187695 hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp w795580 m hm) _

private lemma w047612 (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma w499442 (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, w047612, pow_succ]

private lemma w764445 (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma w982437 {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, w527694, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [w764445, w527694.coeff_natDegree, one_mul, w499442]
    · intro i hi w660186
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) w660186
      rw [w764445, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma w971356
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • w755467 δ E n) = 0 →
      ∃ y ∈ v110816 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (v110816 X) := by
  intro hfin
  have w578199 : ¬ LinearIndependent K (fun i : Fin (w236986 δ + 1) => w755467 δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, w802658⟩ := Fintype.not_linearIndependent_iff.mp w578199
  let f : ℕ → K := fun n => if h : n < w236986 δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (w236986 δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (w236986 δ + 1)) f hf
  have hc : (c.sum fun n a => a • w755467 δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • w755467 δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • w755467 δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using w802658
  have w865456 : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : v110816 X) := IsIntegral.of_finite K _
  obtain ⟨p, w527694, hp⟩ := hint
  refine w982437 w865456 ho ⟨p, w527694, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : v110816 X) p : v110816 X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma w363910 (hK : v983226) (hP : w747219 δ G X) (hE : w619216 δ X E) (ι : Fin (w236986 δ))
    (h : w923696 δ X ι ∈ w570777 X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (w755467 δ E)) := by
  have hδ := w992890.w665194 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (w140197 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set w403562 := (w140197 δ ι).1.2 with w610183
  set w219224 := (w140197 δ ι).1.1 with w058584
  set L := c.support.sup id + δ + 1 with hL
  have w452441 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, w116183 hP, one_mul]
  set F : w042895 K := MvPolynomial.X 0 ^ (L - w403562) * MvPolynomial.X 2 ^ w219224 -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, w923696, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL w403562 (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * w969847 X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, w969847, ← hsL (n + 1) (w452441 n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have w591794 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : w042895 K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (w992890.w597388 (hE n).1 _)
  have w307406 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (w005394 : j ≤ L) =>
    w992890.w451856 hK hP w591794 hr hH hxH hsum hj hjk w005394
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have w455385 := (w140197 δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at w455385
  have h0 := w307406 w455385.2.1 w455385.2.2 (by omega : (w140197 δ ι').1.2 ≤ L)
  rw [hF, w992890.w963459, w992890.w338187,
    w992890.w717074, X_pow_eq_monomial, w011400.w274167,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, w570966 (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (w140197 δ ι').1.2) (w140197 δ ι').1.1 = ∑ n ∈ c.support, (c n • w755467 δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := w452441 n hn
    rw [w992890.w680697, w992890.w717074, Pi.smul_apply,
      smul_eq_mul, w755467]
    congr 1
    by_cases hjn : (w140197 δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (w140197 δ ι').1.2 = w403562 ∧ (w140197 δ ι').1.1 = w219224 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (w140197 δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem w340228 (hB : w226772) (hK : v983226) (hP : w747219 δ G X) (hE : w619216 δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • w755467 δ E n) = 0 →
      ∃ y ∈ v110816 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (w755467 δ E)) = ⊤ := by
  have hle := w169653.w406154 (Subalgebra.toSubmodule (w536758 X)) (w570777 X E) (v110816 X)
    (Set.range (w923696 δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact w183344 hP ι)
    (by
      refine (w424682 hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (w964703 hP)
    (fun f hf q hq => w899566 hB hP hf hq)
    (fun f hf q hq => w225709 hB hP hE hf hq)
    (fun f hf w029106 q hq => w219193 hB hP hf w029106 hq)
    (w971356 h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (w363910 hK hP hE ι (hle (w183344 hP ι)))

end w439130.w705092.w151119.w438592.v100749.w117659
