module
public import P.M22568

public section

namespace w387988

open PeriodPair Filter Topology Finset
open scoped Nat

private lemma w003908 (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  rw [h]
  simp

private lemma w260285 (L : PeriodPair) (z : ℂ) :
    L.derivWeierstrassP z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  exact h.symm

private lemma w545707 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact h'
  · obtain ⟨z, hz, hz'⟩ := (h.and h').exists
    exact absurd hz hz'

private lemma w338675 (L : PeriodPair) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 2 * (deriv (deriv (L.weierstrassPExcept 0)) z -
      6 * L.weierstrassPExcept 0 z ^ 2 + L.g₂ / 2) - 12 * L.weierstrassPExcept 0 z = 0 := by
  set g := L.weierstrassPExcept 0 with hg
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hA1 := hA.deriv
  have hA2 := hA1.deriv
  have w000881 : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ g z ∧ AnalyticAt ℂ (deriv g) z ∧
      AnalyticAt ℂ (deriv (deriv g)) z ∧ deriv g z = L.derivWeierstrassPExcept 0 z ∧
      z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
    filter_upwards [hU] with z hz
    exact ⟨hA z hz, hA1 z hz, hA2 z hz,
      L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz, hz⟩
  obtain ⟨hg0, hg10, w377406, -, -⟩ := Filter.Eventually.self_of_nhds w000881
  set Q : ℂ → ℂ := fun z ↦ (z ^ 3 * deriv g z - 2) ^ 2 - 4 * (z ^ 2 * g z + 1) ^ 3 +
    L.g₂ * (z ^ 6 * g z + z ^ 4) + L.g₃ * z ^ 6 with w880091
  have w307765 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q z = 0 := by
    filter_upwards [nhdsWithin_le_nhds w000881, self_mem_nhdsWithin] with z hz w333658
    obtain ⟨-, -, -, hd, w453528⟩ := hz
    have w353545 : z ≠ 0 := w333658
    have w811480 : z ∉ L.lattice := fun h ↦ w453528 ⟨h, w353545⟩
    have key := L.derivWeierstrassP_sq z w811480
    rw [w003908, w260285, ← hd] at key
    simp only [w880091]
    field_simp at key
    linear_combination key
  have w309510 : AnalyticAt ℂ Q 0 := by
    simp only [w880091]
    fun_prop
  have hQ := w545707 w309510 w307765
  have w308868 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 * (z ^ 3 * deriv g z - 2) *
      (3 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z) -
      12 * (z ^ 2 * g z + 1) ^ 2 * (2 * z * g z + z ^ 2 * deriv g z) +
      L.g₂ * (6 * z ^ 5 * g z + z ^ 6 * deriv g z + 4 * z ^ 3) + 6 * L.g₃ * z ^ 5 = 0 := by
    filter_upwards [w000881, hQ.eventually_nhds] with z hz w500641
    obtain ⟨ha, w350689, -, -, -⟩ := hz
    have h0 := ha.differentiableAt.hasDerivAt
    have h1 := w350689.differentiableAt.hasDerivAt
    have hd : HasDerivAt Q _ z :=
      (((((hasDerivAt_pow 3 z).mul h1).sub_const 2).pow 2).sub
        (((((hasDerivAt_pow 2 z).mul h0).add_const 1).pow 3).const_mul 4)).add
        ((((hasDerivAt_pow 6 z).mul h0).add (hasDerivAt_pow 4 z)).const_mul L.g₂) |>.add
        ((hasDerivAt_pow 6 z).const_mul L.g₃)
    have h2 : deriv Q z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (w500641 : Q =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ))]
      simp
    rw [hd.deriv] at h2
    simp only [Pi.mul_apply] at h2
    push_cast at h2
    linear_combination h2
  have w713276 : ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 3 * deriv g z - 2 ≠ 0 := by
    have hc : ContinuousAt (fun z ↦ z ^ 3 * deriv g z - 2) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  refine w545707 (by fun_prop) ?_
  filter_upwards [nhdsWithin_le_nhds hQ, nhdsWithin_le_nhds w308868, nhdsWithin_le_nhds w713276,
    self_mem_nhdsWithin] with z hq w146431 hn w333658
  have w353545 : z ≠ 0 := w333658
  have hq' : Q z = 0 := hq
  simp only [w880091] at hq'
  have w728137 : (2 * z ^ 2 * (z ^ 3 * deriv g z - 2)) * (z ^ 2 * (deriv (deriv g) z -
      6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) = 0 := by
    linear_combination z * w146431 - 6 * hq'
  exact (mul_eq_zero.mp w728137).resolve_left (by simp [w353545, hn])

private noncomputable def w289335 (L : PeriodPair) (i : ℕ) : ℂ :=
  if i = 0 then 0 else (i + 1) * L.G (i + 2)

private lemma w617798 (L : PeriodPair) (i : ℕ) :
    iteratedDeriv i (L.weierstrassPExcept 0) 0 = i ! * w289335 L i := by
  rw [L.iteratedDeriv_weierstrassPExcept_self 0]
  rcases i with _ | i
  · simp [w289335]
  · simp [w289335, Nat.factorial_succ]
    ring

private lemma w151634 (K : ℂ → ℂ) (k : ℕ) (hK : ContDiffAt ℂ (k + 2) K 0) :
    iteratedDeriv (k + 2) (fun z ↦ z ^ 2 * K z) 0 =
      (k + 2) * (k + 1) * iteratedDeriv k K 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hK, Finset.sum_eq_single 2]
  · rw [iteratedDeriv_fun_pow_zero, Nat.cast_choose_two, Nat.add_sub_cancel]
    simp only [↓reduceIte]
    push_cast
    ring
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · intro h
    simp at h

private lemma w790432 (f : ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (hf : ContDiffAt ℂ k f 0)
    (ha : ∀ i, iteratedDeriv i f 0 = i ! * a i) :
    iteratedDeriv k (fun z ↦ f z ^ 2) 0 = k ! * ∑ i ∈ range (k + 1), a i * a (k - i) := by
  simp_rw [sq]
  rw [iteratedDeriv_fun_mul hf hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha, ha, ← Nat.choose_mul_factorial_mul_factorial hik]
  push_cast
  ring

private lemma w025860 (f : ℕ → ℂ) (hf : ∀ i, Odd i → f i = 0) (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), f i = ∑ j ∈ range (N + 1), f (2 * j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf _ (odd_two_mul_add_one N), sum_range_succ (n := N + 1)]
    simp only [add_zero]
    congr 2

private lemma w955842 (L : PeriodPair) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (2 * N + 1), w289335 L i * w289335 L (2 * N - i) =
      ∑ m ∈ Icc 2 N, ((2 * m - 1) * L.G (2 * m)) *
        ((2 * ((N + 2 - m : ℕ) : ℂ) - 1) * L.G (2 * (N + 2 - m))) := by
  rw [w025860]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [w289335, mul_zero, ite_true, zero_mul, add_zero, Nat.sub_self]
    rw [show M + 1 + 1 - 2 = M by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hj)
    rw [show 2 * (j + t + 1 + 1) - 2 * (j + 1) = 2 * t + 2 by omega,
      show j + t + 1 + 1 + 2 - (2 + j) = t + 2 by omega]
    simp only [show 2 * (j + 1) ≠ 0 by omega, show 2 * t + 2 ≠ 0 by omega, ite_false]
    push_cast
    ring_nf
  · intro i hi
    have w802658 : i ≠ 0 := by rintro rfl; simp at hi
    have hodd : Odd (i + 2) := hi.add_even even_two
    simp [w289335, w802658, L.G_eq_zero_of_odd _ hodd]

theorem w838804 : w390926 := by
  intro L n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  set g := L.weierstrassPExcept 0 with hg
  have hg0 : AnalyticAt ℂ g 0 := L.analyticAt_weierstrassPExcept 0
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hg1 : AnalyticAt ℂ (deriv g) 0 := hA.deriv 0 (mem_of_mem_nhds hU)
  have hg2 : AnalyticAt ℂ (deriv (deriv g)) 0 := hA.deriv.deriv 0 (mem_of_mem_nhds hU)
  have hH := Filter.EventuallyEq.iteratedDeriv_eq (2 * (p + 2) + 2) (w338675 L :
    (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℂ))
  have hK : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) 0 := by fun_prop
  have hK1 : AnalyticAt ℂ (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2)) 0 := by
    fun_prop
  have hK2 : AnalyticAt ℂ (fun z ↦ 12 * g z) 0 := by fun_prop
  have w053404 : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2) 0 := by fun_prop
  have w156710 : AnalyticAt ℂ (fun z ↦ g z ^ 2) 0 := by fun_prop
  have w438255 : AnalyticAt ℂ (fun z ↦ 6 * g z ^ 2) 0 := by fun_prop
  have w223204 : iteratedDeriv (2 * (p + 2)) (deriv (deriv g)) 0 =
      iteratedDeriv (2 * (p + 2) + 1 + 1) g 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  rw [iteratedDeriv_const, iteratedDeriv_fun_sub hK1.contDiffAt hK2.contDiffAt,
    w151634 _ _ hK.contDiffAt, iteratedDeriv_const_mul _ hg0.contDiffAt,
    iteratedDeriv_fun_add w053404.contDiffAt contDiffAt_const,
    iteratedDeriv_fun_sub hg2.contDiffAt w438255.contDiffAt,
    iteratedDeriv_const_mul _ w156710.contDiffAt, iteratedDeriv_const, w223204,
    w790432 g (w289335 L) _ hg0.contDiffAt
      (w617798 L),
    w617798, w955842 L (p + 2) (by omega)] at hH
  simp only [w289335, show 2 * (p + 2) + 1 + 1 ≠ 0 by omega,
    show 2 * (p + 2) ≠ 0 by omega, ite_false, add_zero] at hH
  rw [show p + 2 + 2 = p + 4 by omega, show 2 * (p + 2) + 1 + 1 + 2 = 2 * (p + 4) by omega,
    show 2 * (p + 2) + 2 = 2 * (p + 2) + 1 + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ] at hH
  rw [show p + 4 - 2 = p + 2 by omega]
  have hF : ((2 * (p + 2))! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hC : (2 * ((2 * (p + 2))! : ℂ) * (2 * p + 6) * (2 * p + 5)) ≠ 0 := by
    have w911673 : (2 * p + 6 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 6 ≠ 0 by omega)
    have h5 : (2 * p + 5 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 5 ≠ 0 by omega)
    simp [hF, w911673, h5]
  apply mul_left_cancel₀ hC
  push_cast at hH ⊢
  linear_combination hH

end w387988
