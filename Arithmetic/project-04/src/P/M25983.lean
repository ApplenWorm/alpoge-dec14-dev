import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

open MvPolynomial in
private theorem w459540 {ι : Type} (c z : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval z (aeval (fun i => C (c i) * X i) F) = eval (fun i => c i * z i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X]

open MvPolynomial in
private theorem w901117 {ι : Type} [Fintype ι] (c : ι → ℂ) (F : MvPolynomial ι ℂ) (e : ι →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) F).coeff e = (∏ i, c i ^ e i) * F.coeff e := by
  classical
  have w295639 : ∀ (d : ι →₀ ℕ) (a : ℂ),
      aeval (fun i => C (c i) * X i) (monomial d a) = monomial d ((∏ i, c i ^ d i) * a) := by
    intro d a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq, map_mul]
    ring
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp only [w295639, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

open MvPolynomial in
private theorem w867875 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0) : ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧
      ∀ z : ι → ℂ, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (fun i => z i ^ m) R = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  let c : (ι → rootsOfUnity m ℂ) → ι → ℂ := fun g i => ((g i : ℂˣ) : ℂ)
  have hc : ∀ g h i, c (g * h) i = c g i * c h i := fun g h i => by simp [c]
  set P : MvPolynomial ι ℂ := ∏ g : ι → rootsOfUnity m ℂ, aeval (fun i => C (c g i) * X i) Q with w799076
  have w830181 : ∀ z, eval z P = ∏ g : ι → rootsOfUnity m ℂ, eval (fun i => c g i * z i) Q := by
    intro z
    simp only [w799076, map_prod, w459540]
  have hP : P ≠ 0 := by
    rw [w799076, Finset.prod_ne_zero_iff]
    intro g _ hg
    apply hQ
    refine MvPolynomial.funext fun w => ?_
    have h0 := congrArg (eval fun i => (c g i)⁻¹ * w i) hg
    rw [w459540, map_zero] at h0
    have w713276 : ∀ i, c g i ≠ 0 := fun i => Units.ne_zero _
    simpa [mul_inv_cancel_left₀ (w713276 _)] using h0
  have hinv : ∀ h z, eval (fun i => c h i * z i) P = eval z P := by
    intro h z
    rw [w830181, w830181]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun g => by simp only [Equiv.coe_mulRight, hc, mul_assoc]
  have hdvd : ∀ e, P.coeff e ≠ 0 → ∀ i, m ∣ e i := by
    intro e he i
    have hSP : aeval (fun j => C (c (Pi.mulSingle i hω.toRootsOfUnity) j) * X j) P = P :=
      MvPolynomial.funext fun z => by rw [w459540]; exact hinv _ z
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hSP
    rw [w901117] at h1
    have w728137 : ∏ j, c (Pi.mulSingle i hω.toRootsOfUnity) j ^ e j = ω ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.mulSingle_eq_of_ne hj]
      · simp
    rw [w728137] at h1
    have w700684 : ω ^ e i = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
    exact (hω.pow_eq_one_iff_dvd _).mp w700684
  let w755921 : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / m) (Nat.zero_div m) e
  have w951415 : ∀ z, eval (fun i => z i ^ m) (∑ e ∈ P.support, monomial (w755921 e) (P.coeff e)) = eval z P := by
    intro z
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simpa [w755921] using Nat.mul_div_cancel' (hdvd e (mem_support_iff.mp he) i)
  refine ⟨∑ e ∈ P.support, monomial (w755921 e) (P.coeff e), fun hR => hP (MvPolynomial.funext fun z => ?_),
    fun z hz => ?_⟩
  · rw [← w951415, hR, map_zero, map_zero]
  · rw [w951415, w830181]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa [c] using hz)

private theorem w354388 {X ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (hm : 0 < m) (U : w166840 X n)
    (f g : ι → X → ℂ) (hfg : ∀ i, ∀ x ∈ U.Ω, f i x ^ m = g i x) (hg : U.Indep g 1) : U.Indep f 1 := by
  intro Q hQ
  obtain ⟨R, hR, w582426⟩ := w867875 hm hQ
  obtain ⟨x, hx, -, w593010⟩ := hg R hR
  refine ⟨x, hx, one_ne_zero, fun hQx => w593010 ?_⟩
  have h' : (fun i => (f i x / (1 : X → ℂ) x) ^ m) = fun i => g i x / (1 : X → ℂ) x := by
    funext i
    simp [hfg i x hx]
  rw [← h']
  exact w582426 _ hQx

private theorem w010836 {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (t : κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, t i) ^ m ≤ (Fintype.card κ : ℝ) ^ (m - 1) * ∑ i, t i ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ht i) k

theorem w871211 : w042704 := by
  intro w727006 w118515 w562060 w114024 star n d μ m E X _ U y b L hE hU hy w418712 hL hμ hm hroots η hη
  obtain ⟨w724196, -, w963259, -⟩ := w727006.w998366 _ _ U hU.1
  have w432456 : ∀ j, ∃ r : X → ℂ, U.w418478 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, w963259 _ _ (w724196 0) fun x _ => by simp, fun x _ => ?_⟩
      simp [(hy.2.1 x).2.1, hm.ne']
    · obtain ⟨r, hr, hrx⟩ := hroots j 0 hj
      exact ⟨r, hr, fun x hx => by rw [hrx x hx, (hy.2.1 x).2.1, sub_zero]⟩
  choose r w921957 w399598 using w432456
  let W : Option (Fin (d + 2)) → X → ℂ := fun o => o.elim 1 r
  have w232779 : ∀ o, U.w418478 (W o) := by
    rintro (_ | j)
    · exact w963259 _ _ (w724196 1) fun x _ => by simp [W]
    · exact w921957 j
  have w806756 : U.Indep (W ∘ fun i => some (b i)) (W none) :=
    w354388 hm U (fun i => r (b i)) (fun i x => y x (b i)) (fun i x hx => w399598 (b i) x hx) w418712
  obtain ⟨V, J, h, C, hV, w146983, w223575⟩ :=
    w727006.w265628 (n + 1) X U (Option (Fin (d + 2))) W none (fun i => some (b i)) hU w232779 w806756
  obtain ⟨w569618, w810764, -, w096861⟩ := w727006.change (n + 1) X U V J hU hV
  obtain ⟨hψ, -, -, w051145, hcover, -⟩ := w114024 (n + 1) d X U y hU.1 hy
  obtain ⟨B, B', hB, hB', w458691⟩ := hL
  have hLU : U.w021741 L := w458691 ▸ Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have w833823 : V.w021741 L := w458691 ▸ Submodule.sub_mem _ (Submodule.subset_span (w810764 B hB))
    (Submodule.subset_span (w810764 B' hB'))
  have w465502 : U.w021741 (v034202 y) := Submodule.subset_span hψ
  have w251723 : V.w021741 (v034202 y) := Submodule.subset_span (w810764 _ hψ)
  have w536571 : V.w021741 V.α := Submodule.subset_span (w727006.w998366 _ _ V w569618.1).2.2.2.2.2.2.1
  have w466425 : V.w618655 (v034202 y - (m : ℝ) • V.α) := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨h₀, -, w691811, -⟩ := hV.2.2.1
    have w938110 : V.w750543 h := (hV.2.2.2.1 h w146983).1
    have hsub : V.Ω ⊆ U.Ω := fun x hx => by rw [w691811] at hx; exact hx.1
    refine ⟨1, one_pos, V.Ω.indicator fun x => h x ^ m, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _,
      2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1), fun x hx => ?_⟩, fun h0 => ?_⟩
    · refine ((w938110 O σ hσ).pow m).congr fun ξ hξ => ?_
      simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
    · obtain ⟨-, -, w800715⟩ := w223575 x hx
      have hxU := hsub hx
      have w405181 : v728589 W x = ∑ o, ‖W o x‖ ^ 2 := rfl
      have w848846 : 0 ≤ w142498 (V.p x) := Finset.sum_nonneg fun _ _ => by positivity
      set D := 1 + w142498 (V.p x) with hD
      have hD0 : 0 < D := by linarith
      set N := w142498 (y x) with hN
      have w127291 : N = ∑ j, ‖y x j‖ ^ 2 := rfl
      have hN1 : 1 ≤ N := by
        have := Finset.single_le_sum (f := fun j => ‖y x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ 1)
        simpa [← w127291, (hy.2.1 x).2.2] using this
      have hS0 : 0 ≤ v728589 W x := by rw [w405181]; exact Finset.sum_nonneg fun _ _ => by positivity
      have w898539 : v728589 W x ^ m ≤ (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N) := by
        rw [w405181]
        refine (w010836 hm (fun o => ‖W o x‖ ^ 2) fun _ => by positivity).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Fintype.sum_option]
        have hr : ∑ j, (‖W (some j) x‖ ^ 2) ^ m = N := by
          rw [w127291]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, ← norm_pow]
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (w399598 j x hxU)
        have w537358 : (‖W none x‖ ^ 2) ^ m = 1 := by simp [W]
        rw [hr, w537358]
        linarith
      have w354342 : Real.exp (v034202 y x - (m : ℝ) * V.α x) = N / D ^ m := by
        simp only [v034202, w166840.α]
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log hD0]
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [w354342, indicator_of_mem hx, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_div_assoc,
        le_div_iff₀ (pow_pos hD0 m)]
      calc (‖h x‖ ^ 2) ^ m * D ^ m = (‖h x‖ ^ 2 * D) ^ m := (mul_pow _ _ _).symm
        _ ≤ (|C| * v728589 W x) ^ m :=
          pow_le_pow_left₀ (by positivity) (w800715.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)) m
        _ = |C| ^ m * v728589 W x ^ m := mul_pow _ _ _
        _ ≤ |C| ^ m * ((Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N)) :=
          mul_le_mul_of_nonneg_left w898539 (by positivity)
        _ = 2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * N := by ring
    · have := congrFun h0 x₀
      simp [indicator_of_mem hx₀, (w223575 x₀ hx₀).1] at this
  have w345049 : V.w021741 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • V.α) :=
    Submodule.add_mem _ (Submodule.sub_mem _ w833823 (Submodule.smul_mem _ _ w251723)) (Submodule.smul_mem _ _ w536571)
  have w458117 : U.w021741 (L - (1 / 2 - (μ + 1) / m : ℝ) • v034202 y) :=
    Submodule.sub_mem _ hLU (Submodule.smul_mem _ _ w465502)
  have hvol : V.w907786 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • V.α) ≤ U.w907786 (L - (1 / 2 - (μ + 1) / m : ℝ) • v034202 y) := by
    have hmono := (w118515 n X V _ w569618 w345049).2.2.2.1 _ (Submodule.sub_mem _ w251723 (Submodule.smul_mem _ _ w536571)) w466425
      ((μ + 1) / m) (by positivity)
    rw [← (w562060 n X U V J _ hU hV w458117).1]
    convert hmono using 2
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have w254445 := star n d μ E X V y L hE w569618 (w051145 V J hV) ⟨B, B', w810764 B hB, w810764 B' hB', w458691⟩ hμ η hη
  filter_upwards [w254445] with j hj
  obtain ⟨w684597, w814771⟩ := hcover (E j)
  have w498088 : ContinuousOn (L ∘ (E j).proj y) ((E j).proj y ⁻¹' U.Ω) :=
    ((w727006.w998366 _ _ U hU.1).2.2.2.2.2.2.2.2 L hLU).1.comp w684597.continuousOn fun z hz => hz
  have hdim := ((w096861 _ _ _ w814771).2.2.2.2 _ w498088).2.2.2
  rw [← hdim]
  refine hj.trans ?_
  gcongr

end w439130.w705092.v262492
