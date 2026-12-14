import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.v728938
open w772194 (v506607 w142498)

theorem w640075 (s : v506607 1) : (fun _ => s 0) = s :=
  funext fun i => congrArg s (Subsingleton.elim 0 i)

theorem w273930 (s : v506607 1) : w142498 s = ‖s 0‖ ^ 2 := by
  simp [w142498]

theorem w287431 (Q : MvPolynomial (Fin 1) ℂ) : ∃ P : Polynomial ℂ, (Q ≠ 0 → P ≠ 0) ∧
    P.natDegree ≤ Q.totalDegree ∧ ∀ z : ℂ, MvPolynomial.eval (fun _ => z) Q = P.eval z := by
  refine ⟨MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) Q, (EmbeddingLike.map_ne_zero_iff).2, ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
    have w595136 : N ≠ 0 := by omega
    simpa [Finsupp.support_single _ w595136] using hN
  · induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Subsingleton.elim i default]

theorem w067503 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    {z : ℂ | MvPolynomial.eval (fun _ => z) Q = 0}.Finite := by
  obtain ⟨P, hP, -, h⟩ := w287431 Q
  simp only [h]
  exact Polynomial.finite_setOfPred_isRoot (hP hQ)

theorem w236005 (e : ℕ) (r : ℝ) : IsOpen (w940834 e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem w127132 (e : ℕ) {ρ r : ℝ} (h : ρ ≤ r) : w940834 e ρ ⊆ w940834 e r :=
  fun _ hs => ⟨hs.1, hs.2.trans_le h⟩

theorem w090159 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : w940834 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [he.ne'] using hr)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with s hs hs' using ⟨hs, hs'⟩

theorem w197668 {e : ℕ} (he : 0 < e) {A : Set ℂ} (hA : A ∈ 𝓝[≠] (0 : ℂ)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), w940834 e ρ ⊆ A := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hA
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hη e)] with ρ hρ s hs
  exact hsub ⟨mem_ball_zero_iff.2 ((pow_lt_pow_iff_left₀ (norm_nonneg s) hη.le he.ne').1 (hs.2.trans hρ.2)), hs.1⟩

theorem w661765 (β : Option ℂ) (e : ℕ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (w946858 β e) s := by
  cases β with
  | none => exact (differentiableAt_id.pow e).inv (pow_ne_zero e hs)
  | some b => exact (differentiableAt_id.pow e).const_add b

theorem w950975 (β : Option ℂ) {e : ℕ} (he : 0 < e) {s : ℂ} (hs : s ≠ 0) :
    deriv (w946858 β e) s ≠ 0 := by
  have h : (e : ℂ) * s ^ (e - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs)
  cases β with
  | none =>
    have hd : HasDerivAt (w946858 none e) _ s := (hasDerivAt_pow e s).inv (pow_ne_zero e hs)
    rw [hd.deriv]
    exact div_ne_zero (neg_ne_zero.2 h) (pow_ne_zero _ (pow_ne_zero e hs))
  | some b =>
    have hd : HasDerivAt (w946858 (some b) e) _ s := (hasDerivAt_pow e s).const_add b
    rwa [hd.deriv]

theorem w257319 (Q : MvPolynomial (Fin 1) ℂ) (β : Option ℂ) (e : ℕ) :
    MeromorphicAt (fun s => MvPolynomial.eval (fun _ => w946858 β e s) Q) 0 := by
  have h : MeromorphicAt (w946858 β e) 0 := by
    cases β with
    | none => exact ((MeromorphicAt.id 0).pow e).inv
    | some b => exact (MeromorphicAt.const b 0).add ((MeromorphicAt.id 0).pow e)
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using MeromorphicAt.const a 0
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul h

end w439130.w705092.v776857.v728938
