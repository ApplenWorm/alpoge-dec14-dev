module
public import P.M21290

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic Polynomial Filter Topology
open scoped MatrixGroups

private noncomputable def w817701 (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24

private lemma w180970 (N : ℕ) :
    (w817701 ℤ N).map (Int.castRingHom ℂ) = w817701 ℂ N := by
  simp [w817701, Polynomial.map_prod]

private lemma w774978 {R : Type*} [CommRing R] {m : ℕ} {a b : R[X]}
    (ha : X ^ m ∣ a - 1) (hb : X ^ m ∣ b - 1) : X ^ m ∣ a * b - 1 := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hb a) ha

private lemma w336503 {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    (w817701 R N).coeff n = (w817701 R n).coeff n := by
  have hfac : ∀ i ∈ Finset.Ico n N, X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) ^ 24 - 1 := by
    intro i hi
    have h1 : X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) - 1 := by
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow X (by simp at hi; omega)
    have w777271 := sub_dvd_pow_sub_pow (1 - X ^ (i + 1) : R[X]) 1 24
    rw [one_pow] at w777271
    exact h1.trans w777271
  have htail : X ^ (n + 1) ∣ (∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1 :=
    Finset.prod_induction _ (fun p ↦ X ^ (n + 1) ∣ p - 1)
      (fun _ _ ha hb ↦ w774978 ha hb) (by simp) hfac
  have hsplit : w817701 R N = w817701 R n +
      w817701 R n * ((∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1) := by
    simp only [w817701, ← Finset.prod_range_mul_prod_Ico _ h]
    ring
  rw [hsplit, coeff_add, add_eq_left]
  obtain ⟨p, hp⟩ := dvd_mul_of_dvd_right htail (w817701 R n)
  simp [hp, coeff_X_pow_mul']

private lemma w191429 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) = fun x ↦ (derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply', Polynomial.deriv]

private lemma w602678 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) 0 = k.factorial * p.coeff k := by
  rw [w191429]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

private lemma w341650 :
    TendstoLocallyUniformlyOn (fun N q ↦ (w817701 ℂ N).eval q)
      (fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
  have w728137 : TendstoLocallyUniformlyOn (fun N q ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
      (fun q ↦ ∏' i, (1 - q ^ (i + 1))) atTop (Metric.ball (0 : ℂ) 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      |>.tendstoLocallyUniformlyOn_finsetRange
  have hcont := differentiableOn_tprod_one_sub_pow.continuousOn
  have w462571 : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun N q ↦ (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i, (1 - q ^ (i + 1))) ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    intro k
    induction k with
    | zero =>
      exact fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin,
        .of_forall fun _ _ _ ↦ by simpa using refl_mem_uniformity hu⟩
    | succ k ih =>
      simp only [pow_succ]
      exact ih.fun_mul₀ w728137 (hcont.pow k) hcont
  have w759487 : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) ↦ q) (fun q ↦ q) atTop
      (Metric.ball (0 : ℂ) 1) :=
    fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin, .of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩
  refine ((w759487.fun_mul₀ (w462571 24) continuousOn_id (hcont.pow 24)).congr fun N q _ ↦ ?_).congr_right
    fun q hq ↦ ?_
  · simp [w817701, eval_prod, Finset.prod_pow]
  · simp only
    rw [(multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

theorem w638583 (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 ModularForm.discriminant).coeff n = z := by
  refine ⟨(w817701 ℤ n).coeff n, ?_⟩
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hderiv : ∀ k N, DifferentiableOn ℂ
      (iteratedDeriv k fun q ↦ (w817701 ℂ N).eval q) (Metric.ball 0 1) := by
    intro k N
    rw [w191429]
    exact Polynomial.differentiableOn _
  have hlim : ∀ k, TendstoLocallyUniformlyOn
      (fun N ↦ iteratedDeriv k fun q ↦ (w817701 ℂ N).eval q)
      (iteratedDeriv k fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
    intro k
    induction k with
    | zero => simpa using w341650
    | succ k ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using
        ih.deriv (.of_forall (hderiv k)) Metric.isOpen_ball
  have hconst : Tendsto (fun N ↦ iteratedDeriv n (fun q ↦ (w817701 ℂ N).eval q) 0)
      atTop (𝓝 (n.factorial * (w817701 ℂ n).coeff n)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)
    dsimp only
    rw [w602678, w336503 hN]
  have heq : iteratedDeriv n (cuspFunction 1 ModularForm.discriminant) 0 =
      n.factorial * (w817701 ℂ n).coeff n := by
    rw [(discriminant_cuspFunction_eqOn.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds hmem)).iteratedDeriv_eq n]
    exact tendsto_nhds_unique ((hlim n).tendsto_at hmem) hconst
  rw [qExpansion_coeff, heq, ← w180970, coeff_map, eq_intCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end ModularForm
