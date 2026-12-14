module
public import P.M11391
import P.M11308
import P.M25033
import P.M70666
import P.M82752
import P.M81992

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Complex Matrix

variable {g : ℕ}

private def w084173 (M : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * ∑ j, (k j : ℂ) / M * z j)

private def w909450 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private theorem w750209 (M : ℕ) (k : Fin g → ℤ) (z w : Fin g → ℂ) :
    w084173 M k (z + w) = w084173 M k z * w084173 M k w := by
  unfold w084173
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem w331362 (M : ℕ) (k : Fin g → ℤ) : w084173 M k 0 = 1 := by
  simp [w084173]

private theorem w779065 {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Fin g → ℝ) :
    w084173 M k (fun j => ((M * t j : ℝ) : ℂ)) =
      exp (2 * Real.pi * I * ((∑ j, (k j : ℝ) * t j : ℝ) : ℂ)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold w084173
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem w114879 {M : ℕ} (hM : 0 < M) (l : ℕ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p k : Fin g → ℤ) (z : Fin g → ℂ) :
    w909450 M τ p z ^ l * w084173 M k z =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        w084173 M (k - ((l * M ^ 2 : ℕ) : ℤ) • p) z := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold w909450 w084173
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have h : ∀ j, ((k j : ℂ) - (l * M ^ 2) * p j) / M * z j =
      (k j : ℂ) / M * z j - l * (M * p j * z j) := by
    intro j
    field_simp
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem w098851 {M j l : ℕ}
    {G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (w199084 g M) (j, l))
    (x : w935068 g M ⊕ w935068 g M → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (w199084 g M i).2 * x i) G = μ ^ l * eval x G := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (mem_support_iff.mp hd)
  have hl : ∑ i ∈ d.support, (w199084 g M i).2 * d i = l := by
    have h2 := congrArg Prod.snd hw
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hl]

private theorem w423368 {M j l : ℕ}
    {G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    (hG : G.IsWeightedHomogeneous (w199084 g M) (j, l))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) :
    w358264 M τ G (z + w778996 τ (fun j => (M : ℤ) * p j) 0) =
      w909450 M τ p z ^ l * w358264 M τ G z := by
  unfold w358264
  change eval (w698073 M τ _) G = w909450 M τ p z ^ l * eval (w698073 M τ z) G
  rw [← w098851 hG]
  congr 2
  funext i
  rcases i with c | c
  · simp [w698073, w199084]
  · simp only [w698073, w199084, Sum.elim_inr, pow_one]
    rw [w925158 g M τ z _ 0 c hτ]
    congr 1
    unfold w909450
    set n : ℤ := ∑ j, p j * ((c.2 j : ℕ) : ℤ) with hn
    have key : -(Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          fun j => z j + ((c.2 j : ℕ) : ℂ) / M) +
        2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) =
        (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) +
          ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have : IsEmpty (Fin g) := ⟨fun j => (c.2 j).elim0⟩
        simp [dotProduct, hn]
      · have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        simp only [dotProduct, hn]
        push_cast
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
          mul_add, Finset.sum_add_distrib]
        field_simp
        ring
    rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem w714224 (M : ℕ)
    (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w358264 M τ G z = eval (w644496 M τ z) G := by
  simp only [w358264]
  rfl

private theorem w287181 {M : ℕ} (hM : 0 < M)
    {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (n : w636089 m → Fin g → ℤ) :
    w940007 n = fun j => ((∑ s : w636089 m, if s.1.isRight then
      (M : ℤ) * n s j + ((w617845 s).1 j : ℕ) else 0 : ℤ) : ℚ) / M := by
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [w940007, Finset.sum_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [w870620]
    field_simp
  · simp

private theorem w976922 {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) {v : Fin g → ℚ}
    (w573381 : v ∉ Set.range fun k : Fin g → ℤ => fun j => (k j : ℚ) / M) :
    w855833 G A v = 0 := by
  unfold w855833
  refine Finset.sum_eq_zero fun m _ => ?_
  have : IsEmpty {n : w636089 m → Fin g → ℤ //
      w616436 n = A ∧ w940007 n = v} := by
    refine ⟨fun n => w573381 ⟨fun j => ∑ s : w636089 m, if s.1.isRight then
      (M : ℤ) * n.1 s j + ((w617845 s).1 j : ℕ) else 0, ?_⟩⟩
    exact (w287181 hM n.1).symm.trans n.2.2
  rw [w992656, tsum_empty, mul_zero]

private theorem w209612 {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ D : (Fin g → ℤ) → ℂ, ∀ z, Summable (fun k => ‖D k * w084173 M k z‖) ∧
      HasSum (fun k => D k * w084173 M k z) (w358264 M τ G z) := by
  classical
  have hE := fun z => w186832 g M w452150
    (w179030 g M) hM G τ z hτ
  let T : Matrix (Fin g) (Fin g) ℚ → ℂ := fun A =>
    exp (Real.pi * I * ∑ j, ∑ k, (A j k : ℂ) * τ j k)
  let d : (Fin g → ℚ) → ℂ := fun v => ∑' A, w855833 G A v * T A
  let φ : (Fin g → ℤ) → (Fin g → ℚ) := fun k j => (k j : ℚ) / M
  have hsplit : ∀ A v (w : Fin g → ℂ), w329949 A v τ w =
      T A * exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * w j) := by
    intro A v w
    simp only [w329949, T, ← Complex.exp_add]
  have w209224 : ∀ v, Summable fun A => w855833 G A v * T A := by
    intro v
    have h0 := ((Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)).summable_iff.mpr
      (hE 0).1).prod_factor v
    refine Summable.of_norm (h0.congr fun A => ?_)
    simp [hsplit]
  have hinj : Function.Injective φ := by
    intro k k' h
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    funext j
    have := congrFun h j
    simp only [φ, div_left_inj' hM', Int.cast_inj] at this
    exact this
  have w579418 : ∀ v ∉ Set.range φ, d v = 0 := by
    intro v w573381
    simp [d, w976922 hM G _ w573381]
  refine ⟨fun k => d (φ k), fun z => ?_⟩
  let F : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ := fun w294945 =>
    w855833 G w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z
  let ev : (Fin g → ℚ) → ℂ := fun v => exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * z j)
  have w070144 : HasSum (F ∘ Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ))
      (eval (w644496 M τ z) G) := (Equiv.prodComm _ _).hasSum_iff.mpr (hE z).2
  have w912555 : Summable ((fun w294945 => ‖F w294945‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) :=
    (Equiv.prodComm _ _).summable_iff.mpr (hE z).1
  have w423081 : ∀ v, HasSum (fun A => (F ∘ Equiv.prodComm (Fin g → ℚ)
      (Matrix (Fin g) (Fin g) ℚ)) (v, A)) (d v * ev v) := by
    intro v
    have := (w209224 v).hasSum.mul_right (ev v)
    convert this using 1
    funext A
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, F, hsplit, ev]
    ring
  have hsum : HasSum (fun v => d v * ev v) (eval (w644496 M τ z) G) :=
    w070144.prod_fiberwise w423081
  have hbound : ∀ v, ‖d v * ev v‖ ≤ ∑' A, ((fun w294945 => ‖F w294945‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) (v, A) := by
    intro v
    rw [← (w423081 v).tsum_eq]
    exact norm_tsum_le_tsum_norm (w912555.prod_factor v)
  have w401818 : Summable fun v => ‖d v * ev v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound w912555.prod
  have hcomp : ∀ k, d (φ k) * ev (φ k) = d (φ k) * w084173 M k z := by
    intro k
    simp only [ev, φ, w084173]
    push_cast
    rfl
  constructor
  · have := (hinj.summable_iff (f := fun v => ‖d v * ev v‖)
      (fun v w573381 => by simp [w579418 v w573381])).mpr w401818
    refine this.congr fun k => ?_
    simp only [Function.comp, hcomp]
  · rw [w714224]
    have := (hinj.hasSum_iff (f := fun v => d v * ev v)
      (fun v w573381 => by simp [w579418 v w573381])).mpr hsum
    refine this.congr_fun fun k => ?_
    simp only [Function.comp, hcomp]

private theorem w512395 (n : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, exp (2 * Real.pi * I * n * x) = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hn]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * n) = 1 := by
      convert exp_int_mul_two_pi_mul_I n using 2
      ring
    simp [h1]

private theorem w910919 (n : Fin g → ℤ) :
    ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) = if n = 0 then 1 else 0 := by
  have w728137 : ∀ x : Fin g → ℝ, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) =
      ∏ j, exp (2 * Real.pi * I * n j * x j) := by
    intro x
    rw [← Complex.exp_sum, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [w728137]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => exp (2 * Real.pi * I * n j * x))]
  simp_rw [w512395]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

private theorem w178442 {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ℂ}
    {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * w084173 M k z‖) ∧
      HasSum (fun k => D k * w084173 M k z) (f z))
    (m : Fin g → ℤ) : w124021 M f m = D m := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hDs : Summable fun k => ‖D k‖ := by
    simpa [w331362] using (hD 0).1
  have key : ∀ x : Fin g → ℝ, f (fun i => (M : ℂ) * x i) *
      exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i) =
      ∑' k, D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j) := by
    intro x
    rw [← ((hD fun i => (M : ℂ) * x i).2.mul_right
      (exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i))).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [w084173, mul_assoc, ← exp_add]
    congr 2
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ j, (k j : ℂ) / M * (M * x j) = k j * x j := fun j => by field_simp
    simp only [this]
    ring
  unfold w124021
  simp_rw [key]
  have w570746 : IsCompact (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hnorm : ∀ k (x : Fin g → ℝ),
      ‖D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j)‖ = ‖D k‖ := by
    intro k x
    have : 2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j =
        ((2 * Real.pi * ∑ j, ((k - m) j : ℝ) * x j : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, this, norm_exp_ofReal_mul_I, mul_one]
  rw [← integral_tsum_of_summable_integral_norm]
  · simp_rw [integral_const_mul, w910919, sub_eq_zero]
    simp
  · intro k
    exact ContinuousOn.integrableOn_compact w570746 (by fun_prop)
  · simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hDs.mul_left _

private theorem w172807 {M l : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * w084173 M k z‖) ∧
      HasSum (fun k => D k * w084173 M k z) (f z))
    (p : Fin g → ℤ)
    (hf : ∀ z, f (z + w778996 τ (fun j => (M : ℤ) * p j) 0) =
      w909450 M τ p z ^ l * f z)
    (k : Fin g → ℤ) :
    D k * w084173 M k (w778996 τ (fun j => (M : ℤ) * p j) 0) =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        D (k + ((l * M ^ 2 : ℕ) : ℤ) • p) := by
  classical
  set w := w778996 τ (fun j => (M : ℤ) * p j) 0 with hw
  set κ := exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) with hκ
  set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with hN
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight (N • p)
  have w881833 : Summable (fun k => ‖D k‖) := by
    simpa [w331362] using (hD 0).1
  have w669913 : Summable (fun k => ‖D (k + N • p)‖) :=
    (e.summable_iff.mpr w881833 : _)
  set c : (Fin g → ℤ) → ℂ := fun k => D k * w084173 M k w - κ * D (k + N • p) with hc
  have hcs : Summable (fun k => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hD w).1.add (w669913.mul_left ‖κ‖))
    calc ‖c k‖ ≤ ‖D k * w084173 M k w‖ + ‖κ * D (k + N • p)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul κ]
  have w819663 : ∀ x : Fin g → ℂ, HasSum (fun k => c k * w084173 M k x) 0 := by
    intro x
    have h1 : HasSum (fun k => D k * w084173 M k w * w084173 M k x) (f (x + w)) := by
      convert (hD (x + w)).2 using 1
      funext k
      rw [w750209]
      ring
    have h2 : HasSum (fun k => κ * D (k + N • p) * w084173 M k x) (f (x + w)) := by
      have h := (hD x).2.mul_left (w909450 M τ p x ^ l)
      rw [← hf x] at h
      have h' := (e.hasSum_iff).mpr h
      convert h' using 1
      funext k
      simp only [Function.comp_apply, e, Equiv.coe_addRight]
      rw [mul_left_comm, w114879 hM, add_sub_cancel_right]
      ring
    convert h1.sub h2 using 1
    · funext k
      simp only [hc]
      ring
    · simp
  have w579418 := w342018 (Fin g) c hcs (fun t => by
    convert w819663 (fun j => ((M * t j : ℝ) : ℂ)) using 1
    funext n
    rw [w779065 hM])
  have hk := congrFun w579418 k
  simp only [hc, Pi.zero_apply] at hk
  exact sub_eq_zero.mp hk

public theorem w624804 : w239375 := by
  intro g M j l G τ hM hl hG hτ hc
  obtain ⟨D, hD⟩ := w209612 hM G hτ
  have w639332 : ∀ m, w124021 M (w358264 M τ G) m = D m :=
    w178442 hM hD
  have hN : (0 : ℤ) < ((l * M ^ 2 : ℕ) : ℤ) := by
    have : 0 < l * M ^ 2 := Nat.mul_pos (by omega) (pow_pos hM 2)
    exact_mod_cast this
  have w046396 : ∀ k : Fin g → ℤ, (∀ i, 0 ≤ k i ∧ k i < ((l * M ^ 2 : ℕ) : ℤ)) → D k = 0 := by
    intro k hk
    have h := congrFun hc (fun i => ⟨(k i).toNat, by have := hk i; omega⟩)
    simp only [w865013, Pi.zero_apply] at h
    rw [← w639332 k, ← h]
    congr 1
    funext i
    simp [Int.toNat_of_nonneg (hk i).1]
  have w264725 : ∀ k, D k = 0 := by
    intro k
    set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with w902749
    have h := w172807 (l := l) hM hD (fun i => -(k i / N))
      (w423368 hG hτ.1 _) k
    rw [w046396 (k + N • fun i => -(k i / N)) (fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · have := Int.emod_nonneg (k i) hN.ne'
        rw [Int.emod_def] at this
        linarith
      · have := Int.emod_lt_of_pos (k i) hN
        rw [Int.emod_def] at this
        linarith)] at h
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by unfold w084173; exact exp_ne_zero _)
  funext z
  have h0 : HasSum (fun k => D k * w084173 M k z) 0 := by
    simp only [w264725, zero_mul]
    exact hasSum_zero
  exact (hD z).2.unique h0

end w439130.w611278
