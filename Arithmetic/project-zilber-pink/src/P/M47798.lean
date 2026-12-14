module
public import P.M25486

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Finset

variable {d : ℕ}

private def w431204 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def w649269 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ w431204 F s, v (s, r) * r ^ k

private theorem w441493 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ w431204 F s ↔ w588340 F s y = 0 := by
  rw [w431204, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem w817199 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(w431204 F s) = F.natDegree := by
  rw [w431204, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem w011404 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    w588340 F s y = ∏ r ∈ w431204 F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [w588340, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, w431204,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem w445883 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖w588340 F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ w431204 F s, ‖y - r‖ < ε := by
  by_contra w713276
  simp only [not_exists, not_and, not_lt] at w713276
  refine h.not_ge ?_
  rw [w011404 hF hs, norm_prod, ← w817199 hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) w713276

private theorem w908802 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : w588340 F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [w588340, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem w612528 (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2 := by
  simp_rw [w908802]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem w997354 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (w573381 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ w588340 F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (w649269 F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ w588340 F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with w697879
  have hg : ContinuousOn g C := w573381.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := w431204 F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have w018422 : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have w943180 : (s₀, a) ∈ C := ⟨hs₀, (w441493 hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, w578125⟩ := Metric.continuousWithinAt_iff.1 (hg _ w943180) _ w018422
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact w578125 hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, w311964, w665038⟩ := (h1.and (h2.and h3)).exists
  have w752278 : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖w588340 F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => w588340 F s a :=
      (w612528 F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖w588340 F s₀ a‖ < ε ^ n := by
      rw [(w441493 hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 w752278] with s hs w718680 hsn
  have w996161 := hsep s hs
  have w817126 := hsep s₀ hs₀
  choose! τ w866314 w002822 using fun a (ha : a ∈ R₀) =>
    w445883 hF w996161 hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra w713276
    have hlt := w665038 a ha b hb w713276
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [w002822 a ha, w002822 b hb]
    linarith
  have himage : R₀.image τ = w431204 F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact w866314 a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        w817199 hF w996161, hR₀, w817199 hF w817126]
  have hsum : w649269 F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [w649269, ← himage, Finset.sum_image hinj]
  have w435530 : w649269 F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have w220495 : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have w402071 : (s, τ a) ∈ C := ⟨hs, (w441493 hF s (τ a)).1 (w866314 a ha)⟩
    refine (w311964 a ha (s, τ a) w402071 ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 w718680) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact w002822 a ha
  rw [dist_eq_norm, hsum, w435530, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum w220495
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, w817199 hF w817126, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def w323061 (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem w093397 {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (w323061 D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (w323061 D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (w323061 D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem w424416 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (w432456 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → w588340 F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (w649269 F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (w323061 D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = w323061 D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ w431204 F s.1 := fun s =>
    (Finset.equivFinOfCardEq (w817199 hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have w649188 : ∀ i s, w588340 F s.1 (Y i s) = 0 := fun i s =>
    (w441493 hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, w093397]
      exact w649188 i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := w432456 (s.1, Y i s) s.2 (w649188 i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => w649269 F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [w649269, ← Finset.sum_coe_sort (w431204 F s.1)]
    exact ((σ s).sum_comp (fun r : w431204 F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have w012243 : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => w649269 F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, w022361, hP⟩ := w012243
  refine ⟨P, w022361, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, w093397] at h
  exact h

private theorem w632665 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have w098576 : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := w098576.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def w478021 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem w981963 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : w588340 (P * R) s y = w588340 P s y * w588340 R s y := by
  simp [w588340]

private theorem w281199 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : w588340 (P + R) s y = w588340 P s y + w588340 R s y := by
  simp [w588340]

private theorem w498576 (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    w588340 (Polynomial.C c) s y = eval s c := by
  simp [w588340]

private theorem w521098 (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : w588340 (∑ k ∈ t, P k) s y = ∑ k ∈ t, w588340 (P k) s y := by
  simp only [w588340, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem w324160 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : w588340 (w478021 F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [w478021, w521098]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [w981963, w498576]
    simp [w588340]
  · simp [w588340]

private theorem w133522 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ w431204 F s) :
    ∑ k ∈ range F.natDegree, w649269 F v k s * w588340 (w478021 F k) s y =
      v (s, y) * w588340 (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have w168253 : ∀ r, ∑ k ∈ range n, r ^ k * w588340 (w478021 F k) s y = cross r := by
    intro r
    simp_rw [w324160, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have w780468 : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, w780468, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = w588340 F s r - w588340 F s y := by
    intro r
    rw [w908802, w908802, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have w547274 : cross y = w588340 (Polynomial.derivative F) s y := by
    rw [w588340, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have w579418 : ∀ r ∈ w431204 F s, r ≠ y → cross r = 0 := by
    intro r hr w713276
    have h := hmul r
    rw [(w441493 hF s r).1 hr, (w441493 hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 w713276)
  calc ∑ k ∈ range n, w649269 F v k s * w588340 (w478021 F k) s y
      = ∑ r ∈ w431204 F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * w588340 (w478021 F k) s y := by
        simp_rw [w649269, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ w431204 F s, v (s, r) * cross r := by simp_rw [w168253]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr w713276 => by
        rw [w579418 r hr w713276, mul_zero]
    _ = v (s, y) * w588340 (Polynomial.derivative F) s y := by rw [w547274]

theorem w272720 : w972490 := by
  intro hbase d F D hF hirr hD hsep Q v hQ w432456 w573381
  obtain ⟨H, K, B, hB, hHK⟩ := w632665 hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → w649269 F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, w240754⟩ := w424416 hF hsep hQ w432456 k
    exact hbase d D P (w649269 F v k) hD hP w240754 (w997354 hF hsep w573381 k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * w478021 F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := w133522 hF v ((w441493 hF s y).2 hy)
  have h1 := congrArg (fun P => w588340 P s y) hHK
  simp only [w281199, w981963, w498576, hy, mul_zero, add_zero] at h1
  rw [← h1, w981963, w521098, mul_assoc, mul_comm (w588340 _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w981963, w498576, hc k s hs]

end w439130.w611278
