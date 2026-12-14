module
public import P.M81803

public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Filter Topology Set Metric Real

private theorem w685516 {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A : ℝ} {e : ℕ} (hb : ∀ z, ‖g z‖ ≤ A * (1 + ‖z‖) ^ e) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧ ∀ z, g z = p.eval z := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hb 0)
  have hP1 := hg.hasFPowerSeriesOnBall 0 (R := 1) one_pos
  set P := cauchyPowerSeries g 0 1 with hP
  have w579418 : ∀ n, e < n → P n = 0 := by
    intro n hn
    have hbound : ∀ r : ℝ, 1 ≤ r → ‖P n‖ * r ≤ A * 2 ^ e := by
      intro r hr
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have w221876 : (0 : NNReal) < r.toNNReal := Real.toNNReal_pos.2 hr0
      have w599816 : ((r.toNNReal : NNReal) : ℝ) = r := Real.coe_toNNReal _ hr0.le
      have heq : P = cauchyPowerSeries g 0 r.toNNReal :=
        hP1.hasFPowerSeriesAt.eq_formalMultilinearSeries
          (hg.hasFPowerSeriesOnBall 0 w221876).hasFPowerSeriesAt
      have h1 := norm_cauchyPowerSeries_le g 0 r.toNNReal n
      rw [w599816] at h1
      have hint : (∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 r θ)‖) ≤ 2 * π * (A * (1 + r) ^ e) := by
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := 0) (b := 2 * π) (C := A * (1 + r) ^ e)
          (f := fun θ => ‖g (circleMap 0 r θ)‖) (fun θ _ => by
            simpa [norm_circleMap_zero, abs_of_nonneg hr0.le] using hb (circleMap 0 r θ))
        rw [sub_zero, abs_of_pos Real.two_pi_pos] at h2
        linarith [Real.le_norm_self (∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 r θ)‖)]
      have w462571 : 0 < r ^ n := pow_pos hr0 n
      have h3 : ‖P n‖ * r ^ n ≤ A * (1 + r) ^ e := by
        rw [heq, w599816]
        have h4 : ‖cauchyPowerSeries g 0 r n‖ ≤ A * (1 + r) ^ e * (r ^ n)⁻¹ := by
          refine h1.trans ?_
          rw [abs_of_pos hr0, inv_pow]
          have w376869 : (2 * π)⁻¹ * (∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 r θ)‖) ≤
              A * (1 + r) ^ e := by
            calc (2 * π)⁻¹ * (∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 r θ)‖)
                ≤ (2 * π)⁻¹ * (2 * π * (A * (1 + r) ^ e)) :=
                  mul_le_mul_of_nonneg_left hint (by positivity)
              _ = A * (1 + r) ^ e := by field_simp
          exact mul_le_mul_of_nonneg_right w376869 (by positivity)
        calc ‖cauchyPowerSeries g 0 r n‖ * r ^ n
            ≤ A * (1 + r) ^ e * (r ^ n)⁻¹ * r ^ n := by gcongr
          _ = A * (1 + r) ^ e := by field_simp
      have h5 : (1 + r) ^ e ≤ 2 ^ e * r ^ e := by
        rw [← mul_pow]; gcongr; linarith
      have w911673 : r ^ e * r ≤ r ^ n := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hr hn
      have h7 : ‖P n‖ * r * r ^ e ≤ A * 2 ^ e * r ^ e := by
        calc ‖P n‖ * r * r ^ e = ‖P n‖ * (r ^ e * r) := by ring
          _ ≤ ‖P n‖ * r ^ n := by gcongr
          _ ≤ A * (1 + r) ^ e := h3
          _ ≤ A * (2 ^ e * r ^ e) := by gcongr
          _ = A * 2 ^ e * r ^ e := by ring
      exact le_of_mul_le_mul_right h7 (pow_pos hr0 e)
    by_contra w713276
    have hpos : 0 < ‖P n‖ := norm_pos_iff.2 w713276
    have hK : 0 ≤ A * 2 ^ e := by positivity
    have := hbound (A * 2 ^ e / ‖P n‖ + 1) (by have := div_nonneg hK hpos.le; linarith)
    rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at this
    linarith
  refine ⟨∑ n ∈ Finset.range (e + 1), Polynomial.C (P.coeff n) * Polynomial.X ^ n, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  · intro z
    have hs := hP1.hasSum (y := z) (by simp)
    have hs' : HasSum (fun n => P n (fun _ => z))
        (∑ n ∈ Finset.range (e + 1), P n (fun _ => z)) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by
        rw [w579418 n (by simpa using hn)]; rfl
    rw [zero_add] at hs
    rw [hs.unique hs', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

private theorem w643621 (B : Finset ℂ) :
    ∀ f : ℂ → ℂ, (∀ z ∉ B, DifferentiableAt ℂ f z) →
      (∀ b ∈ B, ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] b, z ∉ B → ‖f z‖ ≤ M) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∉ B, g z = f z := by
  classical
  induction B using Finset.induction_on with
  | empty => exact fun f hf _ => ⟨f, fun z => hf z (by simp), fun _ _ => rfl⟩
  | insert b B w224255 ih =>
    intro f hf hM
    obtain ⟨M, hMb⟩ := hM b (Finset.mem_insert_self b B)
    set f₁ := Function.update f b (limUnder (𝓝[≠] b) f) with hf₁
    have hBc : (↑B : Set ℂ)ᶜ ∈ 𝓝 b :=
      B.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using w224255)
    have hS : {z | z ≠ b → z ∉ insert b B → ‖f z‖ ≤ M} ∈ 𝓝 b := eventually_nhdsWithin_iff.1 hMb
    set S := {z | z ≠ b → z ∉ insert b B → ‖f z‖ ≤ M} ∩ (↑B : Set ℂ)ᶜ with w677583
    have hs : S ∈ 𝓝 b := inter_mem hS hBc
    have hmem : ∀ z ∈ S \ {b}, z ∉ insert b B := fun z hz => by
      have w552476 : z ∉ B := by simpa using hz.1.2
      simp [show z ≠ b from hz.2, w552476]
    have hd : DifferentiableOn ℂ f (S \ {b}) := fun z hz =>
      (hf z (hmem z hz)).differentiableWithinAt
    have w700477 : BddAbove (norm ∘ f '' (S \ {b})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1.1 hz.2 (hmem z hz)
    have hdb : DifferentiableAt ℂ f₁ b :=
      (Complex.differentiableOn_update_limUnder_of_bddAbove hs hd w700477).differentiableAt hs
    have w649790 : ∀ z ∉ B, DifferentiableAt ℂ f₁ z := by
      intro z hz
      by_cases hzb : z = b
      · rw [hzb]; exact hdb
      · have heq : f₁ =ᶠ[𝓝 z] f := by
          filter_upwards [eventually_ne_nhds hzb] with w hw
          rw [hf₁, Function.update_of_ne hw]
        exact (hf z (by simp [hzb, hz])).congr_of_eventuallyEq heq
    have hM₁ : ∀ b' ∈ B, ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] b', z ∉ B → ‖f₁ z‖ ≤ M := by
      intro b' hb'
      obtain ⟨M', hM'⟩ := hM b' (Finset.mem_insert_of_mem hb')
      have w713276 : b' ≠ b := fun h => w224255 (h ▸ hb')
      refine ⟨M', ?_⟩
      filter_upwards [hM', nhdsWithin_le_nhds (eventually_ne_nhds w713276)] with z h1 h2 w552476
      rw [hf₁, Function.update_of_ne h2]
      exact h1 (by simp [h2, w552476])
    obtain ⟨g, hg, hgf⟩ := ih f₁ w649790 hM₁
    refine ⟨g, hg, fun z hz => ?_⟩
    have hzb : z ≠ b := fun h => hz (h ▸ Finset.mem_insert_self b B)
    have w552476 : z ∉ B := fun h => hz (Finset.mem_insert_of_mem h)
    rw [hgf z w552476, hf₁, Function.update_of_ne hzb]

private theorem w713817 {f : ℂ → ℂ} {B : Finset ℂ} {A : ℝ}
    {e : ℕ} (hA : 0 ≤ A) (hf : ∀ z ∉ B, DifferentiableAt ℂ f z)
    (hb : ∀ z ∉ B, ‖f z‖ ≤ A * (1 + ‖z‖) ^ e) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧ ∀ z ∉ B, f z = p.eval z := by
  obtain ⟨g, hg, hgf⟩ := w643621 B f hf fun b _ =>
    ⟨A * (2 + ‖b‖) ^ e, by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds b one_pos)] with z hz w552476
      refine (hb z w552476).trans ?_
      have h1 := mem_ball_iff_norm.1 hz
      have h2 := norm_sub_norm_le z b
      have h3 : 1 + ‖z‖ ≤ 2 + ‖b‖ := by linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 e) hA⟩
  have w005232 : IsClosed {z : ℂ | ‖g z‖ ≤ A * (1 + ‖z‖) ^ e} :=
    isClosed_le (continuous_norm.comp hg.continuous)
      (continuous_const.mul ((continuous_const.add continuous_norm).pow e))
  have hsub : closure ((univ : Set ℂ) \ ↑B) ⊆ {z : ℂ | ‖g z‖ ≤ A * (1 + ‖z‖) ^ e} :=
    closure_minimal (fun w hw => by
      have hwB : w ∉ B := by simpa using hw
      simpa [hgf w hwB] using hb w hwB) w005232
  have hgb : ∀ z, ‖g z‖ ≤ A * (1 + ‖z‖) ^ e := fun z =>
    hsub (by rw [(dense_univ.sdiff_finset B).closure_eq]; exact mem_univ z)
  obtain ⟨p, hp, hpg⟩ := w685516 hg hgb
  exact ⟨p, hp, fun z hz => (hgf z hz).symm.trans (hpg z)⟩

private def w221686 {d : ℕ} (F : MvPolynomial (Fin d) ℂ) (s v : Fin d → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval (fun j => Polynomial.C (s j) + Polynomial.C (v j) * Polynomial.X) F

private theorem w494903 {d : ℕ} (F : MvPolynomial (Fin d) ℂ) (s v : Fin d → ℂ)
    (z : ℂ) : (w221686 F s v).eval z = eval (s + z • v) F := by
  unfold w221686
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hp, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem w293007 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {q : (Fin d → ℂ) → ℂ} {e : ℕ} {C : ℝ}
    (hd : ∀ s v : Fin d → ℂ, eval s D ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => q (s + z • v)) 0)
    (hb : ∀ s : Fin d → ℂ, eval s D ≠ 0 → ‖q s‖ ≤ C * (1 + ‖s‖) ^ e)
    {s : Fin d → ℂ} (hs : eval s D ≠ 0) (v : Fin d → ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧
      ∀ z : ℂ, eval (s + z • v) D ≠ 0 → q (s + z • v) = p.eval z := by
  classical
  set L := w221686 D s v with hL
  have w262360 : L ≠ 0 := by
    intro h
    apply hs
    have h0 := w494903 D s v 0
    rw [zero_smul, add_zero, ← hL, h, Polynomial.eval_zero] at h0
    exact h0.symm
  have w597214 : ∀ z, z ∉ L.roots.toFinset ↔ eval (s + z • v) D ≠ 0 := by
    intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots w262360, Polynomial.IsRoot.def, hL,
      w494903]
  have hC : 0 ≤ C := by
    have h1 := hb s hs
    have h2 : 0 < (1 + ‖s‖) ^ e := by positivity
    by_contra hneg
    have h3 : C * (1 + ‖s‖) ^ e < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith [norm_nonneg (q s)]
  obtain ⟨p, hp, hpq⟩ := w713817
    (f := fun z => q (s + z • v)) (B := L.roots.toFinset) (A := C * (1 + ‖s‖ + ‖v‖) ^ e) (e := e)
    (by positivity)
    (fun z hz => by
      have h := hd (s + z • v) v ((w597214 z).1 hz)
      have hcomp : (fun w : ℂ => q (s + w • v)) =
          (fun u : ℂ => q ((s + z • v) + u • v)) ∘ (fun w : ℂ => w - z) := by
        funext w
        simp only [Function.comp]
        congr 1
        rw [sub_smul]
        abel
      rw [hcomp]
      have h' : DifferentiableAt ℂ (fun u : ℂ => q ((s + z • v) + u • v))
          (z - z) := by rw [sub_self]; exact h
      exact DifferentiableAt.comp (g := fun u : ℂ => q ((s + z • v) + u • v))
        (f := fun w : ℂ => w - z) z h' (differentiableAt_id.sub_const z))
    (fun z hz => by
      have h := hb (s + z • v) ((w597214 z).1 hz)
      refine h.trans ?_
      have hn : ‖s + z • v‖ ≤ ‖s‖ + ‖z‖ * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul])
      have hk : 1 + ‖s + z • v‖ ≤ (1 + ‖s‖ + ‖v‖) * (1 + ‖z‖) := by
        nlinarith [norm_nonneg s, norm_nonneg v, norm_nonneg z]
      calc C * (1 + ‖s + z • v‖) ^ e ≤ C * ((1 + ‖s‖ + ‖v‖) * (1 + ‖z‖)) ^ e :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk e) hC
        _ = C * (1 + ‖s‖ + ‖v‖) ^ e * (1 + ‖z‖) ^ e := by rw [mul_pow, mul_assoc])
  exact ⟨p, hp, fun z hz => hpq z ((w597214 z).2 hz)⟩

private theorem w690075 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {q : (Fin d → ℂ) → ℂ} {e : ℕ} {C : ℝ}
    (hd : ∀ s v : Fin d → ℂ, eval s D ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => q (s + z • v)) 0)
    (hb : ∀ s : Fin d → ℂ, eval s D ≠ 0 → ‖q s‖ ≤ C * (1 + ‖s‖) ^ e)
    {s : Fin d → ℂ} (hs : eval s D ≠ 0) (i : Fin d) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧ ∀ τ : ℂ, eval (Function.update s i τ) D ≠ 0 →
      q (Function.update s i τ) = p.eval τ := by
  classical
  obtain ⟨p, hp, hpq⟩ := w293007 hd hb hs (Pi.single i 1)
  have w500772 : ∀ τ, Function.update s i τ = s + (τ - s i) • Pi.single i 1 := by
    intro τ
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨p.comp (Polynomial.X - Polynomial.C (s i)), ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact hp
  · rw [w500772] at hτ ⊢
    rw [hpq _ hτ, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]

private theorem w792426 {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (b : Polynomial ℂ) :
    eval x (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ) b) = b.eval (x i) := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private def w707017 {n : ℕ} (E : MvPolynomial (Fin (n + 1)) ℂ) (t : ℂ) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval (MvPolynomial.C t) (finSuccEquiv ℂ n E)

private theorem w871122 {n : ℕ} (E : MvPolynomial (Fin (n + 1)) ℂ) (t : ℂ)
    (s' : Fin n → ℂ) : eval s' (w707017 E t) = eval (Fin.cons t s' : Fin (n + 1) → ℂ) E := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_map, w707017, ← Polynomial.eval₂_at_apply,
    MvPolynomial.eval_C]

private theorem w553893 (e : ℕ) :
    ∀ (n : ℕ) (E : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ), E ≠ 0 →
      (∀ s, eval s E ≠ 0 → ∀ i, ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧
        ∀ τ, eval (Function.update s i τ) E ≠ 0 → f (Function.update s i τ) = p.eval τ) →
      ∃ R E' : MvPolynomial (Fin n) ℂ, E' ≠ 0 ∧ ∀ s, eval s E' ≠ 0 → f s = eval s R := by
  classical
  intro n
  induction n with
  | zero =>
    intro E f _ _
    exact ⟨MvPolynomial.C (f 0), 1, one_ne_zero, fun s _ => by
      rw [Subsingleton.elim s 0, eval_C]⟩
  | succ n ih =>
    intro E f hE hf
    set Φ := finSuccEquiv ℂ n E with hΦ
    have w120671 : Φ ≠ 0 := fun h =>
      hE ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
    have w373821 : {t : ℂ | w707017 E t = 0}.Finite := by
      refine ((Φ.roots.toFinset.finite_toSet).preimage
        (MvPolynomial.C_injective (Fin n) ℂ).injOn).subset fun t ht => ?_
      simp only [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots w120671, Polynomial.IsRoot.def]
      exact ht
    obtain ⟨T, hT, hTcard⟩ := w373821.infinite_compl.exists_subset_card_eq (e + 1)
    have w767501 : ∀ t ∈ T, w707017 E t ≠ 0 := fun t ht => hT ht
    have hsub : ∀ t : ℂ, ∃ R E' : MvPolynomial (Fin n) ℂ, w707017 E t ≠ 0 →
        E' ≠ 0 ∧ ∀ s', eval s' E' ≠ 0 → f (Fin.cons t s') = eval s' R := by
      intro t
      by_cases ht : w707017 E t = 0
      · exact ⟨0, 0, fun h => (h ht).elim⟩
      · obtain ⟨R, E', w745764, hR⟩ := ih (w707017 E t) (fun s' => f (Fin.cons t s')) ht
          (fun s' hs' i => by
            rw [w871122] at hs'
            obtain ⟨p, hp, hpq⟩ := hf (Fin.cons t s') hs' i.succ
            refine ⟨p, hp, fun τ hτ => ?_⟩
            rw [w871122, Fin.cons_update] at hτ
            show f (Fin.cons t (Function.update s' i τ)) = p.eval τ
            rw [Fin.cons_update]
            exact hpq τ hτ)
        exact ⟨R, E', fun _ => ⟨w745764, hR⟩⟩
    choose R E' hRE using hsub
    refine ⟨∑ t ∈ T, rename Fin.succ (R t) *
        Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) ℂ) (Lagrange.basis T id t),
      E * ((∏ t ∈ T, rename Fin.succ (E' t)) * ∏ t ∈ T, rename Fin.succ (w707017 E t)),
      ?_, ?_⟩
    · have w994600 : ∀ P : MvPolynomial (Fin n) ℂ, P ≠ 0 → rename Fin.succ P ≠ 0 := fun P hP h =>
        hP (rename_injective _ (Fin.succ_injective n) (h.trans (map_zero _).symm))
      refine mul_ne_zero hE (mul_ne_zero ?_ ?_)
      · exact Finset.prod_ne_zero_iff.2 fun t ht => w994600 _ ((hRE t (w767501 t ht)).1)
      · exact Finset.prod_ne_zero_iff.2 fun t ht => w994600 _ (w767501 t ht)
    · intro s hs
      simp only [map_mul, map_prod, eval_rename] at hs
      obtain ⟨w036893, w344415⟩ := mul_ne_zero_iff.1 hs
      obtain ⟨w442657, hsS⟩ := mul_ne_zero_iff.1 w344415
      have w402145 : ∀ t ∈ T, eval (Fin.tail s) (E' t) ≠ 0 := fun t ht =>
        Finset.prod_ne_zero_iff.1 w442657 t ht
      have w961691 : ∀ t ∈ T, eval (Fin.tail s) (w707017 E t) ≠ 0 := fun t ht =>
        Finset.prod_ne_zero_iff.1 hsS t ht
      obtain ⟨p, hp, hpq⟩ := hf s w036893 0
      have w500772 : ∀ τ, Function.update s 0 τ = Fin.cons τ (Fin.tail s) := by
        intro τ
        have h := Fin.update_cons_zero (x := s 0) (p := Fin.tail s) (z := τ)
        rwa [Fin.cons_self_tail] at h
      have w925635 : ∀ t ∈ T, p.eval (id t) = eval (Fin.tail s) (R t) := by
        intro t ht
        have h1 := w961691 t ht
        rw [w871122, ← w500772] at h1
        rw [id, ← hpq t h1, w500772]
        exact (hRE t (w767501 t ht)).2 _ (w402145 t ht)
      have w795580 : p.degree < T.card := by
        rw [hTcard]
        exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
      have hpI := Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) w795580 w925635
      have w596599 : f s = p.eval (s 0) := by
        have h := hpq (s 0) (by rw [Function.update_eq_self]; exact w036893)
        rwa [Function.update_eq_self] at h
      rw [w596599, hpI, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, eval_rename, w792426]
      rfl

theorem w064038 : w254761 := by
  intro d D q e C hD _ hdiff hbound
  obtain ⟨R, E', w745764, hR⟩ := w553893 e d D q hD
    fun s hs i => w690075 hdiff hbound hs i
  refine ⟨R, fun s hs => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, eval w E' ≠ 0 := by
    by_contra h
    exact w745764 (MvPolynomial.funext fun x => by
      rw [map_zero]
      exact not_not.1 fun hx => h ⟨x, hx⟩)
  obtain ⟨p, -, hp⟩ := w293007 hdiff hbound hs (w - s)
  have w831488 : w221686 E' s (w - s) ≠ 0 := by
    intro h
    have h1 := w494903 E' s (w - s) 1
    rw [h, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
    exact hw h1.symm
  have hL2 : w221686 D s (w - s) ≠ 0 := by
    intro h
    have h0 := w494903 D s (w - s) 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at h0
    exact hs h0.symm
  set Z := (w221686 E' s (w - s) * w221686 D s (w - s)).roots.toFinset
  have w926297 : ∀ z ∉ Z, eval (s + z • (w - s)) E' ≠ 0 ∧ eval (s + z • (w - s)) D ≠ 0 := by
    intro z hz
    simp only [Z, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero w831488 hL2),
      Polynomial.IsRoot.def, Polynomial.eval_mul, w494903, mul_eq_zero, not_or] at hz
    exact hz
  have w718960 : p = w221686 R s (w - s) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Z.finite_toSet.infinite_compl.mono fun z hz => ?_)
    have hz' : z ∉ Z := hz
    obtain ⟨h1, h2⟩ := w926297 z hz'
    show p.eval z = (w221686 R s (w - s)).eval z
    rw [w494903, ← hp z h2, hR _ h1]
  have h0 := hp 0 (by rwa [zero_smul, add_zero])
  rw [zero_smul, add_zero] at h0
  rw [h0, w718960, w494903, zero_smul, add_zero]

end w439130.w611278
