import P.M42263

noncomputable section

namespace w439130.w285463



namespace w321270

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w369815 (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def w934739 (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def w597018 (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem w020923 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (w369815 t y) = w934739 σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [w369815, w934739, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [w369815, w934739]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨w588463, c1, h1, e1⟩ := hp
    obtain ⟨w678882, c2, h2, e2⟩ := hq
    refine ⟨C c2 * w588463 + C c1 * w678882, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem w424925 (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ w369815 t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have w000881 : w369815 t w R = 0 := by
    have : w369815 t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, w000881, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem v413367 (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ w369815 t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → w369815 t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, w221876, hR, -⟩ := w424925 t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ w369815 t y h = 0 ∧ h.natDegree = n := ⟨_, R, w221876, hR, rfl⟩
  obtain ⟨Q, w307765, hQ, w398051⟩ := Nat.find_spec hex
  exact ⟨Q, w307765, hQ, fun h h0 he => w398051 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem w160012 [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (w307765 : Q ≠ 0)
    (hQ : w369815 t y Q = 0) (w159613 : ∀ h : F[X][X], h ≠ 0 → w369815 t y h = 0 → Q.natDegree ≤ h.natDegree) :
    w369815 t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ w307765
    apply ht
    refine ⟨Q.coeff 0, fun h => w307765 (by rw [h, C_0]), ?_⟩
    simpa [w369815, aeval_def] using hQ
  have w579870 : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (w159613 _ w579870 hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (w307765 : Q ≠ 0) (hQ : w369815 t y Q = 0)
    (w159613 : ∀ h : F[X][X], h ≠ 0 → w369815 t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : w597018 σ z) (w662433 : w934739 σ z w Q = 0) (h : F[X][X]) (he : w369815 t y h = 0) :
    w934739 σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := w159613 h h0 he
  set k := h.natDegree - Q.natDegree
  have w497336 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w307765
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using w497336) h0
  have w190203 : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) w307765
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using w497336) h0, natDegree_C, zero_add, hn]
  have w146431 : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) w307765,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have w795580 : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree w190203, hpd, w146431]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : w369815 t y (p - q) = 0 := by simp [p, q, he, hQ]
  have w470368 : w934739 σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ w795580) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, w662433, mul_zero, sub_zero] at w470368
  rcases mul_eq_zero.1 w470368 with h2 | h2
  · exact absurd (hz _ (by simpa [w934739] using h2)) w497336
  · exact h2

theorem w205296 (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (w307765 : Q ≠ 0) (hQ : w369815 t y Q = 0)
    (w159613 : ∀ h : F[X][X], h ≠ 0 → w369815 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : w597018 σ z) (w662433 : w934739 σ z w Q = 0) (h : F[X][X]) (he : w934739 σ z w h = 0) :
    w369815 t y h = 0 := by
  by_contra w713276
  obtain ⟨R, -, hR, w221876⟩ := w424925 t (w369815 t y h) (hint _)
  have h1 : w369815 t y (R.comp h) = 0 := by
    simp only [w369815, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q w307765 hQ w159613 z w hz w662433 _ h1
  simp only [w934739, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact w221876 w713276 (hz _ h2)

end w321270

namespace w321270

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem v710062 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (w441061 : ∀ h, w369815 t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (w369815 t y) = ρ := by
  classical
  set f := (w369815 (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let w709331 : (w369815 (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (w441061 h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have w574023 : ∀ h, w709331 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective w709331 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [w574023] at ha
    exact Subtype.ext (by simpa [f] using (w441061 h).2 ha)
  have : IsFractionRing (w369815 (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have w573381 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 w573381
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (w369815 (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [w369815]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [w369815]⟩
      | algebraMap r => exact ⟨C (C r), by simp [w369815]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (w369815 t y h) = ρ h
  rw [← w574023, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem w921426 [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem w947680 [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ w597018 σ z}.Countable := by
  have hsub : {z : ℂ | ¬ w597018 σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, w597018, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := w921426 (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem w059558 [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | w597018 σ z} := by
  have := (w947680 σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem w711634 (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : w597018 σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end w321270


namespace w321270

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def v662648 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := w934739 σ v.1 v.2 Q

theorem w774059 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    v662648 σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [v662648, w934739, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem w317777 (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (v662648 σ Q) := by
  have e : v662648 σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (w774059 σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem w102424 (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => w934739 σ z (g z) h) U :=
  ((w317777 σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem v248312 (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : w934739 σ z₀ w₀ Q = 0)
    (hd : w934739 σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ w934739 σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, w934739 σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (v662648 σ Q) (z₀, w₀) := (w317777 σ Q 1).contDiffAt
  have w153357 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have w998640 : HasDerivAt (fun w => v662648 σ Q (z₀, w)) (w934739 σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [v662648, w934739, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (v662648 σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => v662648 σ Q (z₀, w))
        (fderiv ℂ (v662648 σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((w317777 σ Q 1).differentiable w153357) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique w998640.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction w153357 hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction w153357 hinv
  have w547274 : g z₀ = w₀ := cdf.implicitFunction_apply_self w153357 hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction w153357 hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction w153357 hinv).continuousAt
  have hpu : v662648 σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (w547274 ▸ hw₁))
  obtain ⟨U, w455757, hU, w453528⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, w453528, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (w455757 hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(w455757 hz).2, ?_⟩
    have := (hsub ⟨(w455757 hz).1.1, (w455757 hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : v662648 σ Q (z, g z) = v662648 σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(w455757 hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : v662648 σ Q (z, w) = v662648 σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end w321270

namespace w321270

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w552205 [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (w307765 : Q ≠ 0)
    (hQ : w369815 t y Q = 0)
    (w159613 : ∀ h : F[X][X], h ≠ 0 → w369815 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (w298011 : ∀ z ∈ U, w934739 σ z (g z) Q = 0) (h : F[X][X]) (he : w369815 t y h = 0) :
    ∀ z ∈ U, w934739 σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | w597018 σ z}) (t := U)
    (f := fun z => w934739 σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q w307765 hQ w159613 z (g z) hz.2 (w298011 z hz.1) h he)
    (w102424 σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((w059558 σ).open_subset_closure_inter hU)

theorem v153612 (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], w369815 t y p.2 ≠ 0 ∧ v = w369815 t y p.1 / w369815 t y p.2 := by
  have w573381 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 w573381
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (w369815 (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [w369815]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [w369815]⟩
    | algebraMap r => exact ⟨C (C r), by simp [w369815]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem v467394 (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (w441061 : ∀ h, w369815 t y h = 0 → ∀ z ∈ U, w934739 σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (w358694 : χ t ∈ U) (w221749 : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : w369815 t y b ≠ 0) (hu : u = w369815 t y a / w369815 t y b) :
    χ d = deriv (fun z => w934739 σ z (g z) a / w934739 σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have w107972 : ∀ h, w934739 σ z₁ (g z₁) h = χ (w369815 t y h) := by
    intro h
    rw [← w221749, ← w020923 σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => w934739 σ z (g z) h) z₁ := fun h =>
    (w102424 σ h g U hg).differentiableAt (hU.mem_nhds w358694)
  have w713276 : ∀ b, w369815 t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, w934739 σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [w107972]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using v153612 t y hadj
  let φ : K → ℂ → ℂ := fun v z => w934739 σ z (g z) (r v).1 / w934739 σ z (g z) (r v).2
  have w732136 : ∀ v a b, w369815 t y b ≠ 0 → v = w369815 t y a / w369815 t y b →
      φ v =ᶠ[𝓝 z₁] fun z => w934739 σ z (g z) a / w934739 σ z (g z) b := by
    intro v a b hb w573381
    have hk : w369815 t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : w369815 t y a / w369815 t y b = w369815 t y (r v).1 / w369815 t y (r v).2 := by
        rw [← w573381]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds w358694, w713276 _ (hr0 v), w713276 _ hb] with z hz h1 h2
    have := w441061 _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show w934739 σ z (g z) (r v).1 / w934739 σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, w369815 t y b ≠ 0 → v = w369815 t y a / w369815 t y b →
      deriv (φ v) z₁ = deriv (fun z => w934739 σ z (g z) a / w934739 σ z (g z) b) z₁ :=
    fun v a b hb w573381 => (w732136 v a b hb w573381).deriv_eq
  have w877104 : ∀ a b, w369815 t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => w934739 σ z (g z) a / w934739 σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [w107972]; exact (_root_.map_ne_zero χ).2 hb)
  have w169502 : ∀ v, φ v z₁ = χ v := by
    intro v
    show w934739 σ z₁ (g z₁) (r v).1 / w934739 σ z₁ (g z₁) (r v).2 = χ v
    rw [w107972, w107972, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let w621211 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = w369815 t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            w369815 t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (w877104 _ _ hb1) (w877104 _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [w713276 _ hb1, w713276 _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = w369815 t y (C (C c) * (r v).1) / w369815 t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [w369815]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => w934739 σ z (g z) (C (C c) * (r v).1) / w934739 σ z (g z) (r v).2) =
            fun z => σ c * (w934739 σ z (g z) (r v).1 / w934739 σ z (g z) (r v).2) := by
          funext z
          simp [w934739, mul_div_assoc]
        rw [this, deriv_const_mul _ (w877104 _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' w621211 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = w369815 t y ((r v1).1 * (r v2).1) / w369815 t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => w934739 σ z (g z) ((r v1).1 * (r v2).1) / w934739 σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := w877104 _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := w877104 _ _ hb2
    rw [this, deriv_mul d1 d2, w169502, w169502]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have w378312 : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [w369815])]
    simp [w934739]
  have w575570 : D' u = deriv (fun z => w934739 σ z (g z) a / w934739 σ z (g z) b) z₁ := hδ u a b hb hu
  rw [w378312, w575570] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end w321270

theorem w321270 : w594151 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have w725415 : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold w199692 at hK'
      exact (G.tow625153.w572472 F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, w307765, hQ, w159613⟩ := w321270.v413367 t y (hint y)
  have w367533 : ∀ χ : v106995 K σ, ∀ h,
      w321270.w934739 σ (χ.1 t) (χ.1 y) h = χ.1 (w321270.w369815 t y h) := by
    intro χ h
    rw [← w321270.w020923 σ χ.1 χ.2 t y]
    rfl
  have h0 : w321270.w934739 σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [w367533, hQ, map_zero]
  have hd : w321270.w934739 σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [w367533]
    exact (_root_.map_ne_zero _).2 (w321270.w160012 t y ht Q w307765 hQ w159613)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    w321270.v248312 σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have w441061 := w321270.w552205 σ t y Q w307765 hQ w159613 U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := w321270.v153612 t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : v106995 K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [w367533, hQ, map_zero])
  have w700477 := w321270.w102424 σ b g U₀ hg
  set U := U₀ ∩ (fun z => w321270.w934739 σ z (g z) b) ⁻¹' {0}ᶜ with w119769
  refine ⟨U, V, fun z => w321270.w934739 σ z (g z) a / w321270.w934739 σ z (g z) b,
    w700477.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show w321270.w934739 σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, w367533]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((w321270.w102424 σ a g U₀ hg).mono Set.inter_subset_left).div
      (w700477.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, w321270.v467394 σ t y hadj U₀ hU₀ g hg w441061 χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = w321270.w934739 σ (χ.1 t) (g (χ.1 t)) a /
      w321270.w934739 σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, w367533, w367533, ← map_div₀, ← hu]
  · intro z hz hgen
    have w101753 := hgU z hz.1
    obtain ⟨χ, hχ⟩ := w321270.v710062 t y hadj (w321270.w934739 σ z (g z)) fun h =>
      ⟨w321270.kernel σ t y Q w307765 hQ w159613 z (g z) hgen w101753.2 h,
        w321270.w205296 σ t y Q w307765 hQ w159613 hint z (g z) hgen w101753.2 h⟩
    have happ : ∀ h, χ (w321270.w369815 t y h) = w321270.w934739 σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [w321270.w369815, w321270.w934739, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [w321270.w369815, w321270.w934739] using this
    · have := happ Polynomial.X
      simp only [w321270.w369815, w321270.w934739, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact w101753.1

end w439130.w285463
