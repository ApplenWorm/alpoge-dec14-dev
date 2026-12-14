import P.M42016
import P.M82547
import P.M65905
import P.M50046

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

private lemma w942846 {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : w069693 x) :
    |w235638 D x| ≤ 2 * s := by
  unfold w235638
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma w580176 (s : ℕ) : IsCompact {x : Fin s → ℂ | w069693 x} := by
  have h : {x : Fin s → ℂ | w069693 x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [w069693]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma w991732 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((w681034 A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold w681034
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma w765044 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    w681034 (A.map (Polynomial.map f)) = (w681034 A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold w681034
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma w352399 {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : w681034 A ≠ 0 := by
  have h1 : (w681034 A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold w681034
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma w465940 {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * w337575 x (w484003 D b) =
      y * w337575 x (w484003 D a)) :
    ((w681034 A).map (evalRingHom y)).eval u = 0 := by
  rw [w991732]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => w337575 x (w484003 D b), fun w573381 => ?_, ?_⟩
  · have h := congrFun w573381 (fun _ => ⟨D, by omega⟩)
    simp [w484003, w337575] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]


theorem w555994 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (w688553 : ∀ x, w069693 x → (w964535 (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : w069693 xs)
    (w159613 : ∀ x, w069693 x → (w964535 (fun i => σ (c i)) e xs).re ≤
      (w964535 (fun i => σ (c i)) e x).re) :
    (w681034 ((w906295 D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((w964535 (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := w906295 D₀ c e with hA
  have w348293 : 0 < w518697 s D₀ := by simp [w518697]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (w964535 (fun i => σ (c i)) e xs).re ≤ (w964535 (fun i => σ (c i)) e x).re ∧
      (w964535 (fun i => σ (c i)) e x).re ≤
        (w964535 (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (w964535 (fun i => σ (c i)) e x).im = 0 ∧
      ((w681034 (A.map (Polynomial.map σ))).map
        (evalRingHom (w964535 (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (w518697 s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, w721212, w424068⟩ :=
      w578603 s m (fun i => σ (c i)) e w688553 (w518697 s D₀) t ht
    refine ⟨x, w159613 x hx, ?_, w688553 x hx, ?_⟩
    · have h1 := w721212 xs hxs
      have h2 := abs_le.mp (w942846 (w518697 s D₀) hx)
      have h3 := abs_le.mp (w942846 (w518697 s D₀) hxs)
      have h4 : w235638 (w518697 s D₀) xs - w235638 (w518697 s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine w465940 w348293 _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      simpa only [Matrix.map_apply, eval_map] using
        w256283 D₀ c e he σ _ x hx0 (fun j => w424068 j) a
  exact w115397 (Fin s → Fin (2 * w518697 s D₀)) (A.map (Polynomial.map σ))
    ((w964535 (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have w661260 : 0 < V := by rw [hV]; positivity
      have w378662 : (1 : ℝ) ≤ (w518697 s D₀ : ℝ) := by exact_mod_cast w348293
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((w518697 s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have w217079 : 0 < t := by rw [ht]; positivity
      have w084139 : t * ((w518697 s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t w217079
      refine ⟨1 / ((t : ℂ) * (w518697 s D₀ : ℂ)), w964535 (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (w518697 s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (w518697 s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w661260, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : w964535 (fun i => σ (c i)) e x =
            ((w964535 (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have w335074 : ε * (4 * s / ε) = 4 * s := by field_simp
        have w090470 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left w378662 (mul_pos w217079 w661260).le]
        nlinarith [mul_lt_mul_of_pos_right w090470 w217079, mul_le_mul_of_nonneg_left htV hε.le]

def w247049 {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (w681034 (w906295 D₀ c e)).leadingCoeff.trailingCoeff

theorem w801525 {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : w247049 D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (w352399 _))

private lemma w280552 {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // w069693 z} =>
      (w964535 (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have w713276 : ∀ (z : {z : Fin s → ℂ // w069693 z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold w964535 w337575
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // w069693 z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (w713276 q.2 j)

theorem w285871 {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (w688553 : ∀ (x : ℝ) (z : Fin s → ℂ), w069693 z →
      (w964535 (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (w247049 D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (w000881 : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, w069693 z →
      0 ≤ (w964535 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : w069693 z) :
    0 ≤ (w964535 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // w069693 z} → ℝ :=
    fun x z => (w964535 (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := w280552 σ c e
  haveI : CompactSpace {z : Fin s → ℂ // w069693 z} :=
    isCompact_iff_compactSpace.1 (w580176 s)
  have w713276 : (Set.univ : Set {z : Fin s → ℂ // w069693 z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have w104093 : Continuous μ := isCompact_univ.continuous_sInf hFc
  have w159613 : ∀ x, ∃ z₀ : {z : Fin s → ℂ // w069693 z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (w713276.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (w681034 (w906295 D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have w505306 : p₁.coeff 0 = w247049 D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with w799076
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, w799076]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [w799076, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, w505306,
      coe_eval₂RingHom]
    exact hX x hx
  have w432456 : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, w169847⟩ := w159613 x
    have h := w555994 D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => w688553 x z hz) z₀.2 (fun z hz => by
        have h1 := w169847 ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have w428092 : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [w765044, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact w428092)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (w964535 (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have w597734 : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [w000881] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := w159613 x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := w673473 w104093.continuousOn
    (fun x _ => hPc.continuousAt) hP0 w432456 w597734 hx
  obtain ⟨-, -, w679709⟩ := w159613 x
  exact h.trans (w679709 ⟨z, hz⟩)

theorem w769556 {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (w247049 D₀ c e).eval j =
      ((w681034 (w906295 D₀ (fun i => (c i).eval j) e)).coeff
        (w681034 (w906295 D₀ c e)).natDegree).coeff
          (w681034 (w906295 D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := w625298 (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, w765044, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end w439130.v447140.v204334
