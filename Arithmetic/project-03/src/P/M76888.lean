module
public import P.M26121

@[expose] public section

namespace w439130.v447140.v804606
open NumberField Polynomial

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

private lemma w237393 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (w964535 c e y).re) x := by
  unfold w964535 w337575
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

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

theorem w617684 : w183595 := by
  intro w172454 w460165 w687556 w437969 hRoot _ K _ _ σ s m D₀ h c e he hc w688553
  have w713276 : ({x : Fin s → ℂ | w069693 x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (w964535 (fun i => σ (c i)) e x).re)
      {x | w069693 x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      w237393 _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, w159613⟩ := (w580176 s).exists_isMinOn w713276 hcont
  rw [isMinOn_iff] at w159613
  by_cases hpos : 0 ≤ (w964535 (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (w159613 x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, w526915, w799023, w088446⟩ := w460165 K σ s m D₀ h c e he hc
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
    obtain ⟨x, hx, w721212, w424068⟩ := w172454 s m (fun i => σ (c i)) e w688553 (w518697 s D₀) t ht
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
      exact w088446 _ x hx0 (fun j => w424068 j) a
  have w941772 := w687556 (Fin s → Fin (2 * w518697 s D₀)) (A.map (Polynomial.map σ))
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
  rw [w765044 σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at w941772
  obtain ⟨hH, w795580⟩ := w437969 K (Fin s → Fin (2 * w518697 s D₀)) (w958964 s D₀)
    (w084524 s m D₀ h) A w526915 w799023
  have hcard : Fintype.card (Fin s → Fin (2 * w518697 s D₀)) = (2 * w518697 s D₀) ^ s := by simp
  rw [hcard] at hH w795580
  have hp : (w681034 A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (w352399 A)
  have w336925 : ((w964535 (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (w681034 A).leadingCoeff _ hp (fun l => hH _ l) _ w336925 w941772
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((w681034 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      w439661 ((2 * w518697 s D₀) ^ s) (w958964 s D₀) (w084524 s m D₀ h)) ≤
      (w055708 (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold w055708
    push_cast
    gcongr
    exact_mod_cast w795580 _
  have w268925 : 0 < ((w681034 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      w439661 ((2 * w518697 s D₀) ^ s) (w958964 s D₀) (w084524 s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le w268925 hG
  rw [neg_div]
  linarith

end w439130.v447140.v804606
