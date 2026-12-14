import P.M08388

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w386578
open MvPolynomial Matrix W W.w438850 w632733.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def v785893 (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬w287700 Y z a g ∧
  ∀ x ∈ w065886 Y 1 z, eval (v424999 a x) g * x i = eval (v424999 a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def w644468 (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem w362701 (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem w578830 (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : w644468 p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev w644468

theorem v418731 [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → w988684 (Option τ) d → ℂ) (w573381 : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, w287700 Y z a (G (v a))) (a) (ha : ¬w287700 Y z a (pderiv none (G (v a)))) : v785893 Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => w120991 a ((fun i => a (none, i)) + t • Pi.single i 1)
  have w277002 : b 0 = a := by simp only [b, zero_smul, add_zero, w607046]
  have w747348 : Differentiable ℂ b := (w475747 a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (v424999 (b t) x) F) (w644468 (v424999 a x) F * x i) 0 := fun F => by
    have e : ∀ t, v424999 (b t) x none = v424999 a x none + t * x i := fun t => by
      simp [v424999, b, w120991, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((v657442 F (v424999 a x ∘ some)).hasDerivAt (v424999 a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (v424999 a x none)) (by simp)
    rw [← w190017, w992355, ← w578830] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (w992355 F (v424999 (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (w097175 μ)).fun_mul (((w573381 μ).comp w747348) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (w416948 (v424999 (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← w578830, w481437, w416948, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, w277002]
  ring

theorem v537254 {e Δ N : ℕ} [IsDomain (w682062 Y 1 z)] (hd : w943908 Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[w065886 Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ w065886 Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (w988684 (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ w768082 Y z (M ·) ∧ AlgebraicIndependent ℂ (w743629 Y z (M ·)) ∧
      v785893 Y z (M ·) ∧ ∃ v : w988684 _ d → ℂ, w287700 Y z (M ·) (G v) ∧ w644468 (v424999 (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := w117736 (α := Option (Fin (e + 1)) × κ) (ι := w065886 Y 1 z) (κ := w988684 _ d)
    (fun a x μ => eval (v424999 a x.1) (w097175 μ)) d fun x μ => by exact w916054 (w622490 μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, w287700 Y z a (G (v k a)) := fun k a x hx => (w416948 _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → w287700 Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ w207706 => by
    obtain ⟨w, rfl⟩ := w372931 f1
    simp only [w481437] at w207706 ⊢
    exact v3 a ha w (fun x => (w416948 (v424999 a x.1) w).symm.trans (f2 x x.2)) _ w207706
  obtain ⟨F, w085608, f1, -, f2⟩ := v655071 hd 1 (L a₀) fun o => by cases o <;> exact w999481 a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from w612158] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (w981791 F w085608).1.both (y := Pi.single none 1) (w981791 F w085608).2.choose_spec (p1.v046139.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, w456038⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (w941637.v004018 (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [w750584]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (w938328.1 (w297871.2 f2) _ (w669053 x hx (c none)))
      cases o <;> simp [v424999, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [w362701, w750584]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : w727035 (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [w481437]
    exact w727035.v078602 _ fun μ => ((w727035.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := w103870 _ l1.v046139 fun a ha => ⟨_, w221052 _, w362701 _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := v807956 h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 w456038)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨w087246, b₀, w105579⟩ := w981791 (∏ x ∈ (n1.v892529 (v424999 a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, w747348, w583709⟩ := w087246.both (y := fun i => a₁ (none, i)) w105579 (p1.v046139.comp (w475747 a₁).continuous) (by
    rw [Function.comp, w607046]; exact left_ne_zero_of_mul a1)
  have w570428 : w768082 Y z (w120991 a₁ b) := n1
  obtain ⟨n, m1, H, w066881, w894543, w258653⟩ := v717013 hd w570428 (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at w747348
    refine Finset.prod_ne_zero_iff.1 w747348 x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [v424999, w120991, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (w570428.v665726 _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, w475049⟩ := key _ w583709 (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using w066881.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, w894543 x hx, zero_mul]) (w644468 (v424999 (w120991 a₁ b) x₀)) (by
      rw [w578830, pderiv_mul, map_add, map_mul, map_mul, w894543 _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero w258653 (pow_ne_zero _ ho))
  have w079641 : w727035 (d + N * d) fun a => w644468 (v424999 a x₀) (G (v k₂ a)) := by
    simp only [w481437]
    simp only [w578830]
    exact w727035.v078602 _ fun μ => ((w916054 (w622490 μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, w560602⟩ := l1.both w456038 w079641.v046139 w475049
  obtain ⟨M, w743280, w399601⟩ := (l1.mul w079641).v284890 (mul_ne_zero a3 w560602)
  have w074350 := nn _ (left_ne_zero_of_mul w399601)
  exact ⟨M, w743280, w074350, (w251442 _ _ a2.v777704 w074350 0).1, v418731 (v k₂) (fun μ x => ((v1 k₂ μ).w464246 x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul w399601 ((w578830 _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul w399601⟩

theorem v648556 {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem w961282 [IsDomain (w682062 Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : w768082 Y z a) (ind : AlgebraicIndependent ℂ (w743629 Y z a))
    (pr : v785893 Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : w287700 Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (w743629 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (w682062 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (w682062 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (w682062 Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (w284578 Y 1 z (L a none)) = w284578 Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have w087246 : w284578 Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((w400578 hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := v966035 (P := MvPolynomial τ ℂ) (w284578 Y 1 z (L a none)) (fun i => w284578 Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, w586492, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt w938328.1 w586492, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, w401284]
    intro x hx
    rw [map_sub, map_mul, w115095, w115095, eval_X, e x hx, sub_self]) _ ((tr F).trans (w938328.2 f2)) (w284578 Y 1 z P) _ w087246 (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (w284578 Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : w284578 Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (w400578 (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [v648556, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (w682062 Y 1 z))) h4
    have w105579 := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (w682062 Y 1 z)))).2 w087246
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (w284578 Y 1 z P)) w105579, v648556] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ w105579))
  obtain ⟨r, rfl⟩ := w549769 r
  rw [← w940483, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, w297871, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [w356566 Y 1 z ((w516044 a f1.pderiv).mul hP), map_mul (v439092 Y 1 z), Pi.mul_apply, w356566 Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, w287206, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem w899633 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : w988684 (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (w097175 μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (w690937 μ).le) ?_
    conv_rhs => rw [← w690937 μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [w097175, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem w100591 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : w988684 (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, w134706 B (w μ)) (ν : κ →₀ ℕ) : w134706 (Fintype.card (w988684 (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : w988684 _ d => w899633 M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := w249835.v957874 (B' := Fintype.card (w988684 (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, w481437]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem v918387 {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem w750059 [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : w943200 Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (w988684 (Option τ) d) = N) (v : w988684 _ d → ℂ) (w573381 : w287700 Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : w988684 _ d → ℂ, w287700 Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      w134706 (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.w715738
  choose! l w702372 l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ w065886 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := w249835.w579332 S _ (fun y (μ : w988684 _ d) => eval (v424999 (M ·) (l y • z y)) (w097175 μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [w097175, eval_monomial, one_mul, Finsupp.prod_pow]
      refine w249835.mono (w249835.v227210 _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => w249835.pow ?_ _) ?_
      · simpa [v424999] using w249835.v957874 Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, w690937])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (w416948 _ v).symm.trans (w573381 _ (zc y y.2))
  rw [w481437] at h0
  obtain ⟨w, ⟨w247127, w187560⟩, w579066⟩ := v918387 sp h0
  rw [← w481437] at w579066
  refine ⟨w, w938328.1 ((w400578 (w516044 _ (w221052 w))).2 (s2 d hQ _ (w516044 _ (w221052 w)) fun y hy => ?_)), w579066, fun ν => ?_⟩
  · have := (w416948 _ w).trans (w247127 ⟨y, hy⟩)
    rw [w448045, w615984 (w221052 w)] at this
    rw [w115095]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (w702372 y hy))
  · have := w100591 M D hM w w187560 ν
    rwa [hN] at this

theorem v952775 (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (w450000 : 0 ≤ k) (w277002 : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (w560602 : B ≤ W)
    (w531508 : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have w579066 : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg w579066 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem w768951 : w852311 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (w988684 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ w151875 _ d).trans (d2 _ (by simp))
  have w485701 := d2 1 (by omega)
  have w531433 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have w644158 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have w109557 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w247127 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w187560 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have w991243 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at w485701
  have hW := v952775 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w187560)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w187560) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, w134706 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, w042049, w182631, w682313⟩ := hs y y.2
    have : IsDomain (w682062 Y 1 z) := w515554 h.w403806 ⟨y, y.2⟩
    rw [← w209626, ← p2] at w682313
    obtain ⟨M, m1, w066881, w894543, w258653, v, w743280, w399601⟩ := v537254 h.deg p1 w182631 w682313 (p2 ▸ w042049) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, w823203⟩ := w750059 h hB (by omega) M _ m1 hN v w743280 _ w399601
    exact ⟨_, by rw [w115095, ← p2, ← w578830]; exact t2, w516044 _ (w221052 w).pderiv, fun μ => w249835.mono (w823203 μ) (by push_cast; exact hW),
      w961282 w066881 w894543 w258653 (w221052 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, w630743⟩, w367541⟩ := w147694 (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J w513829 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) w513829
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) w531433))) w991243, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := w367541 J w630743 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end w581521.w926680.w386578
