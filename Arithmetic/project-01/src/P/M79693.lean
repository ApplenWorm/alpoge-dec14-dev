import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology MeasureTheory
open Filter hiding map
namespace w675311.w618352

theorem w683382 {α β R : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R] (M : Matrix (α ⊕ β) (α ⊕ β) R)
    (h : ∀ a i, M a (.inl i) = if a = .inl i then 1 else 0) : M.det = (Matrix.of fun a b => M (.inr a) (.inr b)).det := by
  have e : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0 (Matrix.of fun a b => M (.inr a) (.inr b)) := by
    ext (a | a) (b | b)
    · simp [h, Matrix.one_apply]
    · rfl
    · simp [h]
    · rfl
  rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rfl

section alg
variable {k E L ι : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [Fintype ι] [DecidableEq ι]

theorem w993643 (c : ι → L) (D : ι → Derivation k L L) (y : L) : (∑ a, c a • D a) y = ∑ a, c a * D a y := by
  have := map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := L) (M := L)) (fun a => c a • D a) Finset.univ
  exact (congrFun this y).trans (Finset.sum_apply _ _ _)

theorem v761929 (D : ι → Derivation k L L) (ζ : ι → L) (h : (Matrix.of fun a b => D a (ζ b)).det ≠ 0) : ∃ D' : ι → Derivation k L L,
    (∀ a b, D' a (ζ b) = if a = b then 1 else 0) ∧
      ∀ u : ι → L, (Matrix.of fun a b => D' a (u b)).det * (Matrix.of fun a b => D a (ζ b)).det = (Matrix.of fun a b => D a (u b)).det := by
  have e (u : ι → L) : (Matrix.of fun a b => (∑ c, (Matrix.of fun a b => D a (ζ b))⁻¹ a c • D c) (u b)) =
      (Matrix.of fun a b => D a (ζ b))⁻¹ * Matrix.of fun a b => D a (u b) := by
    ext a b
    rw [Matrix.of_apply, w993643, Matrix.mul_apply]; rfl
  refine ⟨fun a => ∑ c, (Matrix.of fun a b => D a (ζ b))⁻¹ a c • D c, fun a b => ?_, fun u => ?_⟩
  · have := congrFun (congrFun (e ζ) a) b
    rwa [Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_apply] at this
  · rw [e, Matrix.det_mul, mul_right_comm, Matrix.det_nonsing_inv_mul_det _ h.isUnit, one_mul]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem v469795 (w015032 : ∀ (S : Set L) (y : L), IsAlgebraic (IntermediateField.adjoin k S) y ↔ ∀ D : Derivation k L L, (∀ s ∈ S, D s = 0) → D y = 0)
    (D : ι → Derivation k L L) (ξ ζ : ι → L) (b : IsTranscendenceBasis k ξ) (d : ∀ a b, D a (ξ b) = if a = b then 1 else 0)
    (h : (Matrix.of fun a b => D a (ζ b)).det ≠ 0) : IsTranscendenceBasis k ζ := by
  have z (D' : Derivation k L L) (e : ∀ a, D' (ξ a) = 0) (y) : D' y = 0 := (w015032 _ y).1 (b.isAlgebraic_field.isAlgebraic y) D' (Set.forall_mem_range.2 e)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ζ)) L := ⟨fun y => IntermediateField.isAlgebraic_adjoin_iff.1 ((w015032 _ y).2 fun D' e => z D' (congrFun
    (Matrix.eq_zero_of_vecMul_eq_zero h (v := fun a => D' (ξ a)) (funext fun c => ?_))) y)⟩
  · exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k ζ b.cardinalMk_eq_trdeg.le
  · have := z (D' - ∑ a, D' (ξ a) • D a) (fun a => by rw [Derivation.sub_apply, w993643]; simp [d]) (ζ c)
    rw [Derivation.sub_apply, w993643, e _ ⟨c, rfl⟩, zero_sub, neg_eq_zero] at this
    exact this

theorem w348245 (B : Subalgebra k L) (hE : ∀ t : E, ∃ a ∈ B, ∃ b ∈ B, algebraMap E L t = a / b) (S : Set L) (hS : ∀ s ∈ S, ∃ a ∈ B, ∃ b ∈ B, s = a / b)
    (top : IntermediateField.adjoin E S = ⊤) : IsFractionRing B L := by
  have m (s : L) : (∃ a ∈ B, ∃ b ∈ B, s = a / b) → s ∈ Subfield.closure (B : Set L) := by
    rintro ⟨a, ha, b, hb, rfl⟩
    exact div_mem (Subfield.subset_closure ha) (Subfield.subset_closure hb)
  have l : IntermediateField.adjoin E S ≤ (Subfield.closure (B : Set L)).toIntermediateField fun t => m _ (hE t) :=
    IntermediateField.adjoin_le_iff.2 fun s h => m _ (hS s h)
  refine IsFractionRing.of_field _ _ fun w => ?_
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 (l (top.ge (trivial : w ∈ (⊤ : IntermediateField E L))))
  have c : Subring.closure (B : Set L) ≤ B.toSubring := Subring.closure_le.2 subset_rfl
  exact ⟨⟨a, c ha⟩, ⟨b, c hb⟩, e.symm⟩
end alg

variable {A σ M κ : Type} [CommRing A]

theorem w475112 {e : ℕ} {h : MvPolynomial σ A} {g : M → MvPolynomial σ A} (hh : h.IsHomogeneous e) (hg : ∀ m, (g m).IsHomogeneous e) (Q : MvPolynomial M A) :
    ∃ (n : ℕ) (f : MvPolynomial σ A), f.IsHomogeneous (e * n) ∧ ∀ (K : Type) [Field K] (φ : A →+* K) (x : σ → K), eval₂ φ x h ≠ 0 →
      eval₂ φ (fun m => eval₂ φ x (g m) / eval₂ φ x h) Q * eval₂ φ x h ^ n = eval₂ φ x f := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun K _ φ x _ => by simp⟩
  | add P Q p q =>
    obtain ⟨n, f, f1, f2⟩ := p
    obtain ⟨n', f', w611070, w189500⟩ := q
    refine ⟨n + n', f * h ^ n' + h ^ n * f', ?_, fun K _ φ x o => ?_⟩
    · rw [mul_add]; exact (f1.mul (hh.pow _)).add ((hh.pow _).mul w611070)
    · rw [eval₂_add, eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, ← f2 K φ x o, ← w189500 K φ x o]; ring
  | mul_X P m p =>
    obtain ⟨n, f, f1, f2⟩ := p
    refine ⟨n + 1, f * g m, f1.mul (hg m), fun K _ φ x o => ?_⟩
    rw [eval₂_mul, eval₂_mul, eval₂_X, ← f2 K φ x o, pow_succ]; field_simp

section w513605
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {Φ : X → A →+* ℂ} {x : X → σ → ℂ} {z v : X}
  (hΦ : ∀ a, AnalyticAt ℂ (fun w => Φ w a) z) (hx : ∀ m, AnalyticAt ℂ (fun w => x w m) z)
include hΦ hx
theorem w513605 (f : MvPolynomial σ A) : AnalyticAt ℂ (fun w => eval₂ (Φ w) (x w) f) z := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hΦ a
  | add P Q p q => simp only [eval₂_add]; exact p.add q
  | mul_X P m p => simp only [eval₂_mul, eval₂_X]; exact p.mul (hx m)
variable [Fintype σ] (w573381 : ∀ a, fderiv ℂ (fun w => Φ w a) z v = 0)
include w573381
theorem w107538 (f : MvPolynomial σ A) : fderiv ℂ (fun w => eval₂ (Φ w) (x w) f) z v = ∑ m, eval₂ (Φ z) (x z) (pderiv m f) * fderiv ℂ (fun w => x w m) z v := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simpa using w573381 a
  | add P Q p q =>
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    rw [fderiv_fun_add (w513605 hΦ hx P).differentiableAt (w513605 hΦ hx Q).differentiableAt, ← p, ← q]; rfl
  | mul_X P m p =>
    simp only [eval₂_mul, eval₂_X]
    rw [fderiv_fun_mul (w513605 hΦ hx P).differentiableAt (hx m).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, p, Derivation.leibniz, eval₂_add, eval₂_mul, eval₂_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single m (fun b _ n => by simp [pderiv_X, n.symm]) (by simp)]
    simp
theorem w972899 (f h : MvPolynomial σ A) (o : eval₂ (Φ z) (x z) h ≠ 0) : fderiv ℂ (fun w => eval₂ (Φ w) (x w) f / eval₂ (Φ w) (x w) h) z v =
    ∑ m, eval₂ (Φ z) (x z) (h * pderiv m f - f * pderiv m h) / eval₂ (Φ z) (x z) h ^ 2 * fderiv ℂ (fun w => x w m) z v := by
  have d := ((w513605 hΦ hx f).fun_div (w513605 hΦ hx h) o).differentiableAt
  have e : (fun w => eval₂ (Φ w) (x w) f) =ᶠ[𝓝 z] fun w => eval₂ (Φ w) (x w) f / eval₂ (Φ w) (x w) h * eval₂ (Φ w) (x w) h :=
    ((w513605 hΦ hx h).continuousAt.eventually_ne o).mono fun w n => (div_mul_cancel₀ _ n).symm
  have e1 := w107538 hΦ hx w573381 f
  rw [e.fderiv_eq, fderiv_fun_mul d (w513605 hΦ hx h).differentiableAt] at e1
  simp only [add_apply, smul_apply, smul_eq_mul, w107538 hΦ hx w573381 h] at e1
  refine mul_left_cancel₀ o ((eq_sub_of_add_eq' e1).trans ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂_sub, eval₂_mul, eval₂_mul]; field_simp
end w513605

theorem v569708 {X J : Type} [MeasureSpace X] [Fintype J] [Nonempty J] [Fintype M] (n : ℕ) (C : M → J → NNReal) : ∃ B : NNReal, ∀ (D : ℕ → Set X) (β : ℕ → M) (F : M → ℕ → X → ℂ)
    (Y : J → X → ℂ), (∀ i j, AEMeasurable (fun z => ‖F (β i) i z * Y j z ^ n‖ₑ ^ 2) (volume.restrict (D i))) →
    (∀ b j, ∑' i, ∫⁻ z in {z ∈ D i | β i = b}, ‖F b i z * Y j z ^ n‖ₑ ^ 2 ≤ C b j) →
    ∑' i, ∫⁻ z in D i, ‖F (β i) i z‖ₑ ^ 2 * ENNReal.ofReal ((∑ j, ‖Y j z‖ ^ 2) ^ n) ≤ B := by
  refine ⟨Real.toNNReal (Fintype.card J ^ n) * ∑ b, ∑ j, C b j, fun D β F Y hm h => ?_⟩
  have en (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have pt (a : ℂ) (y : J → ℂ) : ‖a‖ₑ ^ 2 * ENNReal.ofReal ((∑ j, ‖y j‖ ^ 2) ^ n) ≤ ENNReal.ofReal (Fintype.card J ^ n) * ∑ j, ‖a * y j ^ n‖ₑ ^ 2 := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y j‖ ^ 2) Finset.univ_nonempty
    refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun j => ‖a * y j ^ n‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j)) _)
    rw [en, en, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_le_card_nsmul _ _ _ hj) n
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, norm_mul, norm_pow]; ring
  have one (i : ℕ) : ∫⁻ z in D i, ‖F (β i) i z‖ₑ ^ 2 * ENNReal.ofReal ((∑ j, ‖Y j z‖ ^ 2) ^ n) ≤
      ENNReal.ofReal (Fintype.card J ^ n) * ∑ b, ∑ j, ∫⁻ z in {z ∈ D i | β i = b}, ‖F b i z * Y j z ^ n‖ₑ ^ 2 := by
    refine (lintegral_mono fun z => pt _ fun j => Y j z).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun j _ => hm i j]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b => ∑ j, ∫⁻ z in {z ∈ D i | β i = b}, ‖F b i z * Y j z ^ n‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ (β i)))) _
    simp
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
  rw [ENNReal.ofNNReal_finsetSum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_le_sum fun j _ => h b j

def w656176 (e : ℕ) (u : MvPolynomial σ A) (ψ : κ → MvPolynomial σ A) : σ × σ ⊕ Option κ → MvPolynomial σ A :=
  Sum.elim (fun q => X q.1 * X q.2 ^ (e - 1)) (·.elim u ψ)
variable [Fintype σ] [Fintype κ] [DecidableEq κ]
def w357546 (h u : MvPolynomial σ A) (ψ : κ → MvPolynomial σ A) (φ : A →+* ℂ) (x : σ → ℂ) (w : κ → σ → ℂ) : ℂ := eval₂ φ x u / eval₂ φ x h *
  (Matrix.of fun a b : κ => ∑ m, eval₂ φ x (h * pderiv m (ψ b) - ψ b * pderiv m h) / eval₂ φ x h ^ 2 * w a m).det

theorem w506347 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {Φ : X → A →+* ℂ} {x : X → σ → ℂ} {z : X} (hΦ : ∀ a, AnalyticAt ℂ (fun w => Φ w a) z)
    (hx : AnalyticAt ℂ x z) (h u : MvPolynomial σ A) (ψ : κ → MvPolynomial σ A) (o : eval₂ (Φ z) (x z) h ≠ 0) (v : κ → X) :
    ContinuousAt (fun w => w357546 h u ψ (Φ w) (x w) fun a => fderiv ℂ x w (v a)) z := by
  have c (f) := (w513605 hΦ (analyticAt_pi_iff.1 hx) f).continuousAt
  refine ((c u).div (c h) o).mul (continuous_id.matrix_det.continuousAt.comp (continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_))
  exact tendsto_finsetSum _ fun m _ => ((c _).div ((c h).pow 2) (pow_ne_zero 2 o)).mul
    (continuousAt_pi.1 (hx.fderiv.continuousAt.clm_apply continuousAt_const) m)

theorem v537254 {k B π : Type} [Field k] [Algebra k ℂ] [Algebra k A] [CommRing B] [Algebra k B] [Fintype π] [DecidableEq π] {e : ℕ} (h u : MvPolynomial σ A)
    (ψ : κ → MvPolynomial σ A) (τ : π → A) (a : A) (w161820 : (A →+* ℂ) → (σ → ℂ) → Prop) (w586492 : ∀ φ x, w161820 φ x → x ≠ 0)
    (ρ : MvPolynomial (σ × σ ⊕ Option κ) A →ₐ[k] B) (sj : Function.Surjective ρ)
    (hk : ∀ φ x, w161820 φ x → eval₂ φ x h ≠ 0 → ∀ Q, ρ Q = 0 → eval₂ φ (fun m => eval₂ φ x (w656176 e u ψ m) / eval₂ φ x h) Q = 0) (c : NNReal)
    (hc : ∀ (V : ℕ → Set (π ⊕ κ → ℂ)) (Θ : ℕ → (π ⊕ κ → ℂ) → B →ₐ[k] ℂ), (∀ i, MeasurableSet (V i) ∧ ∀ w ∈ V i,
      (∀ᶠ w' in 𝓝 w, ∀ x, AnalyticAt ℂ (fun w'' => Θ i w'' x) w') ∧ ∀ i', ∀ w' ∈ V i', Θ i' w' = Θ i w → i' = i ∧ w' = w) →
      ∑' i, ∫⁻ w in V i, ‖Θ i w (ρ (X (.inr none) * C a)) * (Matrix.of fun a b => fderiv ℂ (fun w' => Θ i w'
        (ρ (Sum.elim (fun i => C (τ i)) (fun q => X (.inr (some q))) b))) w (Pi.single a 1)).det‖ₑ ^ 2 ≤ c)
    (U : Set (π → ℂ)) (Φ : (π → ℂ) → A →ₐ[k] ℂ) (D : ℕ → Set ((π → ℂ) × (κ → ℂ))) (x : ℕ → (π → ℂ) × (κ → ℂ) → σ → ℂ)
    (hU : IsOpen U ∧ (∀ a, AnalyticOnNhd ℂ (fun w => Φ w a) U) ∧ ∀ w ∈ U, ∀ i, Φ w (τ i) = w i)
    (hD : ∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval₂ (Φ z.1 : A →+* ℂ) (x i z) h ≠ 0 ∧ (∀ᶠ z' in 𝓝 z, w161820 (Φ z'.1) (x i z')) ∧
      ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) :
    ∑' i, ∫⁻ z in D i, ‖w357546 h u ψ (Φ z.1) (x i z) (fun a => fderiv ℂ (x i) z (0, Pi.single a 1)) * Φ z.1 a‖ₑ ^ 2 ≤ c := by
  by_cases ne : ∃ i, (D i).Nonempty
  swap
  · have : ∀ i, D i = ∅ := fun i => Set.not_nonempty_iff_eq_empty.1 fun n => ne ⟨i, n⟩
    simp [this]
  have lift (φ : A →ₐ[k] ℂ) (x : σ → ℂ) (g : w161820 φ x ∧ eval₂ (φ : A →+* ℂ) x h ≠ 0) : ∃ θ : B →ₐ[k] ℂ, ∀ Q, θ (ρ Q) =
      eval₂ (φ : A →+* ℂ) (fun m => eval₂ (φ : A →+* ℂ) x (w656176 e u ψ m) / eval₂ (φ : A →+* ℂ) x h) Q :=
    ⟨_, AlgHom.liftOfSurjective_apply ρ sj (aevalTower φ _) (hk _ x g.1 g.2)⟩
  have : Nonempty (B →ₐ[k] ℂ) := by
    obtain ⟨i, z, hz⟩ := ne
    obtain ⟨-, -, a, b, -⟩ := (hD i).2 z hz
    exact ⟨(lift _ _ ⟨b.self_of_nhds, a⟩).choose⟩
  choose! Θ hΘ using lift
  let T := ContinuousLinearEquiv.sumPiEquivProdPi ℂ π κ fun _ => ℂ
  have w079063 {z : (π → ℂ) × (κ → ℂ)} (o : z.1 ∈ U) (a : A) : AnalyticAt ℂ (fun w : (π → ℂ) × (κ → ℂ) => (Φ w.1 : A →+* ℂ) a) z :=
    AnalyticAt.comp (g := fun w => Φ w a) (hU.2.1 a _ o) analyticAt_fst
  let w759782 (i : ℕ) (z : (π → ℂ) × (κ → ℂ)) : Prop := z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ w161820 (Φ z.1) (x i z) ∧ eval₂ (Φ z.1 : A →+* ℂ) (x i z) h ≠ 0
  have ev (i) (z) (hz : z ∈ D i) : ∀ᶠ z' in 𝓝 z, w759782 i z' := by
    obtain ⟨a1, a2, a3, w560602, -⟩ := (hD i).2 z hz
    exact (continuousAt_fst.eventually_mem (hU.1.mem_nhds a1)).and (a2.eventually_analyticAt.and (w560602.and
      ((w513605 (w079063 a1) (analyticAt_pi_iff.1 a2) h).continuousAt.eventually_ne a3)))
  have eq {i z} (n : ∀ᶠ z' in 𝓝 z, w759782 i z') (Q) : (fun z' => Θ (Φ z'.1) (x i z') (ρ Q)) =ᶠ[𝓝 z] fun z' => eval₂ (Φ z'.1 : A →+* ℂ)
      (fun m => eval₂ (Φ z'.1 : A →+* ℂ) (x i z') (w656176 e u ψ m) / eval₂ (Φ z'.1 : A →+* ℂ) (x i z') h) Q := n.mono fun z' n => hΘ _ _ n.2.2 Q
  have mp := volume_measurePreserving_sumPiEquivProdPi fun _ : π ⊕ κ => ℂ
  refine le_trans (ENNReal.tsum_le_tsum fun i => le_of_eq ?_) (hc (fun i => T ⁻¹' D i) (fun i w => Θ (Φ (T w).1) (x i (T w))) fun i =>
    ⟨T.continuous.measurable (hD i).1, fun w hw => ⟨?_, fun i' w' hw' q => ?_⟩⟩)
  · rw [← mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    refine setLIntegral_congr_fun (T.continuous.measurable (hD i).1) fun w hw => ?_
    have n := ev i (T w) hw
    obtain ⟨n1, w570428, w074350, w809400⟩ := n.self_of_nhds
    have fd (Q) (v) : fderiv ℂ (fun w' => Θ (Φ (T w').1) (x i (T w')) (ρ Q)) w v = fderiv ℂ (fun z' => eval₂ (Φ z'.1 : A →+* ℂ)
        (fun m => eval₂ (Φ z'.1 : A →+* ℂ) (x i z') (w656176 e u ψ m) / eval₂ (Φ z'.1 : A →+* ℂ) (x i z') h) Q) (T w) (T v) :=
      (congrArg (· v) (T.comp_right_fderiv (f := fun z' => Θ (Φ z'.1) (x i z') (ρ Q)))).trans (DFunLike.congr_fun ((eq n Q).fderiv_eq (𝕜 := ℂ)) (T v))
    change ‖w357546 h u ψ (Φ (T w).1) (x i (T w)) (fun a => fderiv ℂ (x i) (T w) (0, Pi.single a 1)) * Φ (T w).1 a‖ₑ ^ 2 = _
    beta_reduce
    rw [hΘ _ _ ⟨w074350, w809400⟩, w683382 _ fun b j => ?_, w357546, eval₂_mul, eval₂_X, eval₂_C, mul_right_comm]
    · congr 4
      ext b q
      have e0 : T (Pi.single (.inr b) 1) = (0, Pi.single b 1) := Prod.ext
        (funext fun j => show (Pi.single (.inr b) 1 : π ⊕ κ → ℂ) (.inl j) = 0 by simp)
        (funext fun j => show (Pi.single (.inr b) 1 : π ⊕ κ → ℂ) (.inr j) = (Pi.single b 1 : κ → ℂ) j by simp [Pi.single_apply])
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, fd, e0]
      simp only [Sum.elim_inr, eval₂_X]
      refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (w972899 (w079063 n1) (analyticAt_pi_iff.1 w570428) (fun a => ?_) (ψ q) h w809400).symm
      · rw [fderiv_apply w570428.differentiableAt]; rfl
      · have := fderiv_comp (𝕜 := ℂ) (T w) (g := fun w => Φ w a) (f := Prod.fst) (hU.2.1 a _ n1).differentiableAt differentiableAt_fst
        refine (congrArg (· ((0, Pi.single b 1) : (π → ℂ) × (κ → ℂ))) this).trans ?_
        simp [fderiv_fst]
    · rw [Matrix.of_apply, fd]
      simp only [Sum.elim_inl, eval₂_C]
      have e1 : (fun z' : (π → ℂ) × (κ → ℂ) => (Φ z'.1 : A →+* ℂ) (τ j)) =ᶠ[𝓝 (T w)] (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : π => ℂ) j).comp (.fst ℂ _ _) :=
        n.mono fun z' n => hU.2.2 _ n.1 j
      rw [e1.fderiv_eq, ContinuousLinearMap.fderiv]
      change (Pi.single b 1 : π ⊕ κ → ℂ) (.inl j) = _
      simp [Pi.single_apply, eq_comm]
  · filter_upwards [T.continuous.continuousAt.eventually (ev i _ hw).eventually_nhds] with w' n b
    obtain ⟨Q, rfl⟩ := sj b
    obtain ⟨n1, w570428, w074350, w809400⟩ := n.self_of_nhds
    have c (f) := w513605 (w079063 n1) (analyticAt_pi_iff.1 w570428) f
    exact AnalyticAt.comp (g := fun z' => Θ (Φ z'.1) (x i z') (ρ Q)) ((w513605 (w079063 n1) (fun m => (c _).div (c h) w809400) Q).congr (eq n Q).symm) (T.analyticAt w')
  · obtain ⟨n1, -, w074350, w809400⟩ := (ev i _ hw).self_of_nhds
    obtain ⟨w353704, -, w470857, w567790⟩ := (ev i' _ hw').self_of_nhds
    have q' (Q) := (hΘ _ _ ⟨w470857, w567790⟩ Q).symm.trans ((DFunLike.congr_fun q (ρ Q)).trans (hΘ _ _ ⟨w074350, w809400⟩ Q))
    have e1 : (T w').1 = (T w).1 := funext fun j => by
      have := q' (C (τ j))
      rw [eval₂_C, eval₂_C] at this
      exact (hU.2.2 _ w353704 j).symm.trans (this.trans (hU.2.2 _ n1 j))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w586492 _ _ w470857)
    have hj' : x i' (T w') j ^ (e - 1) ≠ 0 := pow_ne_zero _ hj
    refine (((hD i).2 _ hw).2.2.2.2 i' _ hw' (x i (T w) j ^ (e - 1) / eval₂ (Φ (T w).1 : A →+* ℂ) (x i (T w)) h * eval₂ (Φ (T w').1 : A →+* ℂ) (x i' (T w')) h /
      x i' (T w') j ^ (e - 1)) e1 (funext fun l => ?_)).imp_right fun o => T.injective o
    have := q' (X (.inl (l, j)))
    simp only [eval₂_X, w656176, Sum.elim_inl, eval₂_mul, eval₂_pow] at this
    rw [div_eq_iff w567790, ← eq_div_iff hj'] at this
    rw [this, Pi.smul_apply, smul_eq_mul]; ring

end w675311.w618352
