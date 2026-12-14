import Mathlib
import P.M59261
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

def w176804 (R : Type) [Field R] : w772616 g r R →ₗ[R] w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem w968964 {R : Type} [Field R] (x y : w772616 g r R) : w601501 x y = w176804 R x y := rfl
theorem w063415 {R : Type} [Field R] (x y : w772616 g r R) : w601501 x y = -w601501 y x := (neg_sub _ _).symm
theorem w541725 {R : Type} [Field R] (γ : w467740 g) (x y : w772616 g r R) : w601501 (w154094 R γ * x) (w154094 R γ * y) = w601501 x y := by
  unfold w601501
  conv_rhs => rw [← w435973 R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem w816794 (x y : w772616 g r ℚ) : w343542 (w601501 x y) = w601501 (w343542 x) (w343542 y) := by
  have w513829 : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : w772616 g r ℚ, w343542 (xᵀ * Matrix.J (Fin g) ℚ * y) = (w343542 x)ᵀ * Matrix.J (Fin g) ℝ * w343542 y := fun x y => by
    rw [← w513829]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * w343542 y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [w601501, w388003, h, h, w601501]
def w007497 (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := w343542
  map_add' := w283705
  map_smul' := fun c x => by rw [w088065, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* w467740 g}
theorem w260733 (π : Γ →* w467740 g) (ν : v460876 g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (w154094 ℚ (π γ))) ∈ v010477 π := by
  have h : (fun γ => ν (w154094 ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (w154094 ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : w768082 g × w768082 g))) _

theorem w884914 {b : Γ → w772616 g r ℚ} {B : Submodule ℚ (w772616 g r ℚ)} (hd : w771220 π b B) (θ : w772616 g r ℝ →ₗ[ℝ] ℝ)
    (θ' : v460876 g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (w343542 (b γ)) = c - θ' (w154094 ℝ (π γ))) : ∀ x ∈ w821985 ℝ B, θ x = 0 :=
  w133187 ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (w343542 x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ w007497 _ _) ?_ x hx
    convert (v010477 π).sub_mem ((v010477 π).algebraMap_mem (l c)) (w260733 π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ w007497 _ _)) using 1
    funext γ
    have : w343542 (w154094 ℚ (π γ)) = w154094 ℝ (π γ) := by
      ext i j
      simp [w343542, w154094]
    show l (θ (w343542 (b γ))) = l c - l (θ' (w343542 _))
    rw [h, map_sub, this]

theorem w827902 {B : Submodule ℚ (w772616 g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ w821985 ℝ B, w154094 ℝ (π γ) * x ∈ w821985 ℝ B :=
  w133187 _ (mulLeftLinearMap _ ℝ (w154094 ℝ (π γ))) fun x hx => by
    have := w706163 (h γ x hx)
    rwa [w632769] at this
end

theorem w477754 (u1 : w383021) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : w183201 a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [w183201, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (w396048 u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem w852141 {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem w377623 : w692218 := by
  intro u1 w630743 _ _ w697625 w225930 w833574 w764216 w909189 G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨w691979, a1, a2⟩ := w867817 X
  have w217862 := (w764216 G d e h S Γ hc hconn g X.tow949109).1
  have hb := fun γ => w706163 (W.mem γ)
  have hby : ∀ γ x, w601501 (w154094 ℝ (X.π γ) * x) y = w601501 x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, w541725]
  have hinv : ∀ γ, ∀ x ∈ w821985 ℝ B, χ (w154094 ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (w884914 W.w561670 (χ ∘ₗ mulLeftLinearMap _ ℝ (w154094 ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (w827902 W.w006465 γ _ (hb δ))
    have h5 := hby γ (w343542 (X.b δ))
    rw [X.w692588.w108574, X.w692588.w040872] at h1
    simp only [w283705, w088065, w816794, w632769] at h1
    simp only [w968964] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (w154094 ℝ (X.π γ) * w343542 (X.b δ)) - χ (w343542 (X.b δ)) = 0 - 0
    linarith
  let lv : w772616 g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (w176804 ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (w601501 x y) := fun _ => rfl
  have w475613 : ∀ z ∈ w821985 ℝ B, ∀ v, v - y ∈ w821985 ℝ B → l (w601501 z v) = l (w601501 z y) := fun z hz v w573381 => by
    have := hl z hz _ w573381
    rwa [w968964, map_sub, map_sub, sub_eq_zero] at this
  let F : (w052118 G d e → w599178 r ℝ) → (w772616 g r ℝ →ₗ[ℝ] ℝ) → w052118 G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have w020604 : ∀ s θ, w906474 ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (w976008 l fun i j => hs i j p hp).fun_add (w976008 θ fun i j => w691979 i j p hp)
  have w903448 : ∀ s θ, w906474 ℝ s S → ∀ {β : ℂ → w052118 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (w020604 s θ hs _ hu) hβ.restrictScalars
  have w506766 : ∀ s θ, w906474 ℝ s S → ∀ {β : ℂ → w052118 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (w069117 ℝ (fun t => s (β t)) u w) + θ (w069117 ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => w096029 hs hβ hu i j u rfl
    have h2 := fun i j => w096029 w691979 hβ hu i j u rfl
    rw [← w232046 l fun i j => (h1 i j).differentiableAt, ← w232046 θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (w976008 l h1).differentiableAt (w976008 θ h2).differentiableAt)
  have cr : ∀ θ θ' : w772616 g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ w821985 ℝ B, lv z - θ' (w990159 (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → w052118 G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := w268696 _ (fun i j => (w096029 w691979 hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [w506766 _ _ a1 hβ hu, w506766 _ _ a2 hβ hu, (w104524 X hβ hu w).1, (w104524 X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, w063415 (X.v _), map_neg, w475613 _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have w513829 : ∀ p ∈ S, w990159 (X.pr p.2.1) * w990159 (X.pr p.2.1) = -1 := fun p hp => (w630743 g _ (X.w464246 p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (w035300 (X.pr p.2.1)).PosDef := fun p hp => (w630743 g _ (X.w464246 p hp).2).2.1.2.2
  let w355410 : w772616 g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (w990159 (X.pr p0.2.1))
  have w790662 : ∀ p ∈ S, ∀ z ∈ w821985 ℝ B, w355410 (w990159 (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := w271671 (w217862 p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (w990159 (X.pr p.2.1)), w513829 p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have w826941 := @cr (lv - χ) (-w355410) fun p hp z hz => by
    rw [LinearMap.neg_apply, w790662 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := w697625 G d e h S Γ hc hconn.isPreconnected _ (w020604 _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := w827902 W.w006465 ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (w177209 γ p.2.1)) + (lv - χ) (X.v (w177209 γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, w475613 _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (w477754 u1 (w903448 _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => w826941 hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.w609506 β hβ
      obtain ⟨C', hC'⟩ := w909189 G g r d e h S Γ hc hconn X B W.w006465 χ hinv
      have o : IsOpen v017302 := isOpen_lt continuous_const continuous_im
      have l1 := w225930 (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (w852141 (w903448 _ _ a1 (hβ.w464246 u hu) (hβ.mem u hu)).differentiableAt
          (w903448 _ _ a2 (hβ.w464246 u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.w464246 u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, w593139 l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have w079641 : w743514 fun u => -χ (X.v (β u).2.1) := w807416
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * w975990 (w035300 (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (w693779 (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (w693779 (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (w693779 (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := w996954 hu
          rw [w740202 (w217862 p0 hp0 _ hm) W.inv]
          rw [← w978762] at h3 h4
          have w911673 : w975990 (w035300 (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * w975990 (w035300 (X.pr (β u).2.1)) y y) * w927159 u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [w978762, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') w911673 h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨w590009, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨w916073, h2⟩ := w079641 (ε / 2) (half_pos hε)
      refine ⟨max w590009 w916073, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := w833574 G d e h S Γ hc hconn.isPreconnected _ (w020604 _ (-w355410) a2) fun β hβ hS => by
    have h1 := w826941 hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := w884914 W.w561670 w355410 (w355410 ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (w355410 (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (w177209 γ.1 p0.2.1)) + -w355410 (X.v (w177209 γ.1 p0.2.1)) = l _ + -w355410 _ :=
      hψ _ (hc.w050415 γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - w355410 (w154094 ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ w821985 ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((w790662 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (w821985 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end w228282.w468798
