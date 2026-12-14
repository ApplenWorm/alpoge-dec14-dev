import Mathlib
import P.M99586
import P.M59818
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

theorem w978762 (H : v460876 g ℝ) (x y : w772616 g r ℝ) : w975990 H x y = (xᵀ * (H * y)).trace := by rw [w975990, Matrix.mul_assoc]

theorem w807416 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ v017302, φ u ^ 2 ≤ C * w927159 u) : w743514 φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ v017302 := zero_lt_one.trans_le a1
  have a3 : w927159 u ≤ 5 * u.im := by
    rw [w927159, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have w560602 := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (w996954 hu)) (abs_nonneg C)
  exact w865629 (by nlinarith [h u hu]) (by positivity)
where w865629 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem w827753 {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : w183201 f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [w183201, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem w360386 {H : v460876 g ℝ} (hH : H.PosDef) (P : w772616 g r ℝ →ₗ[ℝ] w772616 g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, w975990 H (P x) y = w975990 H x (P y)) (x : w772616 g r ℝ) : w975990 H (x - P x) (x - P x) ≤ w975990 H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (w693779 hH (P x)).1
  simp only [w978762, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem w685378 (R : Type) [CommRing R] (γ δ : w467740 g) : w154094 R (γ * δ) = w154094 R γ * w154094 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w747523 (R : Type) [CommRing R] : w154094 R (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w632769 (γ : w467740 g) (x : w772616 g r ℚ) : w343542 (w154094 ℚ γ * x) = w154094 ℝ γ * w343542 x := by
  ext i j
  simp [w343542, w154094, Matrix.mul_apply]
theorem w388003 {m n : Type} (x y : Matrix m n ℚ) : w343542 (x - y) = w343542 x - w343542 y := by
  ext i j
  simp [w343542]
theorem w283705 {m n : Type} (x y : Matrix m n ℚ) : w343542 (x + y) = w343542 x + w343542 y := by
  ext i j
  simp [w343542]
theorem w088065 {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : w343542 (c • x) = (c : ℝ) • w343542 x := by
  ext i j
  simp [w343542]
theorem w706163 {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : w343542 x ∈ w821985 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem w133187 {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (w343542 x) ∈ N) : ∀ x ∈ w821985 ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem w271671 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* w467740 g} {a : v460876 g ℝ} (h : w626047 π ℝ a)
    (χ : w772616 g r ℝ →ₗ[ℝ] V) {x : w772616 g r ℝ} (hx : ∀ γ, χ (w154094 ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem w740202 {Γ : Type} [Group Γ] {π : Γ →* w467740 g} {v v' : w541248 g} (h : w626047 π ℝ (w990159 v - w990159 v'))
    {x : w772616 g r ℝ} (hx : ∀ γ, w154094 ℝ (π γ) * x = x) : w975990 (w035300 v) x x = w975990 (w035300 v') x x := by
  have := w271671 h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [w978762, w035300, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}
  (X : w237768 h S Γ g r)
theorem w867817 : w906474 ℝ (fun p : w052118 G d e => X.v p.2.1) S ∧ w906474 ℝ (fun p : w052118 G d e => X.s₁ p.2.1) S ∧
    w906474 ℝ (fun p : w052118 G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : w052118 G d e, AnalyticAt ℂ (fun p : w052118 G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => w096029 (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => w096029 (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => w096029 (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem w104524 {β : ℂ → w052118 G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    w069117 ℝ (fun t => X.v (β t).2.1) u (I * w) = -(w990159 (X.pr (β u).2.1) * w069117 ℝ (fun t => X.v (β t).2.1) u w) ∧
    w069117 ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = w069117 ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • w601501 (X.v (β u).2.1) (w069117 ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(w910286 h1 a rfl w).1, (w910286 h1 a rfl w).2, (w910286 h2 a rfl w).1, (w910286 h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem w430310 : w439603 := by
  intro u1 w630743 w030712 w437510 w697625 sq w833574 w306260 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, w042049, w182631⟩ := w306260 G g r d e h S Γ hc hconn X K hK
  let Q : w772616 g r ℝ →ₗ[ℝ] w772616 g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : w772616 g r ℝ →ₗ[ℝ] w772616 g r ℝ :=
    { toFun := fun z => of fun i j => w975990 (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [w975990, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [w975990] }
  have hT : ∀ p ∈ S, ∀ x, w035300 (X.pr p.2.1) * Q x = T (-(w990159 (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := w182631 p hp (single i j 1) x
    have h2 : (w035300 (X.pr p.2.1) * Q x) i j = w975990 (w035300 (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [w978762, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = w975990 _ _ _
    simp only [hQ, w978762, w035300, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (w035300 (X.pr p.2.1)).PosDef := fun p hp => (w630743 g _ (X.w464246 p hp).2).2.1.2.2
  have w691979 := (w867817 X).1
  have w309507 : w906474 ℝ (fun p : w052118 G d e => w990159 (X.pr p.2.1)) S := fun i j p hp =>
    w096029 (w030712 g).2.1 (w219284 X.tow949109 hp) (X.w464246 p hp).2 i j p rfl
  have aH : w906474 ℝ (fun p : w052118 G d e => w035300 (X.pr p.2.1)) S := (w877928 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) w309507).1
  have ay := (w877928 Q w691979).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (w177209 γ.1 p.2.1)) = w154094 ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, w042049, p2 _ (w706163 (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : w052118 G d e → ℝ := fun p => √(1 + w975990 (w035300 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ w975990 (w035300 (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    w978762 _ _ _ ▸ (w693779 (hpos p hp) _).1
  have key : ∀ (β : ℂ → w052118 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ w183201 (fun t => φ (β t)) u ∧ (w183201 (fun t => φ (β t)) u = 0 → w069117 ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (w096029 aH hβ hu) (w096029 w309507 hβ hu) (w096029 ay hβ hu)
      (w096029 (w877928 T w691979).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (w219284 X.tow949109 ht) hβ'
      obtain ⟨h1, h2⟩ := w910286 (w030712 g).2.1 hτ (X.w464246 _ ht).2 w
      have h3 : w990159 (X.pr (β t).2.1) * w990159 (X.pr (β t).2.1) = -1 := (w630743 g _ (X.w464246 _ ht).2).2.1.1
      refine ((w877928 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (w096029 w309507 hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (w437510 g _ (X.w464246 _ ht).2 _).1, ← h1, w035300, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (w990159 _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(w877928 Q (w096029 w691979 hβ' ht)).2 t rfl, (w877928 T (w096029 w691979 hβ' ht)).2 t rfl,
        (w104524 X hβ' ht w).1, hT _ ht]
  have hφ := w697625 G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : w052118 G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (w976008 (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : w154094 ℝ (X.π ⟨γ, hγ⟩)⁻¹ * w154094 ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← w685378, inv_mul_cancel, w747523]
      have h2 : (w154094 ℝ (X.π ⟨γ, hγ⟩))ᵀ * w035300 (X.pr (w177209 γ p.2.1)) * w154094 ℝ (X.π ⟨γ, hγ⟩) = w035300 (X.pr p.2.1) := by
        rw [X.w163620 ⟨γ, hγ⟩ p hp, w035300, w035300, ((w030712 g).2.2 _).2 _ (X.w464246 p hp).2, w919917]
        conv_rhs => rw [← w435973 ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, w468274]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [w975990, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.w609506 β hβ
      refine w807416 (C := 1 + C) fun u hu => ?_
      have h1 := w360386 (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (w182631 _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, w996954 hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact w833574 G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (w827753 (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.w050415 γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem w007779 : w289572 := by
  intro w630743 w764216 w306260 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (w772616 g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = w154094 ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, w154094 ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, w042049, w182631⟩ := w306260 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (w154094 ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, w685378, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ w821985 ℝ K, χ z = 0 := w133187 ⊥ χ fun z hz => by
    show χ (w343542 z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [w388003, w632769, map_sub, hχ γ _ (w706163 hx), sub_self]
    | zero => rw [← sub_self 0, w388003, sub_self, map_zero]
    | add x y _ _ hx hy => rw [w283705, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [w088065, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ w821985 ℝ B, w154094 ℝ (X.π γ) * x - x ∈ w821985 ℝ K := fun γ =>
    w133187 _ (mulLeftLinearMap _ ℝ (w154094 ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := w706163 (hK γ x hx)
      rwa [w388003, w632769] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (w035300 (X.pr p.2.1)).PosDef := fun p hp => (w630743 g _ (X.w464246 p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : w772616 g r ℝ, ∀ z, χ z = (zᵀ * (w035300 (X.pr p0.2.1) * μ)).trace :=
    ⟨(w035300 (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, w593139 χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (w035300 (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, w154094 ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, w042049, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := w946459 (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← w978762,
    w740202 ((w764216 G d e h S Γ hc hconn g X.tow949109).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (w360386 (hpos p hp) P (fun x => p2 _ (p1 x)) (w182631 p hp) x)
    (w693779 (hpos p0 hp0) μ).1)

end w228282.w468798
