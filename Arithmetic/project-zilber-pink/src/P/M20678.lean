import P.M89608
import P.M48218
import P.M19561
import P.M19542
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace v805736.w418758
open Matrix Complex w810138 v805736.w199456 Filter Topology Metric
variable {g : ℕ}

instance w393319 (g : ℕ) : MulAction (w467740 g) (w499241 g) where
  smul γ τ := ⟨v089970 γ.1 τ.1, w893910 γ τ.2⟩
  one_smul _ := Subtype.ext v834731
  mul_smul a b τ := Subtype.ext (w963817 a b τ.2)
def v475459 (τ σ : w300491 g) : ℂ := (-I • (τ - w199037 σ)).det
def o153732 (τ : w300491 g) : ℝ := √(2 ^ g * (τ.map im).det)
def v099498 (τ : w300491 g) : v460876 g ℂ := fromCols (w073643 τ) (w073643 (w199037 τ))
theorem w003788 {τ : w300491 g} (h : τ ∈ w499241 g) : 0 < o153732 τ ∧ o153732 τ * o153732 τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem w593849 {τ : w300491 g} (h : τ ∈ w499241 g) : v475459 τ τ = (o153732 τ * o153732 τ : ℝ) := by
  have e : -I • (τ - w199037 τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [w199037, two_mul]
  rw [v475459, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (w003788 h).2]
  rfl
theorem v908891 {a b : w300491 g} {s t : ℂ} {A B : v460876 g ℂ} (ha : A * w073643 a = s • w073643 a) (hb : B * w073643 b = t • w073643 b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (w073643 a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * w073643 b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (w073643 a)ᵀ * (J (Fin g) ℂ * w073643 b) = b - a := by
    simp [w073643, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (w073643 a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((w073643 a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem w500169 (τ : w300491 g) : (w073643 τ).map (starRingEnd ℂ) = w073643 (w199037 τ) := by
  ext (i | i) j <;> simp [w073643, w199037, one_apply, apply_ite (starRingEnd ℂ)]
theorem w534740 (τ : w300491 g) : w199037 (w199037 τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem w046573 {τ : w300491 g} (h : τ ∈ w499241 g) : toC (w040329 τ) * w073643 τ = I • w073643 τ ∧
    toC (w040329 τ) * w073643 (w199037 τ) = -I • w073643 (w199037 τ) ∧ toC (w814766 τ) = -(J (Fin g) ℂ * toC (w040329 τ)) ∧
    (J (Fin g) ℂ * toC (w040329 τ))ᵀ = J (Fin g) ℂ * toC (w040329 τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (w550940 g).1 τ h
  have e : toC (w040329 τ) * w073643 τ = I • w073643 τ := (h2 _).2 rfl
  have w513829 : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have w694113 : toC (w814766 τ) = -(J (Fin g) ℂ * toC (w040329 τ)) := by
    rw [← w513829]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, w694113, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (w040329 τ)).map (starRingEnd ℂ) = toC (w040329 τ) from Matrix.ext fun _ _ => conj_ofReal _, w500169] at this
    rw [this, ← w500169]
    ext i j
    simp
  · rw [← transpose_neg, ← w694113]
    exact congrArg toC (show (w814766 τ)ᵀ = w814766 τ from h1.1.eq)
theorem w635364 {τ σ : w300491 g} (h : τ ∈ w499241 g) (h' : σ ∈ w499241 g) :
    ‖(v099498 σ).det‖ * |w026565 (w814766 τ) (w814766 σ)| * ‖(v099498 τ).det‖ = ‖v475459 τ σ‖ * ‖v475459 τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := w046573 h
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w046573 h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (w199037 σ)ᵀ = w199037 σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (w814766 τ + w814766 σ)) = (2 : ℂ)⁻¹ • (toC (w814766 τ) + toC (w814766 σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (v099498 σ) = fromCols (w073643 (w199037 σ)) (w073643 σ) := by
    rw [RingHom.mapMatrix_apply, v099498, fromCols_map, w500169, w500169, w534740]
  have e2 : ((starRingEnd ℂ).mapMatrix (v099498 σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (w814766 τ + w814766 σ)) * v099498 τ =
      fromBlocks (-I • (τ - w199037 σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - w199037 σ))) := by
    rw [e0, e1, a3, w462446, v099498, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, v908891 w583709 a1 w810668 s2, v908891 w583709 a2 w810668 s2,
      v908891 w747348 a1 w810668 s1, v908891 w747348 a2 w810668 s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [w199037]
  have w694113 := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at w694113
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact w694113
theorem w845097 {τ σ : w300491 g} (h : τ ∈ w499241 g) (h' : σ ∈ w499241 g) : 1 ≤ w026565 (w814766 τ) (w814766 σ) ∧
    (w026565 (w814766 τ) (w814766 σ) ≤ 1 → w814766 τ = w814766 σ) ∧ (∀ v, v ⬝ᵥ w814766 σ *ᵥ v ≤ 4 * w026565 (w814766 τ) (w814766 σ) ^ 2 * (v ⬝ᵥ w814766 τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ w814766 σ *ᵥ v ≤ κ * (v ⬝ᵥ w814766 τ *ᵥ v)) → w026565 (w814766 τ) (w814766 σ) ≤ κ ^ Fintype.card (w613553 g) :=
  w396367 ((w550940 g).1 τ h).2.2.1 ((w550940 g).1 σ h').2.2.1 ((w550940 g).1 τ h).2.2.2.1 ((w550940 g).1 σ h').2.2.2.1
abbrev w156232 (x y : w499241 g) : ℝ := w687699 (fun x y : w499241 g => v475459 x.1 y.1) (fun x => o153732 x.1) x y
theorem w324234 (x y : w499241 g) : w156232 x y ^ 2 = w026565 (w814766 x.1) (w814766 y.1) ∧ 1 ≤ w156232 x y := by
  have f : ∀ τ ∈ w499241 g, ‖(v099498 τ).det‖ = o153732 τ * o153732 τ := fun τ h => by
    have e := w635364 h h
    rw [w026565, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((w550940 g).1 τ h).2.2.2.1, abs_one, mul_one, w593849 h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := w635364 x.2 y.2
  have p := (w003788 x.2).1
  have q := (w003788 y.2).1
  have d := (w845097 x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : w156232 x y ^ 2 = w026565 (w814766 x.1) (w814766 y.1) := by
    rw [w156232, w687699, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem w784481 (γ : w467740 g) : Function.Surjective (toR (v886128 γ.1)).mulVec ∧ ∀ τ ∈ w499241 g, ∀ v,
    (toR (v886128 γ.1) *ᵥ v) ⬝ᵥ w814766 (v089970 γ.1 τ) *ᵥ (toR (v886128 γ.1) *ᵥ v) = v ⬝ᵥ w814766 τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := w465531 g
  have w513829 : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, w513829] at e
  replace e : (toR (v886128 γ.1))ᵀ * J (Fin g) ℝ * toR (v886128 γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (v886128 γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, w814766, w814766, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def w444670 (g : ℕ) : Prop := ∀ γ : w467740 g, ∀ τ ∈ w499241 g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((v089970 γ.1 τ).map im).det = (τ.map im).det
theorem v569334 (hP : w444670 g) (Δ : Subgroup (w467740 g)) :
    v268372 (fun x y : w499241 g => v475459 x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => o153732 x.1 := by
  have pos : ∀ (x : w499241 g) v, 0 ≤ v ⬝ᵥ w814766 x.1 *ᵥ v := fun x v =>
    ((w550940 g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : w499241 g) v, v ⬝ᵥ w814766 y.1 *ᵥ v ≤ 4 * w156232 x y ^ 4 * (v ⬝ᵥ w814766 x.1 *ᵥ v) ∧
      v ⬝ᵥ w814766 x.1 *ᵥ v ≤ 4 * w156232 x y ^ 4 * (v ⬝ᵥ w814766 y.1 *ᵥ v) := fun x y v => by
    rw [show w156232 x y ^ 4 = (w156232 x y ^ 2) ^ 2 by ring, (w324234 x y).1]
    exact ⟨(w845097 x.2 y.2).2.2.1 v, w030273 (w814766 y.1) (w814766 x.1) ▸ (w845097 y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (w003788 x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => w593849 x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (w613553 g), 4 * Fintype.card (w613553 g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((w465531 g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (w003788 (γ • x).2).1.le (norm_nonneg _)) (w003788 x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (w003788 (γ • x).2).2, (w003788 x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((v089970 γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (w324234 x y).2.lt_of_ne fun e => h (Subtype.ext ((w550940 g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((w845097 x.2 y.2).2.1 (by rw [← (w324234 x y).1, ← e, one_pow]))
    simpa only [w814766, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (w324234 x y).2
    have a2 := (w324234 (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have w560602 := (w845097 (γ • y).2 y.2).2.2.2 (16 * (w156232 x y * w156232 (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (w784481 γ.1).1 v
      have w747348 := (cmp (γ • x) y (toR (v886128 γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ w814766 (γ • x).1 *ᵥ _ = _ from (w784481 γ.1).2 x.1 x.2 w] at w747348
      rw [show _ ⬝ᵥ w814766 (γ • y).1 *ᵥ _ = _ from (w784481 γ.1).2 y.1 y.2 w]
      exact w747348.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (w324234 _ _).1, mul_pow 16, ← pow_mul] at w560602
    exact (le_self_pow₀ (w324234 _ _).2 two_ne_zero).trans w560602
  · have hp := ((w550940 g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : w613553 g × w613553 g => (w814766 y.1)⁻¹ p.1 p.1 + 4 * w814766 y.1 p.2 p.2).bddAbove
    refine w766719 (fun (δ : Δ) (p : w613553 g × w613553 g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (w324234 _ _).2)
      fun γ p => ?_
    have w747348 := (cmp (γ • y) y (toR (v886128 γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ w814766 (γ • y).1 *ᵥ _ = _ from (w784481 γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (w814766 y.1), col_apply] at w747348
    have w583709 := w885205 hp (toR (v886128 γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have w462446 : (toR (v886128 γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, v886128]
    have w810668 := one_le_pow₀ (n := 4) (w324234 (γ • y) y).2
    have w623347 := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans w810668)
    have w355749 := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le w810668
    rw [w462446] at w583709
    show _ ≤ C * w156232 (γ • y) y ^ 4
    linarith

theorem w558163 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos w575353
  have b := fun x hx => hr x (ball_subset_ball (half_le_self w575353.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def w419095 (x : Fin g → Fin g → ℂ) : w300491 g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem w584172 {x : Fin g → Fin g → ℂ} (h : of x ∈ w499241 g) : w419095 x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [w419095, of_apply, this]
  ring
theorem w369026 : Continuous (w419095 (g := g)) := continuous_matrix fun i j => by
  simp only [w419095, of_apply]
  fun_prop
theorem w027683 {c : Fin g → Fin g → ℂ} (h : w419095 c ∈ w499241 g) : ∀ᶠ x in 𝓝 c, w419095 x ∈ w499241 g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (w419095 z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((w369026.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (w419095 x).map im *ᵥ v) fun v w573381 => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, w573381⟩))] with x hx
  have s : (w419095 x).IsSymm := Matrix.ext fun i j => by simp only [w419095, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v w573381 => ?_⟩
  have n := norm_pos_iff.2 w573381
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : v460876 g ℤ) (σ τ : w300491 g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - w199037 σ * den γ τ)).det
theorem w749064 (γ : w467740 g) (σ : w300491 g) {τ : w300491 g} (h : τ ∈ w499241 g) : pm γ.1 σ τ = v475459 (v089970 γ.1 τ) σ * (den γ.1 τ).det := by
  rw [v475459, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, v089970,
    nonsing_inv_mul_cancel_right _ _ (((w465531 g).2.1 γ).2 τ h).1.isUnit, pm]
theorem w943075 (γ : v460876 g ℤ) (σ : w300491 g) : Differentiable ℂ fun x => pm γ σ (w419095 x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, w419095, of_apply,
    smul_eq_mul]
  fun_prop

structure w441095 (Δ : Subgroup (w467740 g)) (k : ℕ) (f : w300491 g → ℂ) : Prop where
  w499379 : w131941 f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ w499241 g, f (v089970 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ w499241 g, ‖f τ‖ * o153732 τ ^ k ≤ C
variable {Δ : Subgroup (w467740 g)} {k l : ℕ} {f f' : w300491 g → ℂ}
theorem w441095.const (c : ℂ) : w441095 Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem w441095.mul (h : w441095 Δ k f) (h' : w441095 Δ l f') : w441095 Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.w499379.mul h'.w499379, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (w003788 t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem w441095.v121055 (h : w441095 Δ k f) (h' : w441095 Δ k f') : w441095 Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.w499379.sub h'.w499379, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (w003788 t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem w441095.pow (h : w441095 Δ k f) (n : ℕ) : w441095 Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using w441095.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def w840499 (Δ : Subgroup (w467740 g)) (k : ℕ) (σ τ : w300491 g) : ℂ := ∑' δ : Δ, (v475459 (v089970 δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem w706738 : Continuous (o153732 (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem w636105 (σ : w300491 g) : Continuous fun τ => v475459 τ σ :=
  Continuous.matrix_det (A := fun τ : w300491 g => -I • (τ - w199037 σ)) (by fun_prop)
theorem w792720 {σ : w300491 g} (hσ : σ ∈ w499241 g) (h0 : ∀ δ : Δ, ∀ τ ∈ w499241 g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ w499241 g, ‖v475459 τ σ‖ / (o153732 τ * o153732 σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (o153732 τ * o153732 σ) ^ k ≤ u δ) : w131941 (w840499 Δ k σ) := fun c hc => by
  have c1 : w419095 c ∈ w499241 g := by
    rw [w584172 hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => o153732 (w419095 x) * o153732 σ := (w706738.comp' w369026).fun_mul continuous_const
  have w570428 := mul_pos (w003788 c1).1 (w003788 hσ).1
  have w074350 : Tendsto (fun x => ‖v475459 (w419095 x) σ‖ / (o153732 (w419095 x) * o153732 σ)) (𝓝 c) (𝓝 (‖v475459 (w419095 c) σ‖ / (o153732 (w419095 c) * o153732 σ))) :=
    (((w636105 σ).comp' w369026).norm.tendsto c).div (n1.tendsto c) w570428.ne'
  obtain ⟨u, hu, h1⟩ := h (‖v475459 (w419095 c) σ‖ / (o153732 (w419095 c) * o153732 σ) + 1)
  have d := w558163 (fun (δ : Δ) x => (pm δ.1.1 σ (w419095 x))⁻¹ ^ k) (hu.div_const ((o153732 (w419095 c) * o153732 σ / 2) ^ k)) (c := c) (by
    filter_upwards [w027683 c1, w074350.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self w570428)] with x x1 w838305 w862646 δ
    refine ⟨((w943075 δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos w570428) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos w570428).le w862646 k) (norm_nonneg _)).trans (h1 _ x1 w838305 δ))
  have e : ∀ x, of x ∈ w499241 g → w840499 Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (w419095 x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [w584172 hx, w749064 δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem w108020 (hP : w444670 g) (Δ : Subgroup (w467740 g)) (y : w499241 g) : ∀ᶠ k in atTop, w441095 Δ k (w840499 Δ k y.1) := by
  have K := v569334 hP Δ
  obtain ⟨m, hm⟩ := K.w569409 y
  obtain ⟨m', hm'⟩ := K.v832321 y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k w456038 w475049
  refine ⟨w792720 y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.v008408 k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k w475049).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [w749064 δ.1 y.1 t]
    exact mul_ne_zero (K.w713276 ⟨_, w893910 δ.1 t⟩ y) (K.w833129 δ ⟨τ, t⟩)
  · rw [w749064 δ.1 y.1 t]
    exact h.2 k w456038 ⟨τ, t⟩ b δ

theorem v709014 (hP : w444670 g) (Δ : Subgroup (w467740 g)) {y : w300491 g} (hy : y ∈ w499241 g) {T : Set (w300491 g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ w499241 g ∧ ∀ δ ∈ Δ, v089970 δ.1 y ≠ t) → ∃ k f, w441095 Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, w207706⟩ := ih h
    obtain ⟨e, e0, he⟩ := (v569334 hP Δ).v709014 ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, w066881, w894543⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((w108020 hP Δ ⟨y, hy⟩).and (w108020 hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((w441095.const (w840499 Δ (e * m) t t)).mul w066881).v121055 ((w441095.const (w840499 Δ (e * m) y t)).mul w894543)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (w207706 x hx)⟩⟩

end v805736.w418758
