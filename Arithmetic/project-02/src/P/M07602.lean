import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

theorem w551983 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin g) (Fin g) ℂ, H = B.conjTranspose * B := by
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, w477127⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hH.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hH.nonneg)
  refine ⟨X, ?_⟩
  rw [← w477127, ← Matrix.star_eq_conjTranspose, hX.star_eq]

theorem w031587 {X : Type} {n : ℕ} (U : w166840 X n) {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.v296260 f = U.v296260 f' := by
  unfold w166840.v296260
  congr 1
  ext ξ
  exact tsum_congr fun x => h x.1 x.2.1

theorem w901983 {X : Type} {n : ℕ} (U : w166840 X n) {f : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = 0) : U.v296260 f = 0 := by
  rw [w031587 U (f' := fun _ => 0) h]
  simp [w166840.v296260]

theorem w384632 {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : w166840 Y 1)
    (h : Fin g → Y → ℂ) (hh : ∀ i, F.w750543 (h i)) (c : Fin g → ℂ) :
    F.w750543 fun y => ∑ i, c i * h i y := by
  intro O σ hσ
  have e : ((fun y => ∑ i, c i * h i y) ∘ σ) = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  have hs := DifferentiableOn.sum (u := Finset.univ) fun i _ => (hh i O σ hσ).const_mul (c i)
  convert hs using 1
  ext ξ
  simp

theorem w185442 {Y : Type} {g : ℕ} (Ω : Set Y) (h : Fin g → Y → ℂ)
    (hind : ∀ c : Fin g → ℂ, (∀ y ∈ Ω, ∑ i, c i * h i y = 0) → c = 0) :
    ∃ y : Fin g → Y, (∀ j, y j ∈ Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0 := by
  classical
  let v : Ω → (Fin g → ℂ) := fun y i => h i y.1
  have w477261 : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, hfp⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 w713276) inferInstance
    apply w029106
    have hc := hind (fun i => f (fun j => if i = j then 1 else 0)) (by
      intro y hy
      have h1 : f (v ⟨y, hy⟩) = 0 := by
        have hm : f (v ⟨y, hy⟩) ∈ Submodule.map f (Submodule.span ℂ (Set.range v)) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        rw [hfp] at hm
        exact (Submodule.mem_bot ℂ).1 hm
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun hc i]; simp
  obtain ⟨κ, a, -, w487726, hli⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli (by rw [w487726, w477261])
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨fun j => (a (e.symm j)).1, fun j => (a (e.symm j)).2, ?_⟩
  have w991175 : LinearIndependent ℂ (Matrix.of fun i j => h i (a (e.symm j)).1).col :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit] at w991175
  exact ((Matrix.isUnit_iff_isUnit_det _).1 w991175).ne_zero

open Matrix in
theorem w137616 {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : w166840 Y 1)
    (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) (hF : w153010 F h H) :
    ∃ (h' : Fin g → Y → ℂ) (B N : Matrix (Fin g) (Fin g) ℂ), w153010 F h' 1 ∧
      (∀ j y, h j y = ∑ i, B i j * h' i y) ∧ (∀ i y, h' i y = ∑ j, N j i * h j y) ∧
      ‖N.det‖ ^ 2 * H.det.re = 1 := by
  classical
  obtain ⟨B, w252779⟩ := w551983 H hF.1.posSemidef
  have w599243 : H.det = star B.det * B.det := by
    rw [w252779, Matrix.det_mul, Matrix.det_conjTranspose]
  have w774246 : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).1 hF.1.isUnit).ne_zero
  have hd : B.det ≠ 0 := fun h0 => w774246 (by rw [w599243, h0, mul_zero])
  have w955620 : IsUnit B.det := isUnit_iff_ne_zero.2 hd
  have hNB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B w955620
  have hBN : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B w955620
  have w895817 : ∀ (c : Fin g → ℂ) y,
      ∑ i, c i * (∑ j, B⁻¹ j i * h j y) = ∑ j, (B⁻¹ *ᵥ c) j * h j y := by
    intro c y
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i y => ∑ j, B⁻¹ j i * h j y, B, B⁻¹,
    ⟨Matrix.PosDef.one, fun i => w384632 F h hF.2.1 _, ?_, ?_⟩, ?_, fun i y => rfl, ?_⟩
  · intro f hf
    obtain ⟨c, hc⟩ := hF.2.2.1 f hf
    refine ⟨B *ᵥ c, fun y hy => ?_⟩
    rw [hc y hy, w895817, Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
  · intro c
    have e : (fun y => ‖∑ i, c i * ∑ j, B⁻¹ j i * h j y‖ₑ ^ 2) =
        fun y => ‖∑ j, (B⁻¹ *ᵥ c) j * h j y‖ₑ ^ 2 := by
      funext y
      rw [w895817]
    have hq : star (B⁻¹ *ᵥ c) ⬝ᵥ H *ᵥ (B⁻¹ *ᵥ c) =
        star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ c := by
        rw [w252779, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBN, Matrix.mul_one,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec, hBN,
          Matrix.one_mulVec]
    rw [e, hF.2.2.2 (B⁻¹ *ᵥ c), hq]
  · intro j y
    calc h j y = ∑ k, (B⁻¹ * B) k j * h k y := by rw [hNB]; simp [Matrix.one_apply]
      _ = ∑ i, B i j * ∑ k, B⁻¹ k i * h k y := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', w599243, Complex.star_def, Complex.conj_mul',
      norm_inv]
    have hn : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
    norm_cast
    field_simp

def w595244 {g : ℕ} (f : Fin g → Fin g) : ℂ :=
  ((1 : Matrix (Fin g) (Fin g) ℂ).submatrix f id).det

theorem w969581 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (f : Fin g → Fin g) :
    (A.submatrix f id).det = w595244 f * A.det := by
  rw [w595244, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem w999055 (g : ℕ) :
    ∑ f : Fin g → Fin g, ‖w595244 f‖ ^ 2 = (g.factorial : ℝ) := by
  classical
  have hz : ∀ f ∈ (Finset.univ : Finset (Fin g → Fin g)),
      f ∉ Finset.univ.image (fun σ : Equiv.Perm (Fin g) => (σ : Fin g → Fin g)) →
        ‖w595244 f‖ ^ 2 = 0 := by
    intro f _ hf
    have hni : ¬ Function.Injective f := by
      intro hinj
      exact hf (Finset.mem_image.2
        ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, rfl⟩)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, w713276⟩ := hni
    have h0 : w595244 f = 0 :=
      Matrix.det_zero_of_row_eq w713276 (by
        show (fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f i) (id k)) =
          fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f j) (id k)
        rw [hij])
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_image (fun σ _ τ _ h => DFunLike.coe_injective h)]
  have h1 : ∀ σ : Equiv.Perm (Fin g), ‖w595244 (σ : Fin g → Fin g)‖ ^ 2 = 1 := by
    intro σ
    rw [w595244, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp [h1, Fintype.card_perm]

def w010595 (l g : ℕ) : (Fin (l * g) → Fin g) ≃ (Fin l → Fin g → Fin g) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem w699679 {l g : ℕ} (I : Fin (l * g) → Fin g) (m : Fin l) (k : Fin g) :
    w010595 l g I m k = I (finProdFinEquiv (m, k)) := rfl

theorem w148746 {l g : ℕ} (φ : (Fin g → Fin g) → ℝ) :
    ∑ I : Fin (l * g) → Fin g, ∏ m, φ (w010595 l g I m) = (∑ f, φ f) ^ l := by
  classical
  rw [Equiv.sum_comp (w010595 l g) (fun J => ∏ m, φ (J m)),
    ← Fintype.prod_sum (fun (_ : Fin l) f => φ f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem w861999 {Y : Type} {l g : ℕ} (h' : Fin g → Y → ℂ) (y : Fin g → Y)
    (I : Fin (l * g) → Fin g) :
    ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
    ∏ m, ((Matrix.of fun i j => h' i (y j)).submatrix (w010595 l g I m) id).det := by
  classical
  have e1 : ∀ σ : Fin l → Equiv.Perm (Fin g),
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
        ∏ m, ∏ k, h' (w010595 l g I m k) (y (σ m k)) := by
    intro σ
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
  simp_rw [e1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ k, h' (w010595 l g I m k) (y (τ k)))]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem w559622 : w508157 := by
  intro _ hT g l Y _ F h H hF hB
  classical
  obtain ⟨h', B, N, hB', w659220, hh', w557112⟩ := w137616 F h H hB
  have hT' := hT g (l * g) Y F h' hF hB'
  refine ⟨w185442 F.Ω h ?_, ?_, ?_⟩
  · intro c hc
    by_contra w713276
    have hm := hB.2.2.2 c
    rw [w901983 F (fun y hy => by simp [hc y hy])] at hm
    have hpos := hB.1.re_dotProduct_pos w713276
    have hle := ENNReal.ofReal_eq_zero.1 hm.symm
    simp only [RCLike.re_to_complex] at hpos
    linarith
  · have e : (fun y : Fin (l * g) → Y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) =
        fun y => ‖∑ I : Fin (l * g) → Fin g,
          (∏ j, B (I j) (finProdFinEquiv.symm j).2) * ∏ j, h' (I j) (y j)‖ₑ ^ 2 := by
      funext y
      simp_rw [w659220]
      rw [Fintype.prod_sum]
      simp_rw [Finset.prod_mul_distrib]
    rw [e, hT'.1]
    exact ENNReal.ofReal_lt_top
  · intro G hG w723505
    obtain ⟨d, hd⟩ := hT'.2 G hG w723505
    have w749115 : (v440608 F (l * g)).v296260 (fun y => ‖G y‖ₑ ^ 2) = ENNReal.ofReal (w142498 d) := by
      rw [← hT'.1 d]
      exact w031587 _ fun y hy => by rw [hd y hy]
    set w988070 : ℂ := ∑ I, d I * ∏ m, w595244 (w010595 l g I m) with w218222
    refine ⟨w988070 * N.det ^ l, fun y hy => ?_, ?_⟩
    · have hA : (Matrix.of fun i j => h' i (y j)).det =
          N.det * (Matrix.of fun i j => h i (y j)).det := by
        rw [← Matrix.det_transpose N, ← Matrix.det_mul]
        congr 1
        ext i j
        simp [Matrix.mul_apply, hh']
      calc v365672 G y = ∑ σ : Fin l → Equiv.Perm (Fin g),
            ∑ I, d I * ((∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) := by
            unfold v365672
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hd (fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
              (fun j => hy _), Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ => by ring
        _ = ∑ I, d I * ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ = ∑ I, d I * ((∏ m, w595244 (w010595 l g I m)) *
            (Matrix.of fun i j => h' i (y j)).det ^ l) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [w861999]
            simp_rw [w969581]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = w988070 * N.det ^ l * (Matrix.of fun i j => h i (y j)).det ^ l := by
            rw [hA, mul_pow, w218222, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun I _ => by ring
    · have hnorm : ‖w988070 * N.det ^ l‖ ^ 2 * H.det.re ^ l = ‖w988070‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        have e : (‖w988070‖ * ‖N.det‖ ^ l) ^ 2 * H.det.re ^ l =
            ‖w988070‖ ^ 2 * (‖N.det‖ ^ 2 * H.det.re) ^ l := by ring
        rw [e, w557112, one_pow, mul_one]
      have h1 : ‖w988070‖ ≤ ∑ I, ‖d I‖ * ‖∏ m, w595244 (w010595 l g I m)‖ := by
        rw [w218222]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun I => ‖d I‖)
        (fun I => ‖∏ m, w595244 (w010595 l g I m)‖)
      have h3 : ∑ I : Fin (l * g) → Fin g, ‖∏ m, w595244 (w010595 l g I m)‖ ^ 2 =
          (g.factorial : ℝ) ^ l := by
        simp_rw [norm_prod, ← Finset.prod_pow]
        rw [w148746 (fun f => ‖w595244 f‖ ^ 2), w999055]
      have hcs : ‖w988070‖ ^ 2 ≤ (g.factorial : ℝ) ^ l * w142498 d := by
        calc ‖w988070‖ ^ 2 ≤ (∑ I, ‖d I‖ * ‖∏ m, w595244 (w010595 l g I m)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := h2
          _ = (g.factorial : ℝ) ^ l * w142498 d := by rw [h3, mul_comm]; rfl
      rw [hnorm, w749115]
      calc ENNReal.ofReal (‖w988070‖ ^ 2) ≤ ENNReal.ofReal ((g.factorial : ℝ) ^ l * w142498 d) :=
            ENNReal.ofReal_le_ofReal hcs
        _ = (g.factorial : ℝ≥0∞) ^ l * ENNReal.ofReal (w142498 d) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_natCast]

end w439130.w705092.w303889
