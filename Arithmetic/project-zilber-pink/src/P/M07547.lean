import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private lemma w104731 (i j : Fin g) : ∃ p : w612121 g, ∀ w : w541248 g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma w014102 {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have w000881 : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [w000881] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma w121873 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : w906474 𝕜 A s) (hB : w906474 𝕜 B s)
    (hC : w906474 𝕜 C s) (hD : w906474 𝕜 D s) :
    w906474 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma w674501 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : w906474 𝕜 A s) :
    w906474 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma w662416 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : w906474 𝕜 A s)
    (hB : w906474 𝕜 B s) : w906474 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma w749119 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : w906474 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma w240045 (s : Set (w541248 g)) : w906474 ℂ (fun v : w541248 g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := w104731 (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma w716998 (s : Set (w541248 g)) :
    w906474 ℝ (fun v : w541248 g => (sym v).map re) s ∧ w906474 ℝ (fun v : w541248 g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := w104731 (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma w128242 (hJ2 : w153466) (v : w541248 g) :
    v ∈ w624951 g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma w553576 (γ : w467740 g) (b : v460876 g ℝ) :
    (w919917 ℝ γ b).map ofReal = w154094 ℂ γ * b.map ofReal * w154094 ℂ γ⁻¹ := by
  have w217862 : ∀ δ : w467740 g, (w154094 ℝ δ).map ofReal = w154094 ℂ δ := fun δ => by
    ext i j
    simp [w154094]
  have hm : ∀ M N : v460876 g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [w919917, hm, w217862]

private lemma w429169 (γ : w467740 g) : w154094 ℂ γ⁻¹ * w154094 ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : w154094 ℂ γ⁻¹ * w154094 ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem w142108 : w428749 := by
  intro w721042 hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v w573381 => ?_⟩⟩
  ·
    have w181343 : w624951 g = {v : w541248 g | ((sym v).map im).PosDef} :=
      Set.ext fun v => w128242 hJ2 v
    rw [w181343]
    refine w014102 _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := w104731 (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := w721042 ℝ (w541248 g) (w624951 g)
    obtain ⟨w795422, w588651⟩ := w716998 (g := g) (w624951 g)
    have hY : w906474 ℝ (fun v : w541248 g => ((sym v).map im)⁻¹) (w624951 g) :=
      (hinv _ _ w588651).2.2 fun v w573381 => ((w128242 hJ2 v).1 w573381).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ w795422 hY).1
    have w912141 := (hmul _ _ _ _ _ hXY w795422).1
    have hYX := (hmul _ _ _ _ _ hY w795422).1
    exact w121873 hXY (w674501 (w662416 w588651 w912141)) hY (w674501 hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := w721042 ℂ (w541248 g) (w624951 g)
    have hs := w240045 (g := g) (w624951 g)
    have hden : w906474 ℂ (fun v : w541248 g => den γ.1 (sym v)) (w624951 g) :=
      w662416 (hmul _ _ _ _ _ (w749119 _) hs).1 (w749119 _)
    have w184692 : w906474 ℂ (fun v : w541248 g => (den γ.1 (sym v))⁻¹) (w624951 g) :=
      (hinv _ _ hden).2.2 fun v w573381 => ((hJ2 g).2.2.2 γ v w573381).1
    have hnum : w906474 ℂ (fun v : w541248 g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (w624951 g) :=
      w662416 (hmul _ _ _ _ _ (w749119 _) hs).1 (w749119 _)
    have hact := (hmul _ _ _ _ _ hnum w184692).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v w573381
    have hτ : sym v ∈ w499241 g := w573381
    have hτ' : sym (w177209 γ v) ∈ w499241 g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨w873159, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : w300491 g)
    set P' := fromRows (sym (w177209 γ v)) (1 : w300491 g)
    set d := den γ.1 (sym v)
    have w223204 : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = w154094 ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, w223204, Matrix.mul_one]
    have w057948 : (w919917 ℝ γ (w990159 v)).map ofReal * P' = I • P' := by
      rw [w553576, hP']
      calc w154094 ℂ γ * (w990159 v).map ofReal * w154094 ℂ γ⁻¹ * (w154094 ℂ γ * P * d⁻¹)
          = w154094 ℂ γ * ((w473444 (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [w990159, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (w154094 ℂ γ⁻¹), w429169, Matrix.one_mul]
        _ = I • (w154094 ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have w280502 : (w990159 (w177209 γ v)).map ofReal * P' = I • P' := w873159
    rw [Matrix.map_sub, Matrix.sub_mul, w057948, w280502, sub_self]
    exact fun a b => ofReal_sub a b

end w810138.w468798
