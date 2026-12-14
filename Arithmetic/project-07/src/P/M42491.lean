module
public import P.M01572

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w458684
variable {F L : Type} [Field F] [Field L]

private lemma v013988 (z : v294081 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [v294081.val]

private lemma w724662 (z : v294081 L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, v013988, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← v013988 z, ← v013988 z]

private lemma w236585 (z : v294081 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (w557112 : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let w117315 : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = w117315.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = w117315.map z.φ := by
    ext c e
    exact v013988 z ⟨V c e, hV c e⟩
  have w952942 : (w117315.map z.φ).det = z.φ w117315.det := (RingHom.map_det z.φ w117315).symm
  have w544441 : (w117315.map z.φ).adjugate = w117315.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ w117315).symm
  have w694277 : V.det = (w117315.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype w117315).symm
  have w535805 : V.adjugate = w117315.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype w117315).symm
  have hd : z.φ w117315.det ≠ 0 := by rwa [hW, w952942] at w557112
  have w579870 : (w117315.det : L) ≠ 0 := fun h =>
    hd (by rw [show w117315.det = 0 from Subtype.ext h, map_zero])
  have hmem : (w117315.det : L)⁻¹ ∈ z.A := hinv _ w117315.det.2 (by rwa [v013988])
  let e : z.A := ⟨(w117315.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ w117315.det)⁻¹ := by
    have h1 : e * w117315.det = 1 := Subtype.ext (by simp [e, w579870])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * w117315.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, w694277, w535805, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, v013988, map_mul, he, hW, Matrix.inv_def, w952942, w544441, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def w702045 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma w899039 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : w702045 W hW b = fun a => W a b := by
  ext a
  simp [w702045, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma w907167 {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (w702045 W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [w702045, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end w458684

theorem w646162 : w458684 := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz w557112
  classical
  set W : Matrix 𝓑.v185394 𝓑.v185394 F := Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun b c => v821038 P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have w619250 : ∀ i b,
      v821038 P (.inr i) b ∈ z.A ∧ z.val (v821038 P (.inr i) b) = v080867 (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (w619250 _ _).2
  have hinv := w236585 z hz.inv V (fun b c => (w619250 _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨w702045 W w557112, fun b => w899039 W w557112 b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [w907167]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := w724662 z (fun b => w006719 P j a b) (fun b => v821038 P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (w619250 i b).1)
    refine ⟨h.1, ?_⟩
    rw [w495069, h.2, w907167]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (w619250 i b).2

end w387988.w897473
