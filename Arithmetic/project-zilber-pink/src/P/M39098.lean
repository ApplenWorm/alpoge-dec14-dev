import P.M67839

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix w581521.v568754 w581521.w234091

theorem w244438 (lv : F.w249175) (fn : w365847) (w317680 : w001289) : w243221 := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, w317680 _ _ _ _ _ _ m' Ω b.w481399 N q⟩
  obtain ⟨β, w747348, w583709, w462446⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, w991243, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [w394899 c c'] at w583709
  obtain ⟨B, rfl⟩ := w490111 ((w966720.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [w001372, w001372, w302944, w583709, Matrix.mul_assoc, ← w001372, w254000 fun N p => w641549 (j N p), w762015, Matrix.mul_one])
  rw [← w302944, ← w302944, ← w001372, ← w001372, ← w545402 (w966720.mul c' (.const ι)) ((w966720.const B).mul c)] at w583709
  suffices B = ι from this ▸ w583709 N q
  let Ψ := fun X : w892880 D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => w295602 D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : w427199 D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.w481399 x) r).eq]
  have h0 : ∀ {X : w892880 D₁.n D.n ℤ}, D.Hom D₁ (w277309 X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, w600122, w101144]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.w605519, o, L.w605519 (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.w954675 D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.w945512, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.w945512, h0 b.hom, h0 w747348, g1]
  have w731638 : w217210 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : w217210 3 B ι := by
      have := w917721 (w125699 (w587449 w608540 w991243)) (w917721 (w125699 (w583709 3 three_pos)) (w587449 v3 w608540))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact w983224 (w587449 w608540 t) _ i
  have w969539 : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have w120277 : w343542 (w277309 g) *ᵥ w343542 (w277309 ι) *ᵥ y = w343542 (w277309 ι) *ᵥ y := by
    rw [mulVec_mulVec, ← w932100, ← w418333, w969539]
    exact w462446.symm
  obtain ⟨γ, t, rfl⟩ := (w476878 lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (w014140.1 w731638)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), w883293 (Int.castRingHom ℚ) g2⟩ _ w' (w120277.symm ▸ w')
  rw [← w969539, (w476878 lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨v905798 lv t, w731638⟩) _ w' (v286093.w555126 γ ▸ w120277), Units.val_one, Matrix.one_mul]

end w581521.w355979
