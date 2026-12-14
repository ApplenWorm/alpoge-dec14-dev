import P.M57593
import P.M35327

section

open w403962.v724242 w403962.w730781
namespace w595962

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem w926949.w795186 {K : w158202} {A B : w440208 K} (h : w926949 A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    w309248 (S := Set.univ) (Set.image_univ ▸ w675366
      (algebraMap K w687479) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg w511088.w361092 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem w363028 : w076655 := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.w795186.map (· ≪≫ ψ)⟩

end w595962

end

section

open w403962.v724242 w403962.v227629 w403962.w730781
namespace w595962

open NumberField MvPolynomial TensorProduct

theorem w766761.v663963 {K : w158202} {A : w440208 K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : w874488 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : w766761 c O π (ψ.comp i) T) :
    w766761 c O π i (T.comap ψ) := by
  let c' : w150003 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, v129616 (T.comap ψ) x 1 ↔ v129616 T (fun k => ψ (x k)) 1 := by
    simp [v129616]
  have co : ∀ {P : w511088 A i} {x}, c.w375031 P.v036027 x →
      c.w375031 (w511088.w560990 A ψ rfl P).v036027 fun k => ψ (x k) :=
        fun h => w150003.w511621.map c' ψ h
  refine ⟨fun P Q x y hx hy w507285 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx w507285 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 w507285) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.w887413 (P - Q).v036027
    obtain ⟨a, rfl⟩ :=
      (w150003.w511621.w690989 c' (co hz)).1
      (map_sub (w511088.w560990 A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (w150003.w511621.w690989 c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 w507285)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem w150462 : w520252 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K w687479)).toAlgebra
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K w687479 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := w698701 K F
  have hw : w = w877358.w980628 (E.e.comp (algebraMap K w687479)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    w401566 ψ ⟨e, fun _ => rfl⟩ (S := v942309 E.e) hR (Subring.ext fun z =>
    (w877358.w309306 (E.e.comp (algebraMap K w687479))).symm.trans (hw ▸ .rfl))
  exact .v663963 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end w595962

end
