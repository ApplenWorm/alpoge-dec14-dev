import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w022963
open CategoryTheory AlgebraicGeometry KaehlerDifferential w919280

theorem w348245 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {y : X} (hy : y ∈ U)
    (a : X.presheaf.stalk y) : ∃ b₁ b₂ : Γ(X, U), IsUnit (X.presheaf.germ U y hy b₂) ∧
      a * X.presheaf.germ U y hy b₂ = X.presheaf.germ U y hy b₁ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b₁, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  exact ⟨b₁, s, IsLocalization.map_units _ s, IsLocalization.mk'_spec _ _ _⟩

theorem w092886 {X : Scheme.{0}} [IsIntegral X] {y : X} {g : X.presheaf.stalk y}
    (hg : IsUnit g) : w784698 y (algebraMap _ X.functionField g) := by
  obtain ⟨v, rfl⟩ := hg
  refine ⟨(v.isUnit.map (algebraMap (X.presheaf.stalk y) X.functionField)).ne_zero,
    ⟨v, rfl⟩, ⟨↑v⁻¹, ?_⟩⟩
  exact map_units_inv (algebraMap (X.presheaf.stalk y) X.functionField) v

section
variable {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E] [Field L] [Algebra E L]

theorem v479796 (hC : w199437) (t : A →+* E) (ρ : B →+* L)
    (h : ρ.comp (algebraMap A B) = (algebraMap E L).comp t) {δ : Derivation A B B}
    (hδ : w251316 δ) (u f : B) : ρ (δ u) • D E L (ρ f) = ρ (δ f) • D E L (ρ u) := by
  let _ : Module B Ω[L⁄E] := Module.compHom _ ρ
  let _ : Module A Ω[L⁄E] := Module.compHom _ (ρ.comp (algebraMap A B))
  have : IsScalarTower A B Ω[L⁄E] := ⟨fun a b m => by
    change ρ (a • b) • m = ρ (algebraMap A B a) • ρ b • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation A B Ω[L⁄E] :=
    { toFun := fun b => D E L (ρ b)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by
        change D E L (ρ (a • b)) = ρ (algebraMap A B a) • D E L (ρ b)
        have ht : ρ (algebraMap A B a) = algebraMap E L (t a) := RingHom.congr_fun h a
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, ht, Derivation.map_algebraMap,
          smul_zero, add_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change D E L (ρ (a * b)) = ρ a • D E L (ρ b) + ρ b • D E L (ρ a)
        rw [map_mul, Derivation.leibniz] }
  exact hC A B δ hδ Ω[L⁄E] d u f

theorem w018069 (ρ : B →+* L) (hadj : IntermediateField.adjoin E (Set.range ρ) = ⊤)
    (h : ∀ b, D E L (ρ b) = 0) (x : L) : D E L x = 0 := by
  let S : IntermediateField E L :=
    { carrier := {x | D E L x = 0}
      mul_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => Derivation.map_algebraMap _ c
      inv_mem' := fun a (ha : D E L a = 0) => by
        change D E L a⁻¹ = 0
        rcases eq_or_ne a 0 with rfl | h0
        · simp
        · have h1 := congrArg (D E L) (mul_inv_cancel₀ h0)
          rw [Derivation.leibniz, ha, smul_zero, add_zero, Derivation.map_one_eq_zero] at h1
          exact (smul_eq_zero.1 h1).resolve_left h0 }
  have hle : IntermediateField.adjoin E (Set.range ρ) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨b, rfl⟩; exact h b)
  rw [hadj] at hle
  exact hle (IntermediateField.mem_top (x := x))

end

theorem v559849 (G : w037467) {E : Type} [Field E] [CharZero E] (C : w285463 E) :
    ∃ x : C.field, D E C.field x ≠ 0 := by
  have w573381 := (G.words' E C).1.1
  obtain ⟨τ, hτ⟩ := (G.w572472 E C.field w573381).2.1
  have hb := (G.w572472 E C.field w573381).2.2 τ hτ
  refine ⟨τ, fun h0 => one_ne_zero (hb.1 ?_ : (1 : C.field) = 0)⟩
  change (1 : C.field) • D E C.field τ = (0 : C.field) • D E C.field τ
  rw [h0, smul_zero, smul_zero]

end w022963

theorem w195127 : w861018 := by
  intro G w050874 w844436 w403742 w208019 w862524 hCS w736285 w790653 Φ E _ _ φ
  obtain ⟨χ, hyU⟩ := Φ.w196662 (v586620 φ.q)
  obtain ⟨t, ρ, hR⟩ := (w736285 Φ E φ χ.tow558414).1 hyU
  have w319278 := ((w736285 Φ E φ χ.tow558414).2 t ρ hR).1
  have hy : v586620 φ.q = φ.i (genericPoint φ.C.X) := (w208019 φ.C.X Φ.X φ.i).1
  have w387345 : Φ.v412393 (v586620 φ.q) := hy ▸ (w790653 Φ E φ).1 _
  obtain ⟨a₀, ha₀⟩ := ((hCS Φ).2.2 χ _ hyU).1 w387345
  obtain ⟨ψ, hψ, w774950⟩ := (w403742 Φ.X φ.C.field φ.q).1
  have w107972 : ∀ f z, v230335 φ.q f z → ∃ h, ψ ⟨f, h⟩ = z := fun f z => (hψ f z).1
  have hρ : ∀ b, ∃ h, ψ ⟨χ.ι b, h⟩ = ρ b := fun b => w107972 _ _ (hR.2.2 b)
  have hu := χ.unit _ hyU
  have hu' : ψ ⟨χ.e / Φ.c (v586620 φ.q), hu.2.1⟩ ≠ 0 := (w774950 _).2 hu
  have hc : Φ.c (v586620 φ.q) ≠ 0 := (w862524 Φ _).1
  have hδ₀ : ρ (χ.δ a₀) ≠ 0 := by
    obtain ⟨h, e⟩ := hρ (χ.δ a₀)
    rw [← e]
    exact (w774950 _).2 (((w844436 Φ.X).2.2 χ.U χ.mem (χ.δ a₀) _ hyU).2.2 ha₀)
  set ω := (ρ (χ.δ a₀))⁻¹ • KaehlerDifferential.D E φ.C.field (ρ a₀) with hω
  have hD : ∀ b, KaehlerDifferential.D E φ.C.field (ρ b) = ρ (χ.δ b) • ω := fun b => by
    rw [hω, smul_comm, ← w022963.v479796 w050874 t ρ w319278.1 χ.w829620 a₀ b, smul_smul,
      inv_mul_cancel₀ hδ₀, one_smul]
  have w038838 : ω ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := w022963.v559849 G φ.C
    exact hx (w022963.w018069 ρ w319278.2 (fun b => by rw [hD, h0, smul_zero]) x)
  set u' := ψ ⟨χ.e / Φ.c (v586620 φ.q), hu.2.1⟩ with w410847
  refine ⟨u'⁻¹ • ω, smul_ne_zero (inv_ne_zero hu') w038838, ?_⟩
  intro f e f' e' hS hf he
  obtain ⟨hfm, w167712⟩ := w107972 f f' hf
  obtain ⟨hem, w313463⟩ := w107972 e e' he
  obtain ⟨a, ha, -⟩ := hf
  obtain ⟨b₁, b₂, hb₂, hab⟩ := w022963.w348245 χ.affine hyU a
  have : Nonempty χ.U := ⟨⟨_, hyU⟩⟩
  have w762077 : f * χ.ι b₂ = χ.ι b₁ := by
    have h1 := congrArg (algebraMap (Φ.X.presheaf.stalk (v586620 φ.q)) Φ.X.functionField) hab
    rw [map_mul, ha, AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField,
      AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
    exact h1
  have hu₂ : w784698 (v586620 φ.q) (χ.ι b₂) := by
    have h1 := w022963.w092886 hb₂
    rwa [AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
  obtain ⟨h₁, hψ₁⟩ := hρ b₁
  obtain ⟨h₂, hψ₂⟩ := hρ b₂
  obtain ⟨h₁', w859169⟩ := hρ (χ.δ b₁)
  obtain ⟨h₂', w687325⟩ := hρ (χ.δ b₂)
  have w885717 : ρ b₂ ≠ 0 := by
    rw [← hψ₂]
    exact (w774950 _).2 hu₂
  have hS' : KaehlerDifferential.D (Base Φ.π) Φ.K f = (e * Φ.c (v586620 φ.q)) • Φ.θ := hS
  have hs : ∀ b, KaehlerDifferential.D (Base Φ.π) Φ.K (χ.ι b) = (χ.ι (χ.δ b) * χ.e) • Φ.θ :=
    fun b => χ.slope b
  have hK : f * χ.ι (χ.δ b₂) * (χ.e / Φ.c (v586620 φ.q)) + χ.ι b₂ * e =
      χ.ι (χ.δ b₁) * (χ.e / Φ.c (v586620 φ.q)) := by
    have h1 := congrArg (KaehlerDifferential.D (Base Φ.π) Φ.K) w762077
    rw [Derivation.leibniz, hS', hs b₂, hs b₁, smul_smul, smul_smul, ← add_smul, ← sub_eq_zero,
      ← sub_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right Φ.ne
    have h3 : χ.e / Φ.c (v586620 φ.q) * Φ.c (v586620 φ.q) = χ.e := div_mul_cancel₀ _ hc
    apply mul_right_cancel₀ hc
    linear_combination h2 + (f * χ.ι (χ.δ b₂) - χ.ι (χ.δ b₁)) * h3
  have w831488 : f' * ρ (χ.δ b₂) * u' + ρ b₂ * e' = ρ (χ.δ b₁) * u' := by
    have h1 := congrArg ψ (Subtype.ext hK : (⟨f, hfm⟩ * ⟨_, h₂'⟩ * ⟨_, hu.2.1⟩ +
      ⟨_, h₂⟩ * ⟨e, hem⟩ : w461946 (v586620 φ.q)) = ⟨_, h₁'⟩ * ⟨_, hu.2.1⟩)
    simpa only [map_add, map_mul, w167712, w313463, hψ₁, hψ₂, w859169, w687325, ← w410847] using h1
  have hL2 : f' * ρ b₂ = ρ b₁ := by
    have h1 := congrArg ψ
      (Subtype.ext w762077 : (⟨f, hfm⟩ * ⟨_, h₂⟩ : w461946 (v586620 φ.q)) = ⟨_, h₁⟩)
    simpa only [map_mul, w167712, hψ₁, hψ₂] using h1
  have h3 := congrArg (KaehlerDifferential.D E φ.C.field) hL2
  rw [Derivation.leibniz, hD b₂, hD b₁] at h3
  have hc' : ρ (χ.δ b₁) - f' * ρ (χ.δ b₂) = ρ b₂ * e' * u'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hu']
    linear_combination -w831488
  apply smul_right_injective _ w885717
  change ρ b₂ • _ = ρ b₂ • _
  rw [smul_smul, smul_smul, ← hc', sub_smul, ← h3, mul_smul]
  abel

end w439130.w285463.v861911
