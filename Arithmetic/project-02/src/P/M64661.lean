import P.M49665

noncomputable section
namespace w439130.v240138.w163538
open w563048.V w285463 CategoryTheory AlgebraicGeometry KaehlerDifferential v861911

section
variable {F : Type} [Field F] {M : w667230 F} {U : M.X.Opens} {A : Subring F}

theorem w871960 (h : M.w449565 U A) (a : Γ(M.X, U)) : M.ι (M.X.presheaf.germ U _ h.2.1 a) ∈ A :=
  h.2.2.1.subset ⟨_, ⟨h.2.1, a, rfl⟩, rfl⟩

theorem w218733 (h : M.w449565 U A) :
    ∃ e : Γ(M.X, U) ≃+* A, ∀ a, (e a : F) = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A (w871960 h))
    ⟨fun a b e => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact germ_injective_of_isIntegral M.X _ h.2.1 (M.ι.injective (congrArg Subtype.val e))
  · have : x.1 ∈ M.ι '' v124024 U := h.2.2.1 ▸ x.2
    obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := this
    exact ⟨a, Subtype.ext e⟩

theorem v674953 {y : M.X} {f : M.X.functionField} : M.ι f ∈ M.v129527 y ↔ f ∈ w461946 y :=
  ⟨fun ⟨_, h, e⟩ => M.ι.injective e ▸ h, fun h => ⟨f, h, rfl⟩⟩

theorem w626910 {y : M.X} {f : M.X.functionField} : w883243 (M.v129527 y) (M.ι f) ↔ w784698 y f := by
  rw [w883243, w784698, ← map_inv₀, v674953, v674953, map_ne_zero]

theorem w444391 (h : M.w449565 U A) {y : M.X} (hy : y ∈ U) : w518640 A (M.v129527 y) := by
  refine ⟨(h.2.2.2 y).1 hy, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let _ := M.X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := h.1.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (h.1.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  have u : IsUnit (M.X.presheaf.germ U y hy s.1) := IsLocalization.map_units (M.X.presheaf.stalk y) s
  change a * M.X.presheaf.germ U y hy s.1 = M.X.presheaf.germ U y hy b at e
  refine ⟨_, w871960 h s.1, ?_, ?_⟩
  · rwa [w626910, ← w592527.w663342 hy, w592527.w207089]
  · rw [← map_mul, ← w592527.w663342 hy, ← map_mul, mul_comm, e, w592527.w663342 hy h.2.1]
    exact w871960 h b

theorem w742088 (X : Scheme.{0}) [IsIntegral X] (a : X.functionField) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra X (genericPoint X)) a = a := by
  obtain ⟨U, h, a, rfl⟩ := X.presheaf.exists_germ_eq a
  exact w592527.w663342 h h a

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → v921748 K L} {d : Derivation K L L} {k : ℕ}
  {A : v420879 Q d k} (S : v506607 A)

theorem v929462 (a : S.T.X.presheaf.stalk (S.π (genericPoint S.X.X))) :
    S.X.ι (algebraMap (Base S.π) S.X.X.functionField a) = algebraMap K L (S.T.ι (algebraMap _ _ a)) := by
  rw [← S.compat, w742088]
  rfl

theorem v768555 : ∃ l : Ω[S.X.X.functionField⁄Base S.π] → L, (∀ f ω, l (f • ω) = S.X.ι f * l ω) ∧
    ∀ f, l (D _ _ f) = d (S.X.ι f) := by
  let _ : Algebra S.X.X.functionField L := S.X.ι.toAlgebra
  let _ : Algebra (Base S.π) L := (S.X.ι.comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (Base S.π) S.X.X.functionField L := .of_algebraMap_eq fun _ => rfl
  let l : S.X.X.functionField →ₗ[Base S.π] L :=
    { toFun f := d (S.X.ι f)
      map_add' a b := by simp
      map_smul' a b := by
        change _ = S.X.ι (algebraMap _ _ a) * _
        rw [Algebra.smul_def, map_mul, d.leibniz, (congrArg d (v929462 S a)).trans (d.map_algebraMap _), smul_zero,
          add_zero, smul_eq_mul] }
  let δ := Derivation.mk' l fun a b => by
    change d (S.X.ι (a * b)) = S.X.ι a * d (S.X.ι b) + S.X.ι b * d (S.X.ι a)
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul]
  exact ⟨δ.liftKaehlerDifferential, fun f ω => map_smul _ f ω, δ.liftKaehlerDifferential_comp_D⟩

theorem w308758 {R : Subring K} {s : Set L} {V : S.T.X.Opens} {O : S.X.X.Opens} (hV : S.T.w449565 V R)
    (hO : S.X.w449565 O (gen R s)) (le : O ≤ S.π ⁻¹ᵁ V) {δ : Derivation R (gen R s) (gen R s)} (h₁ : w251316 δ)
    (h₂ : w300133 δ) (x : gen R s) (ne : (δ x).1 ≠ 0) (f : S.X.X.functionField) (ne' : d (S.X.ι f) ≠ 0) :
    ∃ e, w290935 S.π O (e • D _ _ f) ∧ d (S.X.ι f) * S.X.ι e = d x / δ x := by
  obtain ⟨e, he⟩ := w218733 hV
  obtain ⟨g, hg⟩ := w218733 hO
  obtain ⟨l, l₁, l₂⟩ := v768555 S
  let _ := (S.π.appLE V O le).hom.toAlgebra
  let ρ : Γ(S.X.X, O) →+* S.X.X.functionField := (S.X.X.presheaf.germ O _ hO.2.1).hom
  have hg' : ∀ a, (g a : L) = S.X.ι (ρ a) := hg
  have const : ∀ a : Γ(S.T.X, V), ρ (algebraMap _ _ a) =
      algebraMap (Base S.π) S.X.X.functionField (S.T.X.presheaf.germ V _ (le hO.2.1) a) := fun a =>
    (S.X.X.presheaf.germ_res_apply (homOfLE le) _ hO.2.1 (S.π.app V a)).trans
      (S.π.germ_stalkMap_apply V _ (le hO.2.1) a).symm
  obtain ⟨δ', d₁, d₂, d₃⟩ := v412612 e.symm g.symm (fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [RingEquiv.symm_apply_eq, e.symm_apply_apply, Subtype.ext_iff, hg', const, w725641, he]
    exact ((v929462 S _).trans (congrArg (fun z => algebraMap K L (S.T.ι z))
      (w592527.w663342 (U := V) (z := S.π (genericPoint _)) (le hO.2.1) hV.2.1 a))).symm) h₁ h₂
  obtain ⟨x, rfl⟩ := g.surjective x
  have ex : (δ (g x)).1 = S.X.ι (ρ (δ' x)) := by rw [← hg', ← g.symm_apply_apply x, d₃]; simp
  rw [ex, map_ne_zero] at ne
  have cr : ∀ a, D (Base S.π) _ (ρ a) = (ρ (δ' a) / ρ (δ' x)) • D (Base S.π) _ (ρ x) := fun a => by
    rw [div_eq_inv_mul, mul_smul, ← w245497 d₁ (D (Base S.π) _) ρ
      (fun a => (congrArg _ (const a)).trans (Derivation.map_algebraMap _ _)), inv_smul_smul₀ ne]
  obtain ⟨κ, hκ⟩ : ∃ κ : S.X.X.functionField, D (Base S.π) _ f = κ • D (Base S.π) _ (ρ x) := by
    obtain ⟨t, t₁, t₂, t₃⟩ := (w444391 hO hO.2.1).2 (S.X.ι f) (v674953.2 ⟨f, w742088 _ f⟩)
    obtain ⟨a, w986238⟩ := g.surjective ⟨_, t₁⟩
    obtain ⟨b, w779527⟩ := g.surjective ⟨_, t₃⟩
    obtain rfl : S.X.ι (ρ a) = t := (hg' a).symm.trans (congrArg Subtype.val w986238)
    have eb' : ρ b = ρ a * f :=
      S.X.ι.injective (((hg' b).symm.trans (congrArg Subtype.val w779527)).trans (map_mul ..).symm)
    have := cr b
    rw [eb', Derivation.leibniz, cr a, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ ((map_ne_zero _).1 t₂.1), smul_smul,
      ← sub_smul, smul_smul] at this
    exact ⟨_, this⟩
  have el := congrArg l hκ
  rw [l₁, l₂, l₂] at el
  have w269957 : κ ≠ 0 := fun z => ne' (by rw [el, z, map_zero, zero_mul])
  refine ⟨(ρ (δ' x) * κ)⁻¹, ⟨V, le, hO.2.1, hO.1, hV.1, δ', d₁, d₂, fun a => ?_⟩, ?_⟩
  · refine (cr a).trans ?_
    change _ = ρ (δ' a) • _
    rw [hκ, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [el, ex, hg', map_inv₀, map_mul]
    have := (map_ne_zero S.X.ι).2 w269957
    field_simp

end w439130.v240138.w163538
