import P.M91202
import P.M39144

namespace w293838

open CategoryTheory AlgebraicGeometry MonObj NumberField Module w807688 w595962 w325710

def v006856 (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (v107705 (Fin n → ℚ)))) : Prop :=
  ∀ (K : w186652) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, w839453 β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : w864268 K, A.w085875 b δ ∧ w807485 (β.equivFun.symm ·) x A

def w841112 : Prop :=
  (∀ (F : Type) [Field F] (A : w864268 F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : w186652) (A : w864268 K), topologicalKrullDim A.X.left = A.v931964 ∧ ∀ (B : w864268 K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.w848504 o Z → A.w848504 o Z) ∧
    ∀ e C, v006856 fun T => w417359 T e C

open v790910.w505485 w217432.w412742 w217432.w041941 in
theorem w496318 {F : Type} [Field F] (A : w864268 F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := w487607 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((w457955 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (w384715 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', w512847⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val w512847, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.w188066 θ y))

theorem w374468 {K : w186652} (A : w864268 K) : topologicalKrullDim A.X.left = A.v931964 := by
  obtain ⟨n, h⟩ := w496318 A
  rw [w864268.v931964, h]
  rfl

theorem sound (e C) : v006856 fun T => w417359 T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : v864631)) = v994059 β := funext fun v => by
    rw [v994059, Basis.equivFun_symm_apply]
  have e₂ : v994059 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := w143511 table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (w072227 e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨w893533 A, w921658.2 k.1, .w998697 k.2⟩⟩

open private w874488.v663963 w874488.w859746 from P.M10231 in
theorem w515974 {K : w186652} {A B : w864268 K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.w848504 o Z) : A.w848504 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := w892896.1 h
  refine w892896.2 ⟨w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c]
    have : (0 : w207321 A.w944370).v207258 ≫ f.hom.left = (0 : w207321 B.w944370).v207258 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v207258 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem w150540 : w841112 :=
  ⟨fun _ _ => w496318, fun _ A => ⟨w374468 A, fun _ _ _ _ i => w515974 i⟩, sound⟩

end w293838
