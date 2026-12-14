import P.M20782

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace w675311.E.w376405

theorem w656176 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (G : J → v288669 N A) :
    gen (w910061 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem w128421 {N : ℕ} {A B B' J : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B')
    (G : J → v288669 N A) : w910061 g (w910061 f G) = w910061 (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem w504903 (k : w416430) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : w572068 s N A) :
    w910061 f (w553143 d F) = w553143 d (map f F) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold w910061
  rw [coeff_map, he, he, coeff_map]

theorem ext {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ∀ x, ψ (algebraMap K L x) = φ x := by
  let _ : Algebra K ℂ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] ℂ), (IsAlgClosed.lift : L →ₐ[K] ℂ).commutes⟩

theorem v509008 {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) {x : K} (h : IsIntegral ℤ x) :
    f x ∈ O := by
  have h1 : IsIntegral O (f x) := h.map_of_comp_eq (Int.castRingHom O) f (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  exact hy ▸ y.2

theorem v418731 {s N : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (F : w572068 s N K) (D : ℕ)
    (h : ∀ α, IsIntegral ℤ (F.coeff α)) (h' : ∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α))
    (hD : O.valuation (D : L) = 1) : v785893 O (map f F) := by
  obtain ⟨α, h0, h1⟩ := h'
  refine ⟨fun β => by rw [coeff_map]; exact v509008 f O (h β), α, ?_⟩
  rw [coeff_map]
  refine le_antisymm ((O.valuation_le_one_iff _).2 (v509008 f O (h α))) ?_
  rw [← hD, ValuationSubring.valuation_le_iff]
  refine ⟨⟨_, v509008 f O h1⟩, ?_⟩
  show f _ * f _ = _
  rw [← map_mul, div_mul_cancel₀ _ h0, map_natCast]

theorem ring {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ)
    (O : ValuationSubring L) (D : ℕ) (hD : O.valuation (D : L) = 1) : ∃ (j : 𝓞 K →+* O) (ι : O →+* ℂ),
      Function.Injective ι ∧ ι.comp j = φ.comp (algebraMap (𝓞 K) K) ∧
      O.subtype.comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K) ∧
        ∀ t : ℂ, (∃ x : 𝓞 K, φ x = D * t) → t ∈ Set.range ι := by
  obtain ⟨ψ, hψ⟩ := ext (L := L) φ
  have h0 : (D : L) ≠ 0 := fun h => by simp [h] at hD
  have h1 : (D : L)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hD, inv_one]
  refine ⟨((algebraMap K L).comp (algebraMap (𝓞 K) K)).codRestrict O fun x => v509008 _ O x.isIntegral_coe,
    ψ.comp O.subtype, ψ.injective.comp Subtype.val_injective, RingHom.ext fun x => hψ _, RingHom.ext fun _ => rfl, ?_⟩
  rintro t ⟨x, hx⟩
  refine ⟨⟨(D : L)⁻¹ * algebraMap K L x, mul_mem h1 (v509008 _ O x.isIntegral_coe)⟩, ?_⟩
  show ψ (_ * _) = t
  rw [map_mul, hψ, hx, map_inv₀, map_natCast, inv_mul_cancel_left₀]
  exact_mod_cast h0

theorem w770325 (k : w416430) {s N d : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] (O : ValuationSubring L)
    (i : A →+* K) (f : K →+* L) (j : A →+* O) (h : O.subtype.comp j = f.comp i) (G : J → v288669 N A) (F : w572068 s N K)
    (hG : gen (w910061 i G) = gen (w553143 d F)) : v609327 ((gen (w910061 j G)).map (map O.subtype)) = w001567 d (map f F) := by
  rw [← w656176, w128421, h, ← w128421, w656176, hG, ← w656176, w504903 k]
  rfl

end w675311.E.w376405
