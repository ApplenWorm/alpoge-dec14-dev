module
public import P.M91282
public import P.M90161
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w080701

section w206673

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem w634148 (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) (τ : T) :
    w099053 b ρ (w909024 b m V) τ = ρ τ V := by
  unfold w099053 w909024
  conv_rhs => rw [← b.sum_repr V]
  simp [map_sum, map_zsmul, zsmul_eq_mul]

theorem w323099 [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (w099053 b ρ))
    {E : w131897 → σ → w778835 D m} (hE : w369767 E) :
    w369767 fun o (p : σ × T) => w099053 b ρ (E o p.1) p.2 := by
  let e : (σ → w778835 D m) ≃ (σ × T → ZMod m) :=
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).trans (Equiv.curry σ T (ZMod m)).symm
  exact w063112.w523873 hE e

end w206673

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w690271 {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) : 𝓞 L →+* ZMod m :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem w414598 {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    w690271 ρ τ x = ρ (τ • x) := by
  rfl

theorem w459325 {D : Type} [Fintype D] {P : Nat.Primes} (hP : w767388 L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (w099053 b (w690271 ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e : (L ≃ₐ[ℚ] L) ≃ D := Fintype.equivOfCardEq hcard
  let ψ : ZMod ((P : ℕ) ^ n) →+* AlgebraicClosure (ZMod (P : ℕ)) :=
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
      (ZMod.castHom (dvd_pow_self _ hn.ne') _)
  let ι : (L ≃ₐ[ℚ] L) → (𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ))) := fun τ => ψ.comp (w690271 ρ τ)
  have hι : ∀ τ x, ι τ x = ψ (ρ (τ • x)) := fun _ _ => rfl
  have hfix : ∀ τ x, ι τ x ^ (P : ℕ) = ι τ x := by
    intro τ x
    simp only [ι, ψ, RingHom.comp_apply]
    rw [← map_pow, ZMod.pow_card]
  have hinj : Function.Injective ι := by
    intro τ τ' w632879
    obtain ⟨w118748, -, huniq⟩ := w820320 (L := L) (P : ℕ) hP (ι 1)
    have h1 : (1 : L ≃ₐ[ℚ] L) = w118748 := huniq 1 fun x => by rw [one_smul, hfix]
    have key : ∀ x : 𝓞 L, ι 1 ((τ * τ'⁻¹) • x) = ι 1 x ^ (P : ℕ) := by
      intro x
      rw [hfix, hι, hι, one_smul, one_smul, mul_smul]
      have := congrArg (fun f : 𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ)) => f (τ'⁻¹ • x)) w632879
      simp only [hι] at this
      rw [this, smul_inv_smul]
    have h2 := huniq _ key
    rw [← h1] at h2
    exact mul_inv_eq_one.mp h2
  have hli := (w475624 (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k => w690271 ρ τ (b (e k))
  have hAK : IsUnit (ψ.mapMatrix A) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext τ k
    rfl
  have w401108 : (ψ.mapMatrix A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAK).ne_zero
  rw [← RingHom.map_det] at w401108
  have w557112 : IsUnit A.det := by
    rw [← ZMod.natCast_zmod_val A.det, ZMod.isUnit_natCast_iff_not_dvd_pow P.2 hn]
    intro hdvd
    apply w401108
    have h0 : ((A.det.val : ℕ) : ZMod (P : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_val] at h0
    simp only [ψ, RingHom.comp_apply, ZMod.castHom_apply, h0, map_zero]
  have w794828 : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr w557112)
  have hsurj : Function.Surjective (w099053 b (w690271 ρ)) := by
    intro y
    obtain ⟨z, hz⟩ := w794828 y
    refine ⟨z ∘ e.symm, ?_⟩
    rw [← hz]
    funext τ
    simp only [w099053, Matrix.mulVec, dotProduct, A, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    simp [mul_comm]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp [Fintype.card_fun, hcard]

theorem w418774 {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : w767388 L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : w131897 → σ → w778835 D ((P : ℕ) ^ n)} (hE : w369767 E) :
    w369767 fun o (p : σ × (L ≃ₐ[ℚ] L)) => w099053 b (w690271 ρ) (E o p.1) p.2 := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  exact w323099 b (w690271 ρ) (w459325 hP ρ b) hE

theorem w763783 (h : Ext L) (τ : L ≃ₐ[ℚ] L) {q : ℕ} (x : w778835 h.D q) :
    w136914 (h.v072991 τ) x = τ • w136914 h.ω x := by
  unfold w136914 Ext.v072991
  have hs : ∀ y : 𝓞 L, τ • y = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ) y := fun _ => rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, Module.Basis.map_apply]
  rfl

end Galois

end w883580.Field
