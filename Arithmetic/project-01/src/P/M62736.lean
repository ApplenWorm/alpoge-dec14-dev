import P.M67783

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

private theorem w950784 : D.v779970 ∘ Sum.inl = D.w937253 := rfl

private theorem w069045 (F : w007973 (w702044 p) D.n α) :
    ev (w702044 p) (fun _ : α => D.n) D.w937253 F = algebraMap _ D.Field F := by
  have h : ev (w702044 p) (fun _ : α => D.n) D.w937253 = IsScalarTower.toAlgHom (w702044 p) (w007973 (w702044 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [w695311, IsScalarTower.coe_toAlgHom', w937253, WittVector.map_coeff]
    simp [w317477, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem w287134 (P : MvPolynomial α (v608917 p)) :
    w092630 p (w702044 p) D.w937253 P =
      WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field) (w092630 p (w702044 p) (w317477 p _ (w702044 p)) P) := by
  rw [w092630, w092630, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem w967646 : pull p (w702044 p) D.n .inl D.w691975 = w445050 p (w702044 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (w439130.V.v801307.w468141.w003238 (p := p) (K := w702044 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [w691975, map_pow, w445050, w092630, w092630, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem w431497 : (w092630 p (w702044 p) (D.v779970 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [w950784, w287134, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.w313984 ?_
  rw [← w967646, w691975, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem w385654 : w092630 p (w702044 p) D.w937253 D.den * D.w849071 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (w702044 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.w431497)

theorem w631326 (l : β) :
    w092630 p (w702044 p) (D.v779970 ∘ .inl) D.den * D.v779970 (.inr l) = w092630 p (w702044 p) (D.v779970 ∘ .inl) (D.num l) := by
  rw [w950784, show D.v779970 (.inr l) = D.w849071 * w092630 p (w702044 p) D.w937253 (D.num l) from rfl,
    ← mul_assoc, w385654, one_mul]

theorem w927745 (F : w007973 (w702044 p) D.n α) : D.w032541 (pull p (w702044 p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [w032541, (D.w572395 Sum.inl Sum.inl_injective).2.2.1, w950784, w069045]

theorem w210468 : Function.Injective (ev (w702044 p) (fun _ : α => D.n) (D.v779970 ∘ .inl)) := by
  intro F G h
  rw [w950784, w069045, w069045] at h
  exact IsFractionRing.injective _ _ h

theorem w452702 (h : w348885 p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (w702044 p) D.Field, D.w779231 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.v779970 D.w849071 D.w385654 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end v999155
end w439130.w078010.w044297
