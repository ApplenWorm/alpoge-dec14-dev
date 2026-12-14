module
public import P.M45933
public import P.M87564
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w185744
open w357961 w357961.w080701 w903466 w883580.Field

def w050890 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem w937895 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (w050890 f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w422597 (w : w178017 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n c₁ : ℕ) :
    w778835 w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.w834790 P hP (n + 1) (w.v072991 β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem w183946 (w : w178017 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n c₁ : ℕ) [NeZero c₁]
    (x : w778835 w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    w422597 w β hP n c₁ x = w.w293067 P (n + 1) (w136914 (w.v072991 β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.w191849 hP]
  simp only [w422597, AddMonoidHom.coe_mk, ZeroHom.coe_mk, w136914, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem w103644 (w : w178017 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (w422597 w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := w909024 (w.v072991 β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : w909024 (w.v072991 β) (c₁ * (P : ℕ) ^ (n + 1)) (t - w136914 (w.v072991 β) x) = 0 := by
    have := map_sub (w074411 (w.v072991 β) (c₁ * (P : ℕ) ^ (n + 1))) t (w136914 (w.v072991 β) x)
    rw [w011221, w011221, w011221, w147857] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((w830384 _ _ _).1 h0)
  have hQ : w.w293067 P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.w541811 hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.w293067 P (n + 1) t = a := by
    rw [w.w541811 hP, ZMod.natCast_zmod_val]
  have hd : w.w293067 P (n + 1) (t - w136914 (w.v072991 β) x) = 0 := by
    rw [← hs, w.w305434 hP, hQ, mul_zero]
  rw [w183946, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem w528022 (w : w178017 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (w952105 : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ w778835 w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.w293067 P (n + 1) (w136914 (w.v072991 β) (w952105 (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(w422597 w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    w050890 _ (w103644 w β hP n c₁), fun a r => ?_⟩
  rw [← w183946 w β hP n c₁]
  exact w937895 _ _ a r

end w883580.Field.v690086.w185744
