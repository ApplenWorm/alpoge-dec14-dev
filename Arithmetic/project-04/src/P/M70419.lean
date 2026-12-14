module
public import P.M22421
import P.M19457
import P.M84897
import P.M82666

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem w350737 : IsPrimitiveRoot (w996617 p) p := by
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one, mul_one] at h
  rw [w996617, h]
  exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)

private theorem w234058.v026819 {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : w234058 σ τ₁ τ₂ S) : IsUnit S.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 := h.1
  rw [h0, ZMod.val_zero, pow_zero, ← map_one σ] at h1
  exact w350737.ne_one (Fact.out : p.Prime).one_lt (σ.injective h1)

private theorem w632981 {A B S J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : B⁻¹ * S * A * J = J * (B⁻¹ * S * A) ∨ B⁻¹ * S * A * J = -(J * (B⁻¹ * S * A))) :
    S * (A * J * A⁻¹) = B * J * B⁻¹ * S ∨ S * (A * J * A⁻¹) = -(B * J * B⁻¹ * S) := by
  have h₁ : S * (A * J * A⁻¹) = B * (B⁻¹ * S * A * J) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hB]
  have h₂ : B * J * B⁻¹ * S = B * (J * (B⁻¹ * S * A)) * A⁻¹ := by
    simp only [mul_assoc, Matrix.mul_nonsing_inv _ hA, mul_one]
  rcases h with h | h
  · left
    rw [h₁, h, h₂]
  · right
    rw [h₁, h, h₂, mul_neg, neg_mul]

variable {F : Type} [Field F] {W : WeierstrassCurve F} {L : Type} [Field L] [NumberField L]

private theorem w634954.w929870 (f : w634954 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (k : Fin 3)
    (v : Fin 2 → ZMod p) : s (f.ξ a k v) = f.ξ ((s : L →+* L).comp a) k ((f.S s a).mulVec v) := by
  obtain ⟨σ, hσ, -, hw⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.w766872, f.w766872, hw]

private theorem w634954.det (f : w634954 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    s f.ζ = f.ζ ^ (f.S s a).det.val := by
  obtain ⟨σ, hσ, hr, -⟩ := f.conj s a
  apply f.ι.injective
  rw [← hσ, f.root, hr, map_pow, f.root]

private theorem w634954.v026819 (f : w634954 W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    IsUnit (f.S s a).det := by
  obtain ⟨σ, -, h⟩ := f.conj s a
  exact h.v026819

theorem w634954.w546640 {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : w634954 W p L)
    (hj : W.c₄ ^ 3 / W.Δ ≠ 0 ∧ W.c₄ ^ 3 / W.Δ ≠ 1728) (hN : w158996 W p) :
    Nonempty (Frame W p L) := by
  have := f.w196243
  obtain ⟨a₀⟩ := f.embeds
  have hinj : Function.Injective (f.ι.comp a₀) := (f.ι.comp a₀).injective
  have w095346 : w949631 (f.τ a₀) ≠ 0 ∧ w949631 (f.τ a₀) ≠ 1728 := by
    rw [← f.invariant a₀]
    refine ⟨fun h => hj.1 (hinj ?_), fun h => hj.2 (hinj ?_)⟩
    · rw [RingHom.comp_apply, h, map_zero]
    · rw [RingHom.comp_apply, h, map_ofNat]
  obtain ⟨e, he, w264725, hτ⟩ := f.basis a₀
  obtain ⟨J₀, hJ₀, w650139⟩ := w761427 W p hN (f.ι.comp a₀) (f.τ a₀) e he w264725 hτ
  choose t ht using fun a : F →+* L => w463137 a₀ a
  have w020695 : ∀ a, IsUnit (f.S (t a) a₀).det := fun a => f.v026819 _ _
  have hact : ∀ a k v, t a (f.ξ a₀ k v) = f.ξ a k ((f.S (t a) a₀).mulVec v) := by
    intro a k v
    rw [f.w929870, ht]
  have hinv : ∀ a k w, (t a).symm (f.ξ a k w) = f.ξ a₀ k ((f.S (t a) a₀)⁻¹.mulVec w) := by
    intro a k w
    rw [AlgEquiv.symm_apply_eq, hact, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (w020695 a),
      Matrix.one_mulVec]
  refine ⟨{
    ι := f.ι
    ζ := f.ζ
    τ := f.τ
    ξ := f.ξ
    J := fun a => f.S (t a) a₀ * J₀ * (f.S (t a) a₀)⁻¹
    S := f.S
    w196243 := f.w196243
    embeds := f.embeds
    root := ?_
    invariant := f.invariant
    w766872 := f.w766872
    w933886 := ?_
    w929870 := f.w929870
    det := f.det
    w347741 := ?_ }⟩
  · have h1 := w350737 (p := p)
    rw [← f.root] at h1
    exact h1.of_map_of_injective f.ι.injective
  · intro a
    have hU : IsUnit (f.S (t a) a₀) := (Matrix.isUnit_iff_isUnit_det _).mpr (w020695 a)
    exact ⟨by rw [Matrix.trace_conj hU]; exact hJ₀.1, by rw [Matrix.det_conj hU]; exact hJ₀.2⟩
  · intro s a
    generalize hb : (s : L →+* L).comp a = b
    apply w632981 (w020695 a) (w020695 b)
    obtain ⟨σ, hσ, -⟩ := f.conj ((t a).trans (s.trans (t b).symm)) a₀
    have hfix : ∀ x, σ ((f.ι.comp a₀) x) = (f.ι.comp a₀) x := by
      intro x
      rw [RingHom.comp_apply, hσ]
      congr 1
      have h1 : t a (a₀ x) = a x := RingHom.congr_fun (ht a) x
      have h2 : t b (a₀ x) = b x := RingHom.congr_fun (ht b) x
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, AlgEquiv.symm_apply_eq, h2, ← hb]
      rfl
    have hM : w317549 σ (f.τ a₀) (f.τ a₀) ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀) := by
      intro k v
      rw [← f.w766872 a₀ k v, hσ, ← f.w766872]
      congr 1
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hact, f.w929870, hb, hinv, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have w944241 : ((f.S (t b) a₀)⁻¹ * f.S s a * f.S (t a) a₀).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (Matrix.isUnit_nonsing_inv_det _ (w020695 b)).ne_zero
        (f.v026819 s a).ne_zero) (w020695 a).ne_zero
    obtain ⟨S', hd', hS', hc⟩ := w650139 σ hfix
    rcases w317549.w355252 w095346 hM hS' w944241 hd' with h | h
    · rw [h] at hc
      exact hc
    · rw [h, neg_mul, mul_neg, neg_inj, neg_neg] at hc
      rcases hc with hc | hc
      · exact Or.inl hc
      · right
        rw [← hc, neg_neg]

end w387988.v622112
