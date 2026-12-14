import P.M18404
import P.M75967
import P.M70581

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w439130.V w439130.V.v748001 Polynomial NumberField

theorem w878301 : w080762 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE w368920 hτ hℬ hB F _ _ J c t ϑ a b hD hc w277847 htJ w370961 w564942 hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have w074644 : (𝒜.W.map (w021680 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (w021680 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact w368920 F c t ϑ hc w564942 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [w930919, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := w750178 hN hE hτ F
  have hBD : w021680 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h w564942 w074644 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have w573381 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at w573381
  rw [ht't] at w573381
  simp only [show t' (.inr none) = ϑ from rfl] at w573381
  obtain ⟨u, hu, -, w573381⟩ := w573381
  have hη : (𝒜.W.map (w021680 c t)).eval ϑ * u = 0 := by rw [w074644, zero_mul]
  have hAD : w021680 c t 𝒜.D ≠ 0 := w564942
  have w168702 : ∀ f, w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D =
      w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D := by
    intro f
    obtain ⟨-, w932615, -⟩ := w573381 f
    have h := w932615 (w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, w021680 c t' ℬ.D * Z w = w930919 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D := by
    intro f Z w512847
    obtain ⟨w522971, -, w013873⟩ := w573381 f
    obtain ⟨h1, h2, h3, h4⟩ := w013873 Z w512847
    simp only [hη, neg_zero] at h1 h2 h3
    have w759853 : ((𝒜.β f).map (w021680 c t)).eval ϑ ≠ 0 := w522971.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ w759853 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left w759853)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have w512847 : ∀ f w, w021680 c t' ℬ.D * (w930919 c t' 0 (ℬ.z f w) / w021680 c t' ℬ.D) =
      w930919 c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have w774704 : w351061.ht (0 : F) ≤ C * J := by
    have h0 : w351061.ht (0 : F) = 0 := by simp [w351061.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ w351061.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans w370961
  refine hB F J c t' 0 a b hD hc w277847 ?_ w774704 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, w370961, htJ _]
  · rw [w930919, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := w168702 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact w038942 w (hzf w) (key (b w) _ (w512847 (b w)) i)
  · intro v i
    exact w050175 v (hzi v) (key (a v) _ (w512847 (a v)) i)
  · rw [show (fun f => w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) = _ from funext w168702]
    exact hδ

end w439130.w906888.w487073.w451509

end

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w093826 (w942385 w586498)
open Fintype (card)

namespace w059584

theorem w688881 (hL : w155274) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : w505932 den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (w513829 : 0 ≤ J) : w505932 den num k' B' ρ J c z τ M where
  w630835 := ((hL F).2 B').2.2 B hB |>.trans h.w630835
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

end w059584

end w439130.w906888.w487073.w451509

end

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959
  w439130.V.v801307
open w351061 (ht)
open w439130.V.w618655 (v992012 w332159)
open Fintype (card)

namespace w467986

theorem w688200 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : w094771 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : w094771 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := w817985.w371208 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have w966046 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := w817985.w371208 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have w324854 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [w324854, w966046, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem w936728 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have h := ((w439130.V.v801307.w692435 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835
  rw [div_le_iff₀ hd]
  linarith

end w467986

end w439130.w906888.w487073.w451509

end
