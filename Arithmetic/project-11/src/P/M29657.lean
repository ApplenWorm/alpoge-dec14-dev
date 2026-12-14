import P.M62871
import P.M86079

section

noncomputable section

namespace w403962.w494645

open w357961 Polynomial NumberField

theorem w750178 {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    {τ : MvPolynomial (Fin N) ℤ} (hτ : w754724 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    simp [Fin.prod_univ_succ, ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, w403962.w862444.w148878]
  have h0 : w152110 ε 0 = 1 := by
    rw [w152110, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, w152110 ε i.succ = 0 := fun i => by
    simp [w152110, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem w038942 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem w050175 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F)
    {y : F} {z : ι → F} (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) :
    v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem w935006 {γ σ ν ζ φ : Type} {𝒜 : w413887 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : w413887 γ (σ ⊕ Option ν) (w594081 𝒜.W.natDegree M ζ) φ} {d e : ℕ} {δ C : ℝ}
    (hE : 0 < E) (het : 𝒜.w940079 I) (hτ : w754724 E τ) (hℬ : w608149 𝒜 M τ ℬ)
    (h : ℬ.w807987 I d e δ C) : 𝒜.w807987 I d e δ C := by
  intro r hr
  obtain ⟨ρ, hρ, hB⟩ := h r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc w277847 htJ w370961 w564942 hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have w074644 : (𝒜.W.map (w002467 c t)).eval ϑ = 0 := by
    rwa [eval_map]
  have hW' : (derivative (𝒜.W.map (w002467 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact het F c t ϑ hc w564942 hW
  have hN : 0 < 𝒜.W.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [w678977, (𝒜.monic.natDegree_eq_zero).1 h0, eval₂_one] at hW
    exact one_ne_zero hW
  have hτ1 := w750178 hN hE hτ F
  have hBD : w002467 c t' ℬ.D ≠ 0 := by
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
  have hη : (𝒜.W.map (w002467 c t)).eval ϑ * u = 0 := by rw [w074644, zero_mul]
  have hAD : w002467 c t 𝒜.D ≠ 0 := w564942
  have w168702 : ∀ f, w678977 c t' 0 (ℬ.β f) / w002467 c t' ℬ.D =
      w678977 c t ϑ (𝒜.β f) / w002467 c t 𝒜.D := by
    intro f
    obtain ⟨-, w932615, -⟩ := w573381 f
    have h := w932615 (w678977 c t' 0 (ℬ.β f) / w002467 c t' ℬ.D)
        (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : w594081 𝒜.W.natDegree M ζ → F),
      (∀ w, w002467 c t' ℬ.D * Z w = w678977 c t' 0 (ℬ.z f w)) → ∀ w,
        Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = w678977 c t ϑ (𝒜.z f i) /
            w002467 c t 𝒜.D := by
    intro f Z w512847
    obtain ⟨w522971, -, w013873⟩ := w573381 f
    obtain ⟨h1, h2, h3, h4⟩ := w013873 Z w512847
    simp only [hη, neg_zero] at h1 h2 h3
    have w759853 : ((𝒜.β f).map (w002467 c t)).eval ϑ ≠ 0 := w522971.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · rw [show 𝒜.W.natDegree - (j : ℕ) - 1 = 0 by omega,
          show 𝒜.W.natDegree - (j : ℕ) = 1 by omega, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    rintro (j | ⟨_ | i, j⟩ | ⟨⟩)
    · rw [hinl]
      split_ifs
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl]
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
  have w512847 : ∀ f w,
      w002467 c t' ℬ.D * (w678977 c t' 0 (ℬ.z f w) / w002467 c t' ℬ.D) =
        w678977 c t' 0 (ℬ.z f w) := fun f w => mul_div_cancel₀ _ hBD
  have w774704 : w351061.ht (0 : F) ≤ C * J := by
    have h0 : w351061.ht (0 : F) = 0 := by simp [w351061.ht, Height.logHeight₁_zero]
    rw [h0]
    exact (div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)).trans w370961
  refine hB F hd J c t' 0 a b hD hc w277847 ?_ w774704 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, w370961, htJ _]
  · rw [w678977, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := w168702 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · exact fun w i => w038942 w (hzf w) (key (b w) _ (w512847 (b w)) i)
  · exact fun v i => w050175 v (hzi v) (key (a v) _ (w512847 (a v)) i)
  · rwa [show (fun f => w678977 c t' 0 (ℬ.β f) / w002467 c t' ℬ.D) = _ from
      funext w168702]

end w403962.w494645
