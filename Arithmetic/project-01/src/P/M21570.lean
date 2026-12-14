module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w571448 (ι : Type*) (K : Subfield ℂ) : Subring (MvPolynomial ι ℂ) where
  carrier := {R | ∀ m, R.coeff m ∈ K}
  mul_mem' {a b} ha hb m := by
    classical
    rw [coeff_mul]
    exact K.sum_mem fun p _ => K.mul_mem (ha _) (hb _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  add_mem' {a b} ha hb m := by
    simpa using K.add_mem (ha m) (hb m)
  zero_mem' m := by
    simp
  neg_mem' {a} ha m := by
    rw [coeff_neg]
    exact K.neg_mem (ha m)

private lemma w888219 {ι : Type*} {K : Subfield ℂ} {R : MvPolynomial ι ℂ} :
    R ∈ w571448 ι K ↔ ∀ m, R.coeff m ∈ K :=
  Iff.rfl

private lemma w448996 {ι : Type*} {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    (C a : MvPolynomial ι ℂ) ∈ w571448 ι K := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact K.zero_mem

private lemma w095027 {ι : Type*} {K : Subfield ℂ} (i : ι) :
    (X i : MvPolynomial ι ℂ) ∈ w571448 ι K := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

private lemma w954058 {ι : Type*} {K : Subfield ℂ}
    {s : ι → MvPolynomial ι ℂ} (hs : ∀ i, s i ∈ w571448 ι K) {R : MvPolynomial ι ℂ}
    (hR : ∀ m, R.coeff m ∈ K) : aeval s R ∈ w571448 ι K :=
  eval₂_mem (fun m _ => w448996 (hR m)) hs

private def w951657 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) :
    w935068 g M ⊕ w935068 g M →
      MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ :=
  Sum.elim (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inl (σ.symm c)))
    (fun c => C (ε (σ.symm c))⁻¹ * X (Sum.inr (σ.symm c)))

private lemma w510681 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (hε : ∀ c, ε c ≠ 0)
    (R : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    w256730 σ ε (aeval (w951657 σ ε) R) = R := by
  have h : (w256730 σ ε).comp (aeval (w951657 σ ε)) = AlgHom.id ℂ _ := by
    rw [comp_aeval]
    ext i : 1
    rcases i with c | c <;>
    · simp only [w951657, w256730, Sum.elim_inl, Sum.elim_inr, map_mul,
        algHom_C, aeval_X, Equiv.apply_symm_apply, AlgHom.coe_id, id_eq, aeval_X]
      rw [← mul_assoc, algebraMap_eq, ← map_mul, inv_mul_cancel₀ (hε _), map_one, one_mul]
  exact AlgHom.congr_fun h R

private lemma w203442 (k : ℕ) (c : w935068 g M) : w566588 M k c ≠ 0 :=
  Complex.exp_ne_zero _

private lemma w992645 (φ : ℂ ≃+* ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (R : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    eval (φ ∘ Sum.elim (w667951 M τ) (fun c => w304546 M τ z c))
      (aeval (w951657 σ ε) R) = eval (w023407 φ σ ε τ z) R := by
  have h : (aeval (φ ∘ Sum.elim (w667951 M τ) (fun c => w304546 M τ z c))).comp
      (aeval (w951657 σ ε)) = aeval (w023407 φ σ ε τ z) := by
    rw [comp_aeval]
    congr 1
    funext i
    rcases i with c | c <;>
    · simp only [w951657, w023407, Sum.elim_inl, Sum.elim_inr, map_mul,
        aeval_C, aeval_X, Function.comp_apply]
      rw [div_eq_mul_inv, mul_comm]
      rfl
  exact AlgHom.congr_fun h R

private lemma w192923 (hF : w987201) (hM : 0 < M)
    (hT : w343788 g M hM) (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (w281611 M 1) = w281611 M k)
    (σ : w935068 g M ≃ w935068 g M) (hσ : ∀ c, σ c = w935257 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ) (z : Fin g → ℂ)
    (Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (hQ : Q ∈ w211493 g M) (w375737 : ∀ m, Q.coeff m ∈ w101956 M) :
    eval (w023407 φ σ (w566588 M k) τ z) Q = 0 := by
  set ε := w566588 M k with hε
  set K := w101956 M
  set U := aeval (w951657 σ ε) Q with hU
  set Q' := U.map (φ.symm : ℂ →+* ℂ) with hQ'
  have w759487 : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
    ext x
    simp
  have hs : ∀ i, w951657 σ ε i ∈ w571448 _ K := by
    intro i
    rcases i with c | c <;>
    · refine Subring.mul_mem _ (w448996 ?_) (w095027 _)
      exact K.inv_mem ((hF g M hM).2 k _)
  have hUK : U ∈ w571448 _ K := w954058 hs w375737
  have w304545 : ∀ m, Q'.coeff m ∈ K := by
    intro m
    rw [hQ', coeff_map]
    exact (hF g M hM).1 _ _ (hUK m)
  have w266882 : w256730 σ ε (Q'.map (φ : ℂ →+* ℂ)) = Q := by
    rw [hQ', map_map, w759487, map_id]
    exact w510681 σ ε (w203442 k) Q
  have w654261 : Q' ∈ w211493 g M := by
    rw [hT φ k hk hφ σ hσ Q' w304545, w266882]
    exact hQ
  have w573381 : Sum.elim (w667951 M τ) (fun c => w304546 M τ z c) ∈ w399290 g M :=
    ⟨τ, hτ, z, 1, 1, by simp only [one_smul]; rfl⟩
  have h0 : eval (Sum.elim (w667951 M τ) (fun c => w304546 M τ z c)) Q' = 0 :=
    (mem_vanishingIdeal_iff.1 w654261) _ w573381
  have h1 : φ (eval (Sum.elim (w667951 M τ) (fun c => w304546 M τ z c)) Q') =
      eval (w023407 φ σ ε τ z) Q := by
    rw [hQ', eval_map, ← RingEquiv.coe_toRingHom, eval₂_comp_left, w759487,
      ← w992645 φ σ ε τ z Q]
    rfl
  rw [← h1, h0, map_zero]

theorem w454311 : w970501 := by
  intro hF g M hM hD hT φ k hk hφ σ hσ τ hτ z P hP
  have w477261 := hD hM P hP
  have hle : Submodule.span ℂ {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ |
      Q ∈ w211493 g M ∧ ∀ m, Q.coeff m ∈ w101956 M} ≤
      LinearMap.ker (aeval (w023407 φ σ (w566588 M k) τ z)).toLinearMap := by
    rw [Submodule.span_le]
    rintro Q ⟨hQ, w375737⟩
    exact w192923 hF hM hT φ k hk hφ σ hσ τ hτ z Q hQ w375737
  exact hle w477261

end w439130.w611278
